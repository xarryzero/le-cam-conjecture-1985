"""Verify the packaged source closure. Lean only runs with --build.

Python 3.10 or later, standard library only. No network operations or installs.
See README.md for the dependency lock and the scope of each theorem.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SNAP = '94a160060ec67cce81f505c5cea813aa833e7408'
MATH = 'c44e0c8ee63ca166450922a373c7409c5d26b00b'
LOCK = '5c6421b650bc87a2427a892a39e5522dc44543ca4ac1bd6e9f08d536c044a752'
LEAN = '4.19.0'
REV = '6caaee842e94'
BASE = 'Project04.Basics'
ROOTS = {
    'warp': ('Project04.Formal.LeCamStrong', 'Project04.Formal.leCamStrong'),
}
GIT_ENV = dict(os.environ, GIT_OPTIONAL_LOCKS='0', GIT_NO_REPLACE_OBJECTS='1',
               GIT_NO_LAZY_FETCH='1', GIT_TERMINAL_PROMPT='0')


def check(value, message):
    if not value:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def lf(raw):
    return raw.replace(b'\r\n', b'\n')


def read_packet():
    checksums = (HERE / 'SHA256SUMS.txt').read_text(encoding='utf-8')
    packet = {}
    for line in checksums.splitlines():
        ref, name = line.split('  ', 1)
        check(re.fullmatch(r'[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*', name),
              'invalid filename')
        check(not {'.', '..'}.intersection(name.split('/')), 'unexpected path component')
        path = HERE / name
        check(path.resolve() == path and name not in packet, 'link or duplicate ' + name)
        packet[name] = path.read_bytes()
        check(digest(packet[name]) == ref, 'checksum mismatch ' + name)
    for f in HERE.rglob('*'):
        check(not f.is_symlink(), 'symlinks are not part of the export')
        if f.is_file() and f.name != 'SHA256SUMS.txt' and '.git' not in f.parts:
            check(f.relative_to(HERE).as_posix() in packet, 'extra file ' + f.name)
    return packet


def code_only(s):
    # These sources use whole-line, non-nested block comments and no line comments.
    blocks = list(re.finditer(r'(?ms)^/-.*?-/[ \t]*(?=\n|\Z)', s))
    check(len(blocks) == s.count('/-') == s.count('-/'), 'unrecognized comment style')
    for block in reversed(blocks):
        s = s[:block.start()] + '\n' * block[0].count('\n') + s[block.end():]
    check('--' not in s, 'unrecognized line comment')
    return s


def outputs(raw):
    result = {}
    for row in lf(raw).decode('utf-8').splitlines():
        if not row.strip():
            continue
        match = re.fullmatch(r"'([A-Za-z0-9_.]+)' depends on axioms: \[([A-Za-z., ]+)\]", row)
        check(match, 'unexpected diagnostic or output line ' + row[:200])
        name, terms = match.groups()
        check(terms in ('propext', 'propext, Classical.choice, Quot.sound'),
              'nonstandard axiom list ' + row)
        check(name not in result, 'duplicate audit output ' + name)
        result[name] = terms
    return result


def static():
    packet = read_packet()
    manifest = json.loads(packet['manifest.json'])
    check(manifest['snapshot'] == SNAP and manifest['mathlib'] == MATH and
          manifest['lake_manifest_lf_sha256'] == LOCK and manifest['lean'] == LEAN
          and manifest['lean_commit_prefix'] == REV and manifest['format'] == 1,
          'wrong dependency lock')
    check(packet['lean-toolchain'] == ('leanprover/lean4:v' + LEAN + '\n').encode(),
          'unexpected lean-toolchain')
    sources = manifest['sources']
    seen, names, groups, types = {}, set(), {}, {}
    index = ['topic\tmodule\tkind\tname\tline\tprint_line\toutput_row\taxioms']
    unprinted = set()
    for module, record in sources.items():
        check(re.fullmatch(r'Project04(?:\.[A-Za-z0-9_]+)+', module), module)
        name = module.replace('.', '/') + '.lean'
        raw = packet[name]
        check(record['source'] == name and record['sha256'] == digest(raw), module)
        text = raw.decode('utf-8')
        code = code_only(text)
        check(digest(code.encode()) == record['code_sha256'] and '\r' not in text, module)
        check(not re.search(r'\b(sorryAx|sorry|admit|axiom|unsafe|native_decide|opaque)\b',
                            code), 'forbidden token in ' + module)
        lines = code.splitlines()
        check(len(lines) == record['lines'], module)
        for row in record['comment_lines_edited']:
            check(not lines[row - 1].strip(), 'changed proof line in ' + module)
        imported = [s.partition(' ')[2] for s in lines if s.startswith('import ')]
        dependencies = [i for i in imported if not i.startswith('Mathlib.')]
        check(imported == record['imports'] and dependencies == record['dependencies']
              and set(dependencies) <= seen.keys(), 'import order or list ' + module)
        spaces = set(re.findall(r'^namespace (\S+)$', code, re.M))
        check(len(spaces) == 1, 'namespace convention ' + module)
        ns = spaces.pop()
        check(ns == module.rsplit('.', 1)[0], module)
        declarations, prints = {}, {}
        for k, line in enumerate(lines, 1):
            dec = re.match(r'^(?:noncomputable )?(theorem|def|abbrev|structure) (\S+)', line)
            if dec:
                n = ns + '.' + dec[2]
                check(n not in declarations and n not in names, 'duplicate ' + n)
                declarations[n] = (dec[1], k)
            if line.startswith('#'):
                cmd = re.fullmatch(r'#print axioms ([A-Za-z0-9_.]+)', line)
                check(cmd and cmd[1] not in prints, 'print command ' + module)
                prints[cmd[1]] = k
        count = sum(d[0] == 'theorem' for d in declarations.values())
        check(count == record['theorems'] and len(declarations) == record['declarations'],
              'declaration count ' + module)
        if module == BASE:
            check(record['audit'] is None and record['audit_sha256'] is None, module)
            ax = {}
        else:
            key = 'audit/' + module + '.txt'
            check(record['audit'] == key and digest(packet[key]) == record['audit_sha256'], key)
            ax = outputs(packet[key])
        check(list(prints) == list(ax) and len(ax) == record['outputs']
              and set(ax) <= declarations.keys(), 'named outputs ' + module)
        seq = {n: k for k, n in enumerate(ax, 1)}
        for n, (kind, k) in declarations.items():
            if n not in ax:
                check(kind != 'theorem', 'no audit for ' + n)
                unprinted.add(n)
            index.append('\t'.join(map(str, [record['topic'], module, kind, n, k,
                         prints.get(n, ''), seq.get(n, ''), ax.get(n, '')])))
            types[n] = kind
        names.update(declarations)
        seen[module] = ax
    check(packet['Declarations.tsv'] == ('\n'.join(index) + '\n').encode(), 'index')
    check(len(unprinted) == 7 and len(names) == 347 and len(seen) == 29, 'source totals')
    check(sum(len(x) for x in seen.values()) == 340, 'output count')
    for tag, (module, entry) in ROOTS.items():
        closure = []
        def visit(i):
            if i not in closure:
                for j in sources[i]['dependencies']:
                    visit(j)
                closure.append(i)
        visit(module)
        paper = manifest['papers'][tag]
        check(entry in seen[module] and types[entry] == 'theorem' and
              (paper['module'], paper['entry'], paper['modules']) == (module, entry, closure),
              'entry or module closure ' + tag)
        groups[tag] = closure
    check(set(groups['warp']) == set(sources), 'extraneous imports')
    for m, r in sources.items():
        check(r['topic'] == '+'.join(k for k, g in groups.items() if m in g), m)
    for tag, group in groups.items():
        totals = {key: sum(sources[m][key] for m in group)
                  for key in ('lines', 'declarations', 'theorems', 'outputs')}
        totals.update(modules=len(group),
                      module_edges=sum(len(sources[m]['dependencies']) for m in group),
                      mathlib_imports=len({i for m in group for i in sources[m]['imports']
                                          if i.startswith('Mathlib.')}))
        check(totals == manifest['counts'][tag], tag)
        print(tag, totals['modules'], 'modules,', totals['theorems'], 'theorems,',
              totals['outputs'], 'named outputs')
    print('Static checks passed. The original audit lines are frozen records.')
    return manifest, seen, groups, packet


def replay(manifest, seen, modules, build, lean, tag):
    ml = Path(build[0]).resolve(strict=True)
    dest = Path(build[1]).resolve()
    check(not dest.exists() and HERE not in dest.parents and ml not in dest.parents,
          'choose a new output directory outside both source trees')
    def cmd(*args):
        return subprocess.check_output(args, cwd=ml, env=GIT_ENV, encoding='utf-8').strip()
    def revision(path, expected):
        check(cmd('git', '-C', str(path), 'rev-parse', 'HEAD') == expected,
              'wrong revision in ' + path.name)
        check(not cmd('git', '-C', str(path), 'status', '--porcelain', '--untracked-files=no'),
              'tracked changes in ' + path.name)
    revision(ml, MATH)
    lock = lf((ml/'lake-manifest.json').read_bytes())
    check(digest(lock) == LOCK, 'wrong Mathlib dependency lock')
    lib = ml/'.lake'/'build'/'lib'/'lean'
    paths = [dest, lib]
    for dep in json.loads(lock)['packages']:
        repo = ml/'.lake'/'packages'/dep['name']
        revision(repo, dep['rev'])
        sub = repo/'.lake'/'build'/'lib'/'lean'
        if sub.is_dir():
            paths.append(sub)
    for name in modules:
        for imp in manifest['sources'][name]['imports']:
            if imp.startswith('Mathlib.'):
                check((lib/(imp.replace('.', '/')+'.olean')).is_file(), 'missing ' + imp)
    for p in paths[1:]:
        check(not (p/'Project04').exists(), 'unexpected project library in dependencies')
    binary = Path(lean).expanduser().absolute() if lean else (
        Path(cmd('lean', '--print-prefix'))/'bin'/('lean.exe' if os.name == 'nt' else 'lean'))
    version = cmd(str(binary), '--version')
    check('version ' + LEAN + ',' in version and REV in version, 'wrong Lean version')
    print('Locked toolchain and dependency revisions checked.', flush=True)
    dest.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,paths)), LEAN_NUM_THREADS='1')
    for name in modules:
        relative = manifest['sources'][name]['source']
        obj = (dest / relative).with_suffix('.olean')
        obj.parent.mkdir(parents=True,exist_ok=True)
        proc = subprocess.run([str(binary), '-j1', '-DwarningAsError=true', '-o', str(obj),
                               relative], cwd=HERE, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        (dest/(name+'.txt')).write_bytes(proc.stdout)
        check(proc.returncode == 0 and obj.is_file() and obj.stat().st_size > 0,
              'compilation failed for ' + name + ', see its new log')
        check(list(outputs(proc.stdout).items()) == list(seen[name].items()),
              'named output mismatch ' + name)
        print('OK', name, flush=True)
    result = {'scope':tag,'mathlib':MATH,'lean_commit_prefix':REV,
              'modules':len(modules),'outputs':sum(len(seen[m]) for m in modules),
              'entries':[e for m,e in ROOTS.values() if m in modules],
              'input_manifest_sha256':digest((HERE/'manifest.json').read_bytes())}
    (dest/'replay.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print('Serial Lean replay passed.', result['modules'], 'modules,',
          result['outputs'], 'named outputs.')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--build', nargs=2, metavar=('MATHLIB', 'NEW_OUTPUT'))
    p.add_argument('--lean')
    args = p.parse_args()
    manifest, seen, groups, _ = static()
    check(digest(lf((HERE.parent/'LaTeX'/'main.tex').read_bytes())) ==
          manifest['papers']['warp']['tex_lf_sha256'], 'manuscript mismatch')
    if args.build:
        replay(manifest, seen, groups['warp'], args.build, args.lean, 'warp')

if __name__ == '__main__':
    main()
