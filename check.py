"""Verify the published files and the Lean source inventory. Python 3.10+."""
from pathlib import Path
import hashlib
import subprocess
import sys

root = Path(__file__).resolve().parent
seen = set()
for line in (root / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines():
    digest, path = line.split("  ", 1)
    target = root / path
    if path in seen or target != target.resolve() or root not in target.parents:
        raise SystemExit("Invalid path " + path)
    if hashlib.sha256(target.read_bytes()).hexdigest() != digest:
        raise SystemExit("Hash mismatch for " + path)
    seen.add(path)
print("Verified", len(seen), "SHA-256 checksums.", flush=True)
subprocess.run([sys.executable, "-I", "-B", str(root/"Lean"/"verify.py")], check=True)
