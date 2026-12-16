# Le Cam's Gaussian approximation question

[Preprint, version 1.0](../LaTeX/main.tex). The section numbers refer to the preprint. Line numbers in the evidence column refer to the Lean sources distributed here.

## What the Lean result says

[LeCamStrong.lean](Project04/Formal/LeCamStrong.lean), lines 588–616, contains `Project04.Formal.leCamStrong`. Its [frozen output](audit/Project04.Formal.LeCamStrong.txt) is row 26. The import closure contains 29 modules, 290 theorems and 340 recorded outputs.

There exists a sequence of cube dimensions \(R(n)\) for which the Walsh experiment satisfies `LeCamBCL` and the stated square-root likelihood identity at every positive sample size. For every sequence of measurable target spaces and probability families on the same finite labels, assume that at each positive sample size some reference label admits jointly Gaussian log densities. The finite-prior, unrestricted finite-action payoff distance does **not** converge to zero. The target reference, observation space and Gaussian law may vary with \(n\). A zero variance is allowed. No bound on a candidate covariance matrix and no prior coupling with the source are hypotheses.

For the **uniform dyadic lower bound**, read [LeCamNegative.lean](Project04/Formal/LeCamNegative.lean) line 58, `leCamDistance`, together with `gaussianRebase` and `bayesGainDistance_eq` in [LeCamStrong.lean](Project04/Formal/LeCamStrong.lean) lines 391 and 556. A single positive tolerance works for all \(r\ge1\) and all candidates referenced at the null label. Rebase a given candidate to that label and then replace the loss distance by the equal payoff distance. None of these two operations changes the tolerance. The last declaration `leCamStrong` itself states nonconvergence. Its existential dimension sequence is instantiated by `Nat.log 2` in `leCamCounterexample`, line 103 of `LeCamNegative`.

## Comparison with the written proof

The module names below are relative to `Project04/Formal/`. Each declaration and print location is indexed in [Declarations.tsv](Declarations.tsv).

| Manuscript | Lean evidence | Scope and differences |
|---|---|---|
| §1, decision distance | `FiniteDecisions` 133–152, 295–309, 447. `LeCamStrong` 420–565 | The two sets of risks use deterministic decisions, with measurable action fibres on the target. The gain distance takes all probability vectors and all nonempty finite action sets with payoffs in \([0,1]\). Merging repeated labels and complementing the loss give the normalized payoff version. The paper supplies the posterior maximizer argument for randomized rules and the finite net argument for extending the envelope to unrestricted action families. |
| §1, Gaussian candidates | `WalshEnvelope` 398, 499–564. `LeCamStrong` 19–391 | Joint normality is expressed through every real linear combination. The density identity is required on every measurable event. Exponential tilting, identification by the moment generating function and subtraction of a common coordinate give the reference change. The observation laws themselves need not be normal. |
| §§1–2, bounded local conditions | `WalshFamily` 12–137, `WalshModel` 12–217, `ProductContiguity` 20–162, `WalshConditions` 98, `LeCamNegative` 80–132 | The binary cube uses a bijection sending the null label to the all-false vector. The entries are products of signs over bit positions. This is the Sylvester family up to simultaneous enumeration of labels and cells. The source law on ordered samples is a product of one-cell masses. The model proves positivity and the one-observation square-root and score identities. The bound is \(n\sum_j(\sqrt{p_i(j)}-\sqrt{p_k(j)})^2\le4\), sufficient for (B) under the paper's factor \(1/2\). Moving labels and moving events are both quantified in (C). The truncated (L) sum is eventually exactly zero. The interval realization is an interpretation in the paper. |
| §2, count obstruction | `WalshTransform` 52–136, `WalshSample` 57, `WalshCellMoment` 73, `WalshAnyScalar` 141, `WalshAnyScore` 50 | Inverting the transform gives a count minus one with second moment at least \(1/2\). The lower bound on the average squared error is exactly \(q=\min\{\Phi(-4),1/24\}\). Centered Gaussian inverse-coordinate marginals of arbitrary variances suffice. The normalization includes the zero score. The quantity measures mean squared score error. Section 4 converts this obstruction into a lower bound on decision distance. |
| §3, a single joint law | `FiniteSeparator` 107, `FiniteDecisions` 491–754, `PosteriorCoupling` 80–256, `PosteriorPartition` 42–582 | Separation and finite randomization give one forward kernel. Redrawing unmatched reference mass gives exact reference marginals. `posteriorFinite` and `bayesCoupling` give cost at most \(5\eta\) for the finite report. The general measurable target is handled by lifting a finite partition. `bayesPosterior` assumes measurable real log densities against the target reference and gives \(10\eta+2\eta^2\) on the original spaces. The paper's \(5\eta\) bound there for arbitrary target laws uses a separate rounding limit. |
| §4, quantitative exclusion | `WalshLogRatio` 47–178, `PosteriorInverse` 176, `PosteriorCenter` 41, `PosteriorFloor` 96, `WalshPosteriorGap` 56, `WalshEnvelope` 178, 351, 593–690 | The exact affine log ratio and slope lower bound \(1/2\) are used. The formal upper bound on the slope is 8. The paper uses 2 for \(n\ge2\). The formal argument obtains exponential moment control from the expected binary posterior. The paper uses binary testing and affinity. See the constants below. |
| §4, cross terms | No claim for the illustrative construction | The four-cell quantile coupling and the discussion of the cited remark are written arguments. The proof of the main lower bound uses the orthogonal transform of the entire squared norm. |
| §5, bounded action sets | Outside this closure | The canonical fixed-action convergence, including the fixed-list central limit step and empirical-prior argument, is a separate written proof. It is not part of `leCamStrong`. |

## Checking the constants

Let \(\eta\) exceed the payoff distance. In the formal proof put
\[
 B_0=2e^{516},\qquad C_0=B_0+2(8B_0)^{80},\qquad
 z=10\eta+2\eta^2 .
\]
The smallness condition \(z\le(8B_0)^{-2}\) lets `posteriorFloor` and `gaussianOverlap` control the candidate moments. Inverting the logistic transformation and centering imply \(q\le64\sqrt{C_0 z}\) by `walshExclusion`. Since \(q>0\), `walshTolerance` chooses a positive \(\eta\) violating this inequality while meeting the smallness condition. That tolerance is independent of both the dimension and the Gaussian experiment.

The paper's sharper envelope \(C=2e^{36}+4^{48}+4^{80}\) and its explicit lower bound \(\min\{1/8,q^2/(20480 C)\}\) should be cited to the written proof. The archived Lean result establishes a strictly positive separation with the formal constants above.
