import Project04.Formal.PosteriorPartition
import Project04.Formal.WalshEnvelope
import Mathlib.Data.Nat.Log
import Project04.Formal.WalshConditions

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace Project04.Formal

/-- Exact path probabilities at the dyadic sample sizes. -/
noncomputable def leCamPath (r : ℕ) (i : Fin (2 ^ r)) :
    (Fin (2 ^ r) → Fin (2 ^ r)) → ℝ :=
  productContiguityPath (2 ^ r) (walshModelMass r (2 ^ r) i)

#print axioms Project04.Formal.leCamPath

theorem leCamPath_posterior {r : ℕ} (i : Fin (2 ^ r)) (x : Fin (2 ^ r) → Fin (2 ^ r)) :
    binaryPost (leCamPath r (walshFamilyFirst r)) (leCamPath r i) x =
      postLogistic (walshPathLog r i x) := by
  have hn : 0 < (2 ^ r : ℕ) := pow_pos (by decide) r
  have hp (j : Fin (2 ^ r)) : 0 < leCamPath r j x :=
    productContiguity_path_pos (walshModel_positive r hn j) x
  rw [binaryPost_odds (hp (walshFamilyFirst r))]
  change _ = Real.exp (Real.log (leCamPath r i x / leCamPath r (walshFamilyFirst r) x)) /
    (1 + Real.exp (Real.log (leCamPath r i x / leCamPath r (walshFamilyFirst r) x)))
  rw [Real.exp_log (div_pos (hp i) (hp (walshFamilyFirst r)))]

#print axioms Project04.Formal.leCamPath_posterior

/-- The same finite-decision tolerance fails for every dyadic dimension
and every Gaussian log-likelihood process, on any measurable sample space. -/
theorem leCamNegative :
    ∃ η : ℝ, 0 < η ∧ ∀ (r : ℕ), 2 ≤ (2 ^ r : ℕ) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (Q : Fin (2 ^ r) → Measure Ω)
        [∀ i, IsProbabilityMeasure (Q i)] (Y : Ω → Fin (2 ^ r) → ℝ),
        JointGaussianLogs (Q (walshFamilyFirst r)) Y →
        (∀ i s, MeasurableSet s →
          (Q i).real s = ∫ ω in s, Real.exp (Y ω i) ∂(Q (walshFamilyFirst r))) →
        ¬ BayesComparison (leCamPath r) Q η := by
  obtain ⟨η, he, hsmall, hlt⟩ := walshTolerance walshExclusionBound_pos
  refine ⟨η, he, ?_⟩
  intro r hr Ω _ Q _ Y hy hd h
  have hp (i : Fin (2 ^ r)) : IsLaw (leCamPath r i) :=
    productContiguity_law _ (walshModel_law r (pow_pos (by decide) r) i)
  obtain ⟨ρ, hρ, hs, hx, hm⟩ := bayesPosterior h hp (walshFamilyFirst r) he hy.1 hd
  letI : IsProbabilityMeasure ρ := hρ
  have hz := jointGaussianLogs_map hy measurable_snd hs
  apply (not_le_of_gt hlt)
  refine walshExclusion (μ := ρ) (X := Prod.fst) measurable_fst hx hr hz hsmall ?_
  intro i
  simpa only [leCamPath_posterior] using hm i

#print axioms Project04.Formal.leCamNegative

/-- Finite, normalized priors, unrestricted finite action set. The log
laws are tested only through their real linear combinations. -/
theorem leCamDistance :
    ∃ η : ℝ, 0 < η ∧ ∀ (r : ℕ), 1 ≤ r →
      ∀ (Ω : Type) [MeasurableSpace Ω] (Q : Fin (2 ^ r) → Measure Ω)
        [∀ i, IsProbabilityMeasure (Q i)] (Y : Ω → Fin (2 ^ r) → ℝ),
        GaussianRatios (Q (walshFamilyFirst r)) Y →
        (∀ i s, MeasurableSet s →
          (Q i).real s = ∫ ω in s, Real.exp (Y ω i) ∂(Q (walshFamilyFirst r))) →
        η ≤ bayesDistance (leCamPath r) Q := by
  obtain ⟨η, he, hn⟩ := leCamNegative
  refine ⟨η, he, ?_⟩
  intro r hr Ω _ Q _ Y hy hd
  have hp (i : Fin (2 ^ r)) : IsLaw (leCamPath r i) :=
    productContiguity_law _ (walshModel_law r (pow_pos (by decide) r) i)
  have hr' : 2 ≤ (2 ^ r : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℕ) ≤ 2 by decide) hr
  exact le_of_not_gt fun h =>
    hn r hr' Ω Q Y (gaussianDensity _ hy hd) hd (bayesDistance_comparison hp h)

#print axioms Project04.Formal.leCamDistance

/-- Exact square-root bound, equivalence of null sets, mutual contiguity
for all moving pairs, and the uniform Lindeberg truncation. -/
def LeCamBCL (r : ℕ → ℕ) : Prop :=
    (∀ n : ℕ, 0 < n → ∀ i k : Fin (2 ^ r n),
      (n : ℝ) * (∑ j, (Real.sqrt (walshModelMass (r n) n i j) -
        Real.sqrt (walshModelMass (r n) n k j)) ^ 2) ≤ 4) ∧
    (∀ n : ℕ, 0 < n → ∀ i : Fin (2 ^ r n),
      IsLaw (productContiguityPath n (walshModelMass (r n) n i)) ∧
      ∀ E : Finset (Fin n → Fin (2 ^ r n)),
        productContiguityEvent (walshModelMass (r n) n i) E = 0 ↔
        productContiguityEvent (walshModelMass (r n) n (walshFamilyFirst (r n))) E = 0) ∧
    (∀ (i k : ∀ n, Fin (2 ^ r n)) (E : ∀ n, Finset (Fin n → Fin (2 ^ r n))),
      Tendsto (fun n => productContiguityEvent (walshModelMass (r n) n (i n)) (E n))
        atTop (𝓝 0) ↔
      Tendsto (fun n => productContiguityEvent (walshModelMass (r n) n (k n)) (E n))
        atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ i : Fin (2 ^ r n),
      (∑ j, (if ε * Real.sqrt (n : ℝ) < |walshModelScore (r n) i j|
        then walshModelScore (r n) i j ^ 2 else 0) / ((2 ^ r n : ℕ) : ℝ)) = 0)

#print axioms Project04.Formal.LeCamBCL

/-- The path law is defined for every sample size. Along the dyadic sizes
the comparison fails by a fixed positive amount, even if the measurable
space and the entire Gaussian law change with the sample size. -/
theorem leCamCounterexample :
    ∃ R : ℕ → ℕ, LeCamBCL R ∧
      ∀ (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
        (Q : ∀ n, Fin (2 ^ R n) → Measure (Ω n)) [∀ n i, IsProbabilityMeasure (Q n i)]
        (Y : ∀ n, Ω n → Fin (2 ^ R n) → ℝ),
        (∀ n, 0 < n → GaussianRatios (Q n (walshFamilyFirst (R n))) (Y n)) →
        (∀ n, 0 < n → ∀ i s, MeasurableSet s →
          (Q n i).real s = ∫ ω in s, Real.exp (Y n ω i) ∂(Q n (walshFamilyFirst (R n)))) →
        ¬ Tendsto (fun n => bayesDistance
          (fun i => productContiguityPath n (walshModelMass (R n) n i)) (Q n)) atTop (𝓝 0) := by
  refine ⟨Nat.log 2, walshConditions_bcl _, ?_⟩
  intro Ω _ Q _ Y hy hd
  obtain ⟨η, he, hb⟩ := leCamDistance
  apply walshTolerance_limit he
  intro r hr
  have haux (m : ℕ) (hm : m = r) (ν : Fin (2 ^ m) → Measure (Ω (2 ^ r)))
      [∀ i, IsProbabilityMeasure (ν i)] (Z : Ω (2 ^ r) → Fin (2 ^ m) → ℝ)
      (hz : GaussianRatios (ν (walshFamilyFirst m)) Z)
      (hl : ∀ i s, MeasurableSet s →
        (ν i).real s = ∫ ω in s, Real.exp (Z ω i) ∂(ν (walshFamilyFirst m))) :
      η ≤ bayesDistance (fun i => productContiguityPath (2 ^ r)
        (walshModelMass m (2 ^ r) i)) ν := by
    subst m
    exact hb r hr _ ν Z hz hl
  have hn : 0 < (2 ^ r : ℕ) := pow_pos (by decide) r
  exact haux _ (Nat.log_pow (by decide : 1 < 2) r) (Q _) (Y _) (hy _ hn) (hd _ hn)

#print axioms Project04.Formal.leCamCounterexample

end Project04.Formal
