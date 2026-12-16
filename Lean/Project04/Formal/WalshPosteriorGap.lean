import Project04.Formal.WalshAnyScore
import Project04.Formal.WalshLogRatio
import Project04.Formal.PosteriorCenter
import Project04.Formal.PosteriorInverse

/-! Uniform obstructions on the entire finite Walsh menu. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Project04.Formal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem walshPosteriorGap_bound {S T : Ω → ℝ} {a b c C δ : ℝ}
    (hb : 1 / 2 ≤ b) (hi : Integrable S μ) (hj : Integrable T μ)
    (h0 : (∫ ω, S ω ∂μ) = 0) (h1 : (∫ ω, T ω ∂μ) = 0)
    (hx : Measurable (fun ω => a + b * S ω))
    (hy : Measurable (fun ω => c + b * T ω))
    (hm : Integrable (fun ω => Real.exp (4 * |a + b * S ω|) +
      Real.exp (4 * |c + b * T ω|)) μ) (hc : 0 < C)
    (hC : (∫ ω, Real.exp (4 * |a + b * S ω|) + Real.exp (4 * |c + b * T ω|) ∂μ) ≤ C)
    (hδ : (∫ ω, (postLogistic (a + b * S ω) - postLogistic (c + b * T ω)) ^ 2 ∂μ) ≤ δ) :
    Integrable (fun ω => (S ω - T ω)^2) μ ∧
      (∫ ω, (S ω - T ω)^2 ∂μ) ≤ 64 * Real.sqrt (C * δ) := by
  obtain ⟨h, he⟩ := posteriorCenter hb hi hj h0 h1
    (posteriorInverse_integrable hx hy hm).2
  exact ⟨h, by linarith only [he, posteriorInverse_mse hx hy hm hc hC hδ]⟩

#print axioms Project04.Formal.walshPosteriorGap_bound

variable {r : ℕ}

/-- Exact source log odds, including the null row. -/
noncomputable def walshPathLog (r : ℕ) (i : Fin (2 ^ r))
    (x : Fin (2 ^ r) → Fin (2 ^ r)) : ℝ :=
  Real.log (productContiguityPath (2 ^ r) (walshModelMass r (2 ^ r) i) x /
    productContiguityPath (2 ^ r) (walshModelMass r (2 ^ r) (walshFamilyFirst r)) x)

#print axioms Project04.Formal.walshPathLog

theorem walshPathLog_affine (i : Fin (2 ^ r)) :
    ∃ a : ℝ, ∀ x, walshPathLog r i x = a + walshLogSlope (2 ^ r) *
      walshCovarianceSum (2 ^ r) (walshModelScore r i) x := by
  by_cases h : i = walshFamilyFirst r
  · subst i
    refine ⟨0, fun x => ?_⟩
    obtain ⟨h1, h2⟩ := walshLogRatio_null (n := 2 ^ r) (r := r) x
    rw [walshPathLog, h1, h2, mul_zero, add_zero]
  exact ⟨walshLogIntercept (2 ^ r), walshLogRatio_formula (pow_pos (by decide) r) h⟩

#print axioms Project04.Formal.walshPathLog_affine

variable {X : Ω → Fin (2 ^ r) → Fin (2 ^ r)} {Z : Ω → Fin (2 ^ r) → ℝ}

theorem walshPosteriorGap (hX : Measurable X)
    (hl : ∀ x, μ.real {ω | X ω = x} =
      productContiguityPath (2 ^ r) (walshModelMass r (2 ^ r) (walshFamilyFirst r)) x)
    (hr : 2 ≤ (2 ^ r : ℕ))
    (hZ : ∀ j, ∃ v : ℝ≥0, μ.map (fun ω => walshInverse (walshFamily r) (Z ω) j) =
      gaussianReal 0 v)
    (hmean : ∀ i, Integrable (fun ω => Z ω i) μ ∧ (∫ ω, Z ω i ∂μ) = 0)
    {Y : Ω → Fin (2 ^ r) → ℝ} (hy : ∀ i, Measurable (fun ω => Y ω i))
    (ha : ∀ i, ∃ c : ℝ, ∀ ω, Y ω i = c + walshLogSlope (2 ^ r) * Z ω i)
    {C δ : ℝ} (hc : 0 < C)
    (hm : ∀ i, Integrable (fun ω => Real.exp (4 * |walshPathLog r i (X ω)|) +
      Real.exp (4 * |Y ω i|)) μ)
    (hC : ∀ i, (∫ ω, Real.exp (4 * |walshPathLog r i (X ω)|) +
      Real.exp (4 * |Y ω i|) ∂μ) ≤ C)
    (hd : ∀ i, (∫ ω, (postLogistic (walshPathLog r i (X ω)) -
      postLogistic (Y ω i)) ^ 2 ∂μ) ≤ δ) :
    min ((gaussianReal 0 1).real (Set.Iic (-4))) (1 / 24) ≤ 64 * Real.sqrt (C * δ) := by
  let D := fun i ω => (walshCovarianceSum (2 ^ r) (walshModelScore r i) (X ω) - Z ω i)^2
  have hn : 0 < (2 ^ r : ℕ) := pow_pos (by decide) r
  have hb (i) : Integrable (D i) μ ∧ (∫ ω, D i ω ∂μ) ≤ 64 * Real.sqrt (C * δ) := by
    obtain ⟨hi, h0⟩ := walshPathLaw hX hl (walshCovarianceSum (2 ^ r) (walshModelScore r i))
    rw [walshCovariance_path_mean r hn i] at h0
    obtain ⟨a, he⟩ := walshPathLog_affine i
    obtain ⟨c, he'⟩ := ha i
    have hx : Measurable (fun ω => walshPathLog r i (X ω)) :=
      (measurable_of_finite (walshPathLog r i)).comp hX
    have hmy := hy i
    have hh := hm i
    have hC' := hC i
    have hd' := hd i
    simp only [he, he'] at hx hmy hh hC' hd'
    exact walshPosteriorGap_bound (walshLogRatio_slope hn) hi (hmean i).1 h0 (hmean i).2
      hx hmy hh hc hC' hd'
  apply (walshAnyScore hX hl hr hZ).trans
  change (∫ ω, (∑ i, D i ω) / ((2 ^ r : ℕ) : ℝ) ∂μ) ≤ _
  rw [integral_div, integral_finset_sum Finset.univ (f := D) (fun i _ => (hb i).1),
    div_le_iff₀ (walshFamily_pos r)]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2 ^ r)))) fun i _ => (hb i).2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at hs
  exact hs

#print axioms Project04.Formal.walshPosteriorGap

end Project04.Formal
