import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Centering a pair of exact affine log ratios with a common
slope. Integrability of each individual square is not required. -/

open MeasureTheory

namespace Project04.Formal

/-- The scaled square is integrable even before assuming a nonzero slope.
Subtracting the constant and linear terms removes the deterministic offset. -/
theorem posteriorCenter_identity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {a b c : ℝ}
    (hi : Integrable X μ) (hj : Integrable Y μ)
    (h0 : (∫ ω, X ω ∂μ) = 0) (h1 : (∫ ω, Y ω ∂μ) = 0)
    (hd : Integrable (fun ω => ((a + b * X ω) - (c + b * Y ω)) ^ 2) μ) :
    Integrable (fun ω => b ^ 2 * (X ω - Y ω) ^ 2) μ ∧
    (∫ ω, b ^ 2 * (X ω - Y ω) ^ 2 ∂μ) =
      (∫ ω, ((a + b * X ω) - (c + b * Y ω)) ^ 2 ∂μ) - (a - c) ^ 2 := by
  have hc : Integrable (fun _ : Ω => (a - c) ^ 2) μ := integrable_const _
  have hk : Integrable
      (fun ω => ((a + b * X ω) - (c + b * Y ω)) ^ 2 - (a - c) ^ 2) μ :=
    hd.sub hc
  have hl : Integrable (fun ω => (2 * (a - c) * b) * (X ω - Y ω)) μ :=
    (hi.sub hj).const_mul _
  have e : (fun ω => b ^ 2 * (X ω - Y ω) ^ 2) =
      fun ω => ((a + b * X ω) - (c + b * Y ω)) ^ 2 - (a - c) ^ 2 -
        (2 * (a - c) * b) * (X ω - Y ω) := by
    funext ω
    ring
  rw [e]
  refine ⟨hk.sub hl, ?_⟩
  rw [integral_sub hk hl, integral_sub hd hc, integral_const, measureReal_univ_eq_one,
    one_smul, integral_const_mul, integral_sub hi hj, h0, h1, sub_zero, mul_zero, sub_zero]

#print axioms Project04.Formal.posteriorCenter_identity

/-- A common slope at least one half loses at most a factor four in MSE. -/
theorem posteriorCenter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {a b c : ℝ}
    (hb : 1 / 2 ≤ b) (hi : Integrable X μ) (hj : Integrable Y μ)
    (h0 : (∫ ω, X ω ∂μ) = 0) (h1 : (∫ ω, Y ω ∂μ) = 0)
    (hd : Integrable (fun ω => ((a + b * X ω) - (c + b * Y ω)) ^ 2) μ) :
    Integrable (fun ω => (X ω - Y ω) ^ 2) μ ∧
    (∫ ω, (X ω - Y ω) ^ 2 ∂μ) ≤
      4 * (∫ ω, ((a + b * X ω) - (c + b * Y ω)) ^ 2 ∂μ) := by
  obtain ⟨hs, he⟩ := posteriorCenter_identity hi hj h0 h1 hd
  have hp : 0 < b := by linarith only [hb]
  constructor
  · have hmul : Integrable (fun ω => (b ^ 2)⁻¹ * (b ^ 2 * (X ω - Y ω) ^ 2)) μ :=
      hs.const_mul (b ^ 2)⁻¹
    have heq (ω : Ω) : (b ^ 2)⁻¹ * (b ^ 2 * (X ω - Y ω) ^ 2) = (X ω - Y ω) ^ 2 := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hp.ne'), one_mul]
    simp only [heq] at hmul
    exact hmul
  · rw [integral_const_mul] at he
    have hn : 0 ≤ (∫ ω, (X ω - Y ω) ^ 2 ∂μ) := integral_nonneg (fun _ => sq_nonneg _)
    have hb2 : (1 / 2 : ℝ) ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith only [hb]) hb
    linarith only [he, sq_nonneg (a - c), mul_le_mul_of_nonneg_right hb2 hn]

#print axioms Project04.Formal.posteriorCenter

end Project04.Formal
