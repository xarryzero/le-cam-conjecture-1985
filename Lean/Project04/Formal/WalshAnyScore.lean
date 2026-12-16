import Project04.Formal.WalshCellMoment
import Project04.Formal.WalshPathLaw
import Project04.Formal.WalshAnyScalar

/-! A finite-dimensional obstruction with no covariance matching.
The marginal Gaussian assumption is only made on the inverse rows. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Project04.Formal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {r : ℕ} {X : Ω → Fin (2 ^ r) → Fin (2 ^ r)}

theorem walshAnyScore_cell (hX : Measurable X)
    (hl : ∀ x, μ.real {ω | X ω = x} =
      productContiguityPath (2 ^ r) (walshModelMass r (2 ^ r) (walshFamilyFirst r)) x)
    (hr : 2 ≤ (2 ^ r : ℕ)) (j : Fin (2 ^ r))
    {Z : Ω → ℝ} {v : ℝ≥0} (hz : μ.map Z = gaussianReal 0 v) :
    Integrable (fun ω => ((walshSampleCount (X ω) j : ℝ) - 1 - Z ω)^2) μ ∧
    min ((gaussianReal 0 1).real (Set.Iic (-4))) (1 / 24) ≤
      ∫ ω, ((walshSampleCount (X ω) j : ℝ) - 1 - Z ω)^2 ∂μ := by
  let U := fun ω => (walshSampleCount (X ω) j : ℝ) - 1
  obtain ⟨hU, he⟩ := walshPathLaw hX hl (fun x => ((walshSampleCount x j : ℝ) - 1)^2)
  have hu : Measurable U :=
    (walshSample_measurable X (fun a => (measurable_pi_apply a).comp hX) j).sub
      measurable_const
  have hv : AEMeasurable Z μ := aemeasurable_of_map_neZero (by rw [hz]; infer_instance)
  have hi : Integrable (fun ω => (U ω - Z ω)^2) μ := by
    apply ((hU.add (walshAnyScalar_integrable hz)).const_mul (2 : ℝ)).mono'
    · exact ((hu.aemeasurable.sub hv).pow_const (2 : ℕ)).aestronglyMeasurable
    refine ae_of_all _ fun ω => ?_
    change ‖(U ω - Z ω)^2‖ ≤ 2 * (U ω ^ 2 + Z ω ^ 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith only [sq_nonneg (U ω + Z ω)]
  refine ⟨hi, walshAnyScalar (X := U) ?_ hU ?_ hz hi⟩
  · refine ae_of_all _ fun ω => ?_
    unfold U
    linarith only [Nat.cast_nonneg (α := ℝ) (walshSampleCount (X ω) j)]
  · change 1 / 2 ≤ ∫ ω, ((walshSampleCount (X ω) j : ℝ) - 1)^2 ∂μ
    rw [he, walshCellMoment]
    have hr' : (2 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast hr
    linarith only [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hr']

#print axioms Project04.Formal.walshAnyScore_cell

/-- This includes every centered jointly Gaussian vector, singular or not.
Only the stated one-dimensional projections are used. -/
theorem walshAnyScore (hX : Measurable X)
    (hl : ∀ x, μ.real {ω | X ω = x} =
      productContiguityPath (2 ^ r) (walshModelMass r (2 ^ r) (walshFamilyFirst r)) x)
    (hr : 2 ≤ (2 ^ r : ℕ)) {Z : Ω → Fin (2 ^ r) → ℝ}
    (hZ : ∀ j, ∃ v : ℝ≥0, μ.map (fun ω => walshInverse (walshFamily r) (Z ω) j) =
      gaussianReal 0 v) :
    min ((gaussianReal 0 1).real (Set.Iic (-4))) (1 / 24) ≤
      ∫ ω, (∑ i, (walshCovarianceSum (2 ^ r) (walshModelScore r i) (X ω) - Z ω i)^2) /
        ((2 ^ r : ℕ) : ℝ) ∂μ := by
  let D := fun j ω => ((walshSampleCount (X ω) j : ℝ) - 1 -
    walshInverse (walshFamily r) (Z ω) j)^2
  have hb (j) : Integrable (D j) μ ∧
      min ((gaussianReal 0 1).real (Set.Iic (-4))) (1 / 24) ≤ ∫ ω, D j ω ∂μ := by
    obtain ⟨v, hv⟩ := hZ j
    exact walshAnyScore_cell hX hl hr j hv
  have hid (ω : Ω) :
      (∑ i, (walshCovarianceSum (2 ^ r) (walshModelScore r i) (X ω) - Z ω i)^2) =
        ∑ j, D j ω := by
    let S := fun i => walshCovarianceSum (2 ^ r) (walshModelScore r i) (X ω)
    have he : walshInverse (walshFamily r) S =
        fun j => (walshSampleCount (X ω) j : ℝ) - 1 := walshSample_inverse r (X ω)
    exact (walshTransform_sum_sq (walshFamily_rows r) S (Z ω)).trans (by simp only [he, D])
  simp only [hid]
  rw [integral_div, integral_finset_sum Finset.univ (f := D) (fun j _ => (hb j).1),
      le_div_iff₀ (walshFamily_pos r)]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2 ^ r)))) fun j _ => (hb j).2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at hs
  exact hs

#print axioms Project04.Formal.walshAnyScore

end Project04.Formal
