import Project04.Formal.PosteriorInverse

/-! A quantitative posterior overlap bound. Only the source log ratio needs
an exponential moment. The target need not yet be known to be Gaussian. -/

open MeasureTheory

namespace Project04.Formal

/-- A pointwise lower bound, including the negative half-line. -/
theorem posteriorFloor_product (x : ℝ) :
    1 ≤ 2 * Real.exp (4 * |x|) * postLogistic x := by
  have hp := Real.exp_pos x
  have he : 1 ≤ Real.exp (4 * |x|) :=
    Real.one_le_exp (mul_nonneg (by norm_num) (abs_nonneg _))
  have h1 : 1 ≤ Real.exp (4 * |x|) * Real.exp x := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith only [neg_le_abs x, abs_nonneg x])
  have h2 := mul_le_mul_of_nonneg_right he hp.le
  rw [postLogistic, ← mul_div_assoc]
  apply (le_div_iff₀ (add_pos zero_lt_one hp)).mpr
  linarith only [h1, h2]

#print axioms Project04.Formal.posteriorFloor_product

/-- An affine lower bound in the source moment for any tangent parameter. -/
theorem posteriorFloor_tangent (x t : ℝ) :
    2 * t ≤ postLogistic x + 2 * t ^ 2 * Real.exp (4 * |x|) := by
  apply le_of_mul_le_mul_left _ (mul_pos zero_lt_two (Real.exp_pos (4 * |x|)))
  linarith only [posteriorFloor_product x, sq_nonneg (1 - 2 * t * Real.exp (4 * |x|))]

#print axioms Project04.Formal.posteriorFloor_tangent

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x y : Ω → ℝ} {C : ℝ}

theorem posteriorFloor_integrable (hx : Measurable x) :
    Integrable (fun ω => postLogistic (x ω)) μ := by
  have hf : Continuous postLogistic := continuous_iff_continuousAt.mpr
    (fun z => (postLogistic_deriv z).continuousAt)
  refine (integrable_const (1 : ℝ)).mono' (hf.measurable.comp hx).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  change ‖postLogistic (x ω)‖ ≤ (1 : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (postLogistic_bounds (x ω)).1]
  exact (postLogistic_bounds (x ω)).2

#print axioms Project04.Formal.posteriorFloor_integrable

/-- The source mean posterior is at least 1/(2C). -/
theorem posteriorFloor_source (hx : Measurable x) (hc : 0 < C)
    (hi : Integrable (fun ω => Real.exp (4 * |x ω|)) μ)
    (hm : (∫ ω, Real.exp (4 * |x ω|) ∂μ) ≤ C) :
    1 / (2 * C) ≤ ∫ ω, postLogistic (x ω) ∂μ := by
  let t : ℝ := 1 / (2 * C)
  have hs := posteriorFloor_integrable (μ := μ) hx
  have ht := hi.const_mul (2 * t ^ 2)
  have h := integral_mono (integrable_const (2 * t)) (hs.add'' ht)
    (fun ω => posteriorFloor_tangent (x ω) t)
  rw [integral_const, measureReal_univ_eq_one, one_smul, integral_add hs ht,
    integral_const_mul] at h
  have he : (2 * C) * t = 1 := mul_div_cancel₀ _ (mul_pos zero_lt_two hc).ne'
  have hle := mul_le_mul_of_nonneg_left hm (mul_nonneg zero_le_two (sq_nonneg t))
  change t ≤ _
  linarith only [h, hle, congrArg (fun z : ℝ => t * z) he]

#print axioms Project04.Formal.posteriorFloor_source

/-- Transport an expectation under a common probability coupling. -/
theorem posteriorFloor_transfer {ε : ℝ} (hx : Measurable x) (hy : Measurable y)
    (he : 0 < ε)
    (hg : (∫ ω, (postLogistic (x ω) - postLogistic (y ω)) ^ 2 ∂μ) ≤ ε ^ 2) :
    (∫ ω, postLogistic (x ω) ∂μ) ≤ (∫ ω, postLogistic (y ω) ∂μ) + ε := by
  have hf : Continuous postLogistic := continuous_iff_continuousAt.mpr
    (fun z => (postLogistic_deriv z).continuousAt)
  have hd : Integrable (fun ω => (postLogistic (x ω) - postLogistic (y ω)) ^ 2) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact (((hf.measurable.comp hx).sub (hf.measurable.comp hy)).pow_const
        (2 : ℕ)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_sq]
      exact postLogistic_sq_le_one _ _
  have hs := (posteriorFloor_integrable (μ := μ) hx).const_mul (2 * ε)
  have ht := (posteriorFloor_integrable (μ := μ) hy).const_mul (2 * ε)
  have hc : Integrable (fun _ : Ω => ε ^ 2) μ := integrable_const _
  have h := integral_mono hs ((ht.add'' hc).add'' hd)
    (fun ω => show 2 * ε * postLogistic (x ω) ≤
      2 * ε * postLogistic (y ω) + ε ^ 2 + (postLogistic (x ω) - postLogistic (y ω)) ^ 2 by
        linarith only [sq_nonneg (postLogistic (x ω) - postLogistic (y ω) - ε)])
  rw [integral_const_mul, integral_add (ht.add'' hc) hd, integral_add ht hc,
    integral_const_mul, integral_const, measureReal_univ_eq_one, one_smul] at h
  apply le_of_mul_le_mul_left _ he
  linarith only [h, hg]

#print axioms Project04.Formal.posteriorFloor_transfer

/-- Conditional on the posterior coupling error, no target moment is needed. -/
theorem posteriorFloor (hx : Measurable x) (hy : Measurable y) (hc : 1 ≤ C)
    (hi : Integrable (fun ω => Real.exp (4 * |x ω|)) μ)
    (hm : (∫ ω, Real.exp (4 * |x ω|) ∂μ) ≤ C)
    (hg : (∫ ω, (postLogistic (x ω) - postLogistic (y ω)) ^ 2 ∂μ) ≤ (1 / (8 * C)) ^ 2) :
    1 / (8 * C) ≤ ∫ ω, postLogistic (y ω) ∂μ := by
  have hC := zero_lt_one.trans_le hc
  have he : 0 < 1 / (8 * C) := one_div_pos.mpr (mul_pos (by norm_num) hC)
  have hs := posteriorFloor_source hx hC hi hm
  have ht := posteriorFloor_transfer hx hy he hg
  have hfour : 1 / (2 * C) = 4 * (1 / (8 * C)) := by
    rw [← mul_div_assoc, div_eq_div_iff (mul_pos zero_lt_two hC).ne'
      (mul_pos (by norm_num : (0 : ℝ) < 8) hC).ne']
    ring
  linarith only [hs, ht, hfour, he]

#print axioms Project04.Formal.posteriorFloor

end Project04.Formal
