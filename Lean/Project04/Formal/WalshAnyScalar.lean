import Project04.Formal.WalshObstruction

/-! Strengthened to an arbitrary centered Gaussian marginal.
The variance may vanish. No independence or common covariance is assumed. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Project04.Formal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Z : Ω → ℝ} {v : ℝ≥0}

/-- A Gaussian mgf is strictly positive, so the defining integral exists. -/
theorem walshAnyScalar_exp (hz : μ.map Z = gaussianReal 0 v) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * Z ω)) μ := by
  by_contra h
  have h0 := mgf_undef h
  rw [mgf_gaussianReal hz t] at h0
  exact (Real.exp_pos _).ne' h0

#print axioms Project04.Formal.walshAnyScalar_exp

theorem walshAnyScalar_integrable (hz : μ.map Z = gaussianReal 0 v) :
    Integrable (fun ω => Z ω ^ 2) μ :=
  integrable_pow_of_integrable_exp_mul (one_ne_zero : (1 : ℝ) ≠ 0)
    (walshAnyScalar_exp hz 1) (walshAnyScalar_exp hz (-1)) 2

#print axioms Project04.Formal.walshAnyScalar_integrable

/-- A symmetric pair of exponentials dominates the quadratic term. -/
theorem walshAnyScalar_point (w : ℝ) :
    w ^ 2 ≤ Real.exp w + Real.exp (-w) - 2 := by
  have ha : |w / 2| ≤ |Real.sinh (w / 2)| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  have hs : (w / 2) ^ 2 ≤ Real.sinh (w / 2) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hc := Real.cosh_two_mul (w / 2)
  rw [show 2 * (w / 2) = w by ring, Real.cosh_eq w, Real.cosh_sq] at hc
  nlinarith only [hs, hc]

#print axioms Project04.Formal.walshAnyScalar_point

/-- The Gaussian mgf controls the second moment at every scale. -/
theorem walshAnyScalar_scale [IsProbabilityMeasure μ]
    (hz : μ.map Z = gaussianReal 0 v) (t : ℝ) :
    t ^ 2 * (∫ ω, Z ω ^ 2 ∂μ) ≤ 2 * Real.exp ((v : ℝ) * t ^ 2 / 2) - 2 := by
  have hp := walshAnyScalar_exp hz t
  have hn := walshAnyScalar_exp hz (-t)
  have hc : Integrable (fun _ : Ω => (2 : ℝ)) μ := integrable_const _
  have hm : (∫ ω, t ^ 2 * Z ω ^ 2 ∂μ) ≤
      ∫ ω, Real.exp (t * Z ω) + Real.exp (-t * Z ω) - 2 ∂μ := by
    apply integral_mono ((walshAnyScalar_integrable hz).const_mul (t ^ 2))
      ((hp.add'' hn).sub' hc)
    intro ω
    change t ^ 2 * Z ω ^ 2 ≤ Real.exp (t * Z ω) + Real.exp (-t * Z ω) - 2
    rw [← mul_pow, neg_mul]
    exact walshAnyScalar_point _
  rw [integral_const_mul, integral_sub (hp.add'' hn) hc, integral_add hp hn,
    integral_const, measureReal_univ_eq_one, one_smul] at hm
  change t ^ 2 * (∫ ω, Z ω ^ 2 ∂μ) ≤ mgf Z μ t + mgf Z μ (-t) - 2 at hm
  simp only [mgf_gaussianReal hz, zero_mul, zero_add, neg_sq, ← two_mul] at hm
  exact hm

#print axioms Project04.Formal.walshAnyScalar_scale

/-- The one-sided estimate suffices for the obstruction. A positive test
scale chosen from a putative strict excess avoids taking derivatives. -/
theorem walshAnyScalar_second [IsProbabilityMeasure μ] (hz : μ.map Z = gaussianReal 0 v) :
    (∫ ω, Z ω ^ 2 ∂μ) ≤ (v : ℝ) := by
  let A := ∫ ω, Z ω ^ 2 ∂μ
  have hv : 0 ≤ (v : ℝ) := v.property
  by_contra h
  have he : (v : ℝ) < A := lt_of_not_ge h
  have ha : 0 < A := hv.trans_lt he
  let s := (A - (v : ℝ)) / (A * ((v : ℝ) + 1))
  have hd : 0 < A * ((v : ℝ) + 1) := mul_pos ha (by linarith only [hv])
  have hs : 0 < s := div_pos (sub_pos.mpr he) hd
  have hid : A * ((v : ℝ) + 1) * s = A - (v : ℝ) := mul_div_cancel₀ _ hd.ne'
  have hu : (v : ℝ) * s / 2 < 1 := by
    apply lt_of_mul_lt_mul_left _ ha.le
    nlinarith only [hid, mul_pos ha hs, hv, ha]
  have hb := Real.exp_bound_div_one_sub_of_interval
    (div_nonneg (mul_nonneg hv hs.le) (by norm_num : (0 : ℝ) ≤ 2)) hu
  have hpos := sub_pos.mpr hu
  have hc := (le_div_iff₀ hpos).mp hb
  have hm := walshAnyScalar_scale hz (Real.sqrt s)
  rw [Real.sq_sqrt hs.le] at hm
  change s * A ≤ 2 * Real.exp ((v : ℝ) * s / 2) - 2 at hm
  have hbound : A * (1 - (v : ℝ) * s / 2) ≤ (v : ℝ) := by
    apply le_of_mul_le_mul_left _ hs
    nlinarith only [mul_le_mul_of_nonneg_right hm hpos.le, hc]
  nlinarith only [hbound, hid, mul_pos ha hs, he]

#print axioms Project04.Formal.walshAnyScalar_second

/-- A low second moment cannot match the empirical energy. -/
theorem walshAnyScalar_small (hxi : Integrable (fun ω => X ω ^ 2) μ)
    (hxx : 1 / 2 ≤ ∫ ω, X ω ^ 2 ∂μ)
    (hzi : Integrable (fun ω => Z ω ^ 2) μ)
    (hzz : (∫ ω, Z ω ^ 2 ∂μ) ≤ 1 / 4)
    (hi : Integrable (fun ω => (X ω - Z ω) ^ 2) μ) :
    1 / 24 ≤ ∫ ω, (X ω - Z ω) ^ 2 ∂μ := by
  have hm : (∫ ω, X ω ^ 2 / 3 - Z ω ^ 2 / 2 ∂μ) ≤
      ∫ ω, (X ω - Z ω) ^ 2 ∂μ := by
    apply integral_mono ((hxi.div_const 3).sub (hzi.div_const 2)) hi
    intro ω
    change X ω ^ 2 / 3 - Z ω ^ 2 / 2 ≤ (X ω - Z ω) ^ 2
    nlinarith only [sq_nonneg (2 * X ω - 3 * Z ω)]
  rw [integral_sub (hxi.div_const 3) (hzi.div_const 2), integral_div, integral_div] at hm
  linarith only [hm, hxx, hzz]

#print axioms Project04.Formal.walshAnyScalar_small

/-- When the standard deviation is at least one half, the standardized
left tail forces a gap of at least one below the empirical floor. -/
theorem walshAnyScalar_large (hx : ∀ᵐ ω ∂μ, -1 ≤ X ω)
    (hz : μ.map Z = gaussianReal 0 v) (hv : 1 / 4 ≤ (v : ℝ))
    (hi : Integrable (fun ω => (X ω - Z ω) ^ 2) μ) :
    (gaussianReal 0 1).real (Set.Iic (-4)) ≤ ∫ ω, (X ω - Z ω) ^ 2 ∂μ := by
  let σ := Real.sqrt (v : ℝ)
  let G := fun ω => σ⁻¹ * Z ω
  have hv0 : 0 < (v : ℝ) := by linarith only [hv]
  have hs0 : 0 < σ := Real.sqrt_pos.mpr hv0
  have hs : 1 / 2 ≤ σ := by
    have hsq : σ ^ 2 = (v : ℝ) := Real.sq_sqrt hv0.le
    nlinarith only [hsq, hv, hs0]
  have hg : μ.map G = gaussianReal 0 1 :=
    walshObstruction_standard (V := Z) hv0 (by rw [Real.toNNReal_coe, hz])
  have hi' : Integrable (fun ω => (X ω - σ * G ω) ^ 2) μ := by
    simpa only [G, mul_inv_cancel_left₀ hs0.ne'] using hi
  have hc := walshBarrier_coordinate (a := 1) (σ := σ) hx (gaussianTail_aemeasurable hg) hg hi'
  have ht := walshBarrier_tail (le_refl (1 : ℝ)) zero_le_one hs hc.1
  rw [show -(2 * ((1 : ℝ) + 1)) = -4 by norm_num] at ht
  simpa only [G, mul_inv_cancel_left₀ hs0.ne'] using ht.trans hc.2

#print axioms Project04.Formal.walshAnyScalar_large

/-- Uniform lower bound for every coupling and every centered Gaussian variance. -/
theorem walshAnyScalar [IsProbabilityMeasure μ]
    (hx : ∀ᵐ ω ∂μ, -1 ≤ X ω) (hxi : Integrable (fun ω => X ω ^ 2) μ)
    (hxx : 1 / 2 ≤ ∫ ω, X ω ^ 2 ∂μ)
    (hz : μ.map Z = gaussianReal 0 v)
    (hi : Integrable (fun ω => (X ω - Z ω) ^ 2) μ) :
    min ((gaussianReal 0 1).real (Set.Iic (-4))) (1 / 24) ≤
      ∫ ω, (X ω - Z ω) ^ 2 ∂μ := by
  rcases le_total (v : ℝ) (1 / 4) with hv | hv
  · exact (min_le_right _ _).trans (walshAnyScalar_small hxi hxx
      (walshAnyScalar_integrable hz) ((walshAnyScalar_second hz).trans hv) hi)
  · exact (min_le_left _ _).trans (walshAnyScalar_large hx hz hv hi)

#print axioms Project04.Formal.walshAnyScalar

theorem walshAnyScalar_pos :
    0 < min ((gaussianReal 0 1).real (Set.Iic (-4))) (1 / 24) :=
  lt_min (gaussianTail_pos (-4)) (by norm_num)

#print axioms Project04.Formal.walshAnyScalar_pos

end Project04.Formal
