import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A quantitative inverse for the equal-prior posterior on real
log likelihoods. All moment bounds refer to the given common coupling. -/

open MeasureTheory Filter
open scoped Topology

namespace Project04.Formal

noncomputable def postLogistic (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x)

#print axioms Project04.Formal.postLogistic

theorem postLogistic_bounds (x : ℝ) : 0 ≤ postLogistic x ∧ postLogistic x ≤ 1 := by
  have hp := Real.exp_pos x
  have hd := add_pos zero_lt_one hp
  exact ⟨div_nonneg hp.le hd.le, (div_le_one hd).mpr (le_add_of_nonneg_left zero_le_one)⟩

#print axioms Project04.Formal.postLogistic_bounds

theorem postLogistic_deriv (x : ℝ) :
    HasDerivAt postLogistic (Real.exp x / (1 + Real.exp x) ^ 2) x := by
  have he := Real.hasDerivAt_exp x
  have hn := (add_pos zero_lt_one (Real.exp_pos x)).ne'
  have h := he.div (he.const_add 1) hn
  rw [show Real.exp x * (1 + Real.exp x) - Real.exp x * Real.exp x = Real.exp x by ring] at h
  exact h

#print axioms Project04.Formal.postLogistic_deriv

/-- The inverse derivative is 2 + exp z + exp (-z) on the interval. -/
theorem posteriorInverse_ordered {x y : ℝ} (hxy : x < y) :
    |x - y| ≤ 4 * Real.exp (max |x| |y|) * |postLogistic x - postLogistic y| := by
  obtain ⟨z, hz, hs⟩ := exists_hasDerivAt_eq_slope postLogistic
    (fun t => Real.exp t / (1 + Real.exp t) ^ 2) hxy
    (fun t _ => (postLogistic_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => postLogistic_deriv t)
  have hi : (2 + Real.exp z + Real.exp (-z)) * (Real.exp z / (1 + Real.exp z) ^ 2) = 1 := by
    rw [Real.exp_neg]
    have hp := (Real.exp_pos z).ne'
    have hd := (add_pos zero_lt_one (Real.exp_pos z)).ne'
    field_simp [hp, hd]
    ring
  rw [hs, ← mul_div_assoc, div_eq_one_iff_eq (sub_pos.mpr hxy).ne'] at hi
  have hu : z ≤ max |x| |y| := hz.2.le.trans ((le_abs_self y).trans (le_max_right _ _))
  have hl : -z ≤ max |x| |y| :=
    (neg_le_neg hz.1.le).trans ((neg_le_abs x).trans (le_max_left _ _))
  have h0 : 0 ≤ max |x| |y| := (abs_nonneg x).trans (le_max_left _ _)
  have hr : 2 + Real.exp z + Real.exp (-z) ≤ 4 * Real.exp (max |x| |y|) := by
    linarith only [Real.one_le_exp h0, Real.exp_le_exp.mpr hu, Real.exp_le_exp.mpr hl]
  have hp : 0 ≤ 2 + Real.exp z + Real.exp (-z) :=
    add_nonneg (add_nonneg zero_le_two (Real.exp_pos _).le) (Real.exp_pos _).le
  rw [abs_sub_comm x y, abs_sub_comm (postLogistic x) (postLogistic y), ← hi,
    abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)

#print axioms Project04.Formal.posteriorInverse_ordered

theorem posteriorInverse_max (x y : ℝ) :
    |x - y| ≤ 4 * Real.exp (max |x| |y|) * |postLogistic x - postLogistic y| := by
  rcases lt_trichotomy x y with h | h | h
  · exact posteriorInverse_ordered h
  · simp [h]
  · rw [abs_sub_comm x y, max_comm, abs_sub_comm (postLogistic x) (postLogistic y)]
    exact posteriorInverse_ordered h

#print axioms Project04.Formal.posteriorInverse_max

/-- The pointwise inverse inequality. -/
theorem posteriorInverse_point (x y : ℝ) :
    |x - y| ≤ 4 * (Real.exp |x| + Real.exp |y|) * |postLogistic x - postLogistic y| := by
  apply (posteriorInverse_max x y).trans
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (abs_nonneg _)
  rcases le_total |x| |y| with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le

#print axioms Project04.Formal.posteriorInverse_point

theorem postLogistic_sq_le_one (x y : ℝ) :
    (postLogistic x - postLogistic y) ^ 2 ≤ 1 := by
  obtain ⟨hx, hx'⟩ := postLogistic_bounds x
  obtain ⟨hy, hy'⟩ := postLogistic_bounds y
  have h : |postLogistic x - postLogistic y| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hx, hy'], by linarith only [hy, hx']⟩
  simpa only [one_pow] using sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2

#print axioms Project04.Formal.postLogistic_sq_le_one

/-- Free Young parameter. Using the larger exponential instead of the sum
keeps the coefficient of the sum of fourth moments equal to one. -/
theorem posteriorInverse_young (x y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    t * (x - y) ^ 2 ≤ 8 * (t ^ 2 * (Real.exp (4 * |x|) + Real.exp (4 * |y|)) +
      (postLogistic x - postLogistic y) ^ 2) := by
  let E := Real.exp (max |x| |y|)
  let D := (postLogistic x - postLogistic y) ^ 2
  have hD : D ^ 2 ≤ D := by
    rw [sq]
    exact mul_le_of_le_one_right (sq_nonneg _) (postLogistic_sq_le_one x y)
  have hs : (x - y) ^ 2 ≤ 16 * E ^ 2 * D := by
    have hh := sq_le_sq.mpr ((posteriorInverse_max x y).trans (le_abs_self _))
    rw [mul_pow, sq_abs, mul_pow] at hh
    simpa only [show (4 : ℝ) ^ 2 = 16 by norm_num] using hh
  have hm : E ^ 4 ≤ Real.exp (4 * |x|) + Real.exp (4 * |y|) := by
    unfold E
    rw [← Real.exp_nat_mul, Nat.cast_ofNat]
    rcases le_total |x| |y| with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
  change t * (x - y) ^ 2 ≤ 8 * (t ^ 2 * (Real.exp (4 * |x|) + Real.exp (4 * |y|)) + D)
  linarith only [mul_le_mul_of_nonneg_left hs ht, mul_le_mul_of_nonneg_left hm (sq_nonneg t),
    hD, sq_nonneg (t * E ^ 2 - D)]

#print axioms Project04.Formal.posteriorInverse_young

/-- Optimize Young's inequality at t = A/(16 C), including zero error. -/
theorem posteriorInverse_optimize {A C δ : ℝ} (ha : 0 ≤ A) (hc : 0 < C) (hd : 0 ≤ δ)
    (h : ∀ t : ℝ, 0 ≤ t → t * A ≤ 8 * (t ^ 2 * C + δ)) :
    A ≤ 16 * Real.sqrt (C * δ) := by
  let t := A / (16 * C)
  have hp : 0 < 16 * C := mul_pos (by norm_num) hc
  have ht : 0 ≤ t := div_nonneg ha hp.le
  have he : 16 * C * t = A := mul_div_cancel₀ _ hp.ne'
  have hq := h t ht
  rw [← he] at hq
  have hs : A ^ 2 ≤ (16 * Real.sqrt (C * δ)) ^ 2 := by
    rw [← he, mul_pow (16 : ℝ) (Real.sqrt _) 2, Real.sq_sqrt (mul_nonneg hc.le hd)]
    linarith only [mul_le_mul_of_nonneg_left hq hc.le]
  have hr : 0 ≤ 16 * Real.sqrt (C * δ) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  simpa only [abs_of_nonneg ha, abs_of_nonneg hr] using sq_le_sq.mp hs

#print axioms Project04.Formal.posteriorInverse_optimize

section Integral

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {x y : Ω → ℝ}

/-- Integrability of both losses is proved, rather than relying on a
convention about integrals of nonintegrable functions. -/
theorem posteriorInverse_integrable (hx : Measurable x) (hy : Measurable y)
    (hm : Integrable (fun ω => Real.exp (4 * |x ω|) + Real.exp (4 * |y ω|)) μ) :
    Integrable (fun ω => (postLogistic (x ω) - postLogistic (y ω)) ^ 2) μ ∧
    Integrable (fun ω => (x ω - y ω) ^ 2) μ := by
  have hf : Continuous postLogistic := continuous_iff_continuousAt.mpr
    (fun z => (postLogistic_deriv z).continuousAt)
  have hp : Integrable (fun ω => (postLogistic (x ω) - postLogistic (y ω)) ^ 2) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact (((hf.measurable.comp hx).sub (hf.measurable.comp hy)).pow_const
        (2 : ℕ)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_sq]
      exact postLogistic_sq_le_one _ _
  refine ⟨hp, ((hm.add'' hp).const_mul (8 : ℝ)).mono'
    ((hx.sub hy).pow_const (2 : ℕ)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)⟩
  rw [Real.norm_eq_abs, abs_sq]
  simpa only [one_pow, one_mul] using posteriorInverse_young (x ω) (y ω) zero_le_one

#print axioms Project04.Formal.posteriorInverse_integrable

/-- A finite-measure bridge from posterior MSE to log-likelihood MSE.
With δ = 5η this gives RMS at most 4 (5 C η)^(1/4). -/
theorem posteriorInverse_mse {C δ : ℝ} (hx : Measurable x) (hy : Measurable y)
    (hm : Integrable (fun ω => Real.exp (4 * |x ω|) + Real.exp (4 * |y ω|)) μ)
    (hc : 0 < C)
    (hC : (∫ ω, Real.exp (4 * |x ω|) + Real.exp (4 * |y ω|) ∂μ) ≤ C)
    (hδ : (∫ ω, (postLogistic (x ω) - postLogistic (y ω)) ^ 2 ∂μ) ≤ δ) :
    (∫ ω, (x ω - y ω) ^ 2 ∂μ) ≤ 16 * Real.sqrt (C * δ) := by
  obtain ⟨hp, hi⟩ := posteriorInverse_integrable hx hy hm
  have hd : 0 ≤ δ := (integral_nonneg (fun _ => sq_nonneg _)).trans hδ
  apply posteriorInverse_optimize (integral_nonneg (fun _ => sq_nonneg _)) hc hd
  intro t ht
  have h := integral_mono (hi.const_mul t)
    (((hm.const_mul (t ^ 2)).add'' hp).const_mul (8 : ℝ))
    (fun ω => posteriorInverse_young (x ω) (y ω) ht)
  rw [integral_const_mul, integral_const_mul, integral_add (hm.const_mul (t ^ 2)) hp,
    integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hC (sq_nonneg t)) hδ) (by norm_num))

#print axioms Project04.Formal.posteriorInverse_mse

end Integral

/-- The couplings, observation spaces and indices may all vary. -/
theorem posteriorInverse_tendsto {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)]
    {x y : ∀ i, Ω i → ℝ} {C : ℝ} {δ : ι → ℝ}
    (hx : ∀ i, Measurable (x i)) (hy : ∀ i, Measurable (y i))
    (hm : ∀ i, Integrable (fun ω => Real.exp (4 * |x i ω|) + Real.exp (4 * |y i ω|)) (μ i))
    (hc : 0 < C)
    (hC : ∀ i, (∫ ω, Real.exp (4 * |x i ω|) + Real.exp (4 * |y i ω|) ∂μ i) ≤ C)
    (hδ : ∀ i, (∫ ω, (postLogistic (x i ω) - postLogistic (y i ω)) ^ 2 ∂μ i) ≤ δ i)
    (hlim : Tendsto δ l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, (x i ω - y i ω) ^ 2 ∂μ i) l (𝓝 0) := by
  have hu : Tendsto (fun i => 16 * Real.sqrt (C * δ i)) l (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using ((hlim.const_mul C).sqrt.const_mul 16)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun i => posteriorInverse_mse (hx i) (hy i) (hm i) hc (hC i) (hδ i))

#print axioms Project04.Formal.posteriorInverse_tendsto

end Project04.Formal
