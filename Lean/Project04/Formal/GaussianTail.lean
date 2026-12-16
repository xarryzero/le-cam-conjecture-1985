import Mathlib.Probability.Distributions.Gaussian

/-! The lower tail is fixed by a single Gaussian marginal, whatever
joint law is used for the Walsh coupling. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Project04.Formal

/-- Every nondegenerate real Gaussian gives positive mass to every finite left tail. -/
theorem gaussianTail_nonzero_var (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    0 < (gaussianReal m v).real (Set.Iic a) := by
  rw [measureReal_def]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro h
  have hvol : volume (Set.Iic a) = 0 := gaussianReal_absolutelyContinuous' m hv h
  rw [Real.volume_Iic] at hvol
  exact ENNReal.top_ne_zero hvol

#print axioms Project04.Formal.gaussianTail_nonzero_var

/-- The standard normal tail used in the Walsh lower bound. -/
theorem gaussianTail_pos (a : ℝ) : 0 < (gaussianReal 0 1).real (Set.Iic a) :=
  gaussianTail_nonzero_var 0 one_ne_zero a

#print axioms Project04.Formal.gaussianTail_pos

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G : Ω → ℝ}

/-- The nonzero pushforward suffices for almost-everywhere measurability. -/
theorem gaussianTail_aemeasurable (hG : μ.map G = gaussianReal 0 1) :
    AEMeasurable G μ :=
  aemeasurable_of_map_neZero (by rw [hG]; infer_instance)

#print axioms Project04.Formal.gaussianTail_aemeasurable

/-- When a measurable version is needed it may be chosen with the same law. -/
theorem gaussianTail_version (hG : μ.map G = gaussianReal 0 1) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ G =ᵐ[μ] Y ∧ μ.map Y = gaussianReal 0 1 := by
  have hm := gaussianTail_aemeasurable hG
  exact ⟨hm.mk G, hm.measurable_mk, hm.ae_eq_mk, (Measure.map_congr hm.ae_eq_mk.symm).trans hG⟩

#print axioms Project04.Formal.gaussianTail_version

/-- No independence from the empirical observations is required. -/
theorem gaussianTail_eq (hG : μ.map G = gaussianReal 0 1) (a : ℝ) :
    μ.real {ω | G ω ≤ a} = (gaussianReal 0 1).real (Set.Iic a) := by
  have h : μ.map G (Set.Iic a) = μ (G ⁻¹' Set.Iic a) :=
    Measure.map_apply_of_aemeasurable (gaussianTail_aemeasurable hG) measurableSet_Iic
  rw [hG] at h
  exact congrArg ENNReal.toReal h.symm

#print axioms Project04.Formal.gaussianTail_eq

/-- At A = 1 the cutoff -(2 * (A + 1)) is -4. -/
theorem gaussianTail_negative_four (hG : μ.map G = gaussianReal 0 1) :
    μ.real {ω | G ω ≤ -4} = (gaussianReal 0 1).real (Set.Iic (-4)) ∧
    0 < μ.real {ω | G ω ≤ -4} := by
  refine ⟨gaussianTail_eq hG (-4), ?_⟩
  rw [gaussianTail_eq hG (-4)]
  exact gaussianTail_pos (-4)

#print axioms Project04.Formal.gaussianTail_negative_four

/-- The moment generating function is strictly positive at every real argument.
Mathlib's integral convention therefore forces integrability. -/
theorem gaussianTail_integrable_exp (hG : μ.map G = gaussianReal 0 1) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * G ω)) μ := by
  by_contra h
  have hz := mgf_undef h
  rw [mgf_gaussianReal hG t] at hz
  exact (Real.exp_pos _).ne' hz

#print axioms Project04.Formal.gaussianTail_integrable_exp

/-- Both exponential moments at ±1 control every natural power. -/
theorem gaussianTail_integrable_pow (hG : μ.map G = gaussianReal 0 1) (n : ℕ) :
    Integrable (fun ω => G ω ^ n) μ :=
  integrable_pow_of_integrable_exp_mul (one_ne_zero : (1 : ℝ) ≠ 0)
    (gaussianTail_integrable_exp hG 1) (gaussianTail_integrable_exp hG (-1)) n

#print axioms Project04.Formal.gaussianTail_integrable_pow

theorem gaussianTail_integrable_sq (hG : μ.map G = gaussianReal 0 1) :
    Integrable (fun ω => (G ω) ^ 2) μ :=
  gaussianTail_integrable_pow hG 2

#print axioms Project04.Formal.gaussianTail_integrable_sq

end Project04.Formal
