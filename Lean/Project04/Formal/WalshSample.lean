import Project04.Formal.WalshModel
import Project04.Formal.WalshMarginal

/-! Connect an ordered sample to its histogram and to the
uniform-prior lower bound without any independence across the coupling. -/

open MeasureTheory ProbabilityTheory

namespace Project04.Formal

variable {m n : ℕ}

/-- Occupancy of cell j in the ordered sample x. -/
def walshSampleCount (x : Fin n → Fin m) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun a => x a = j).card

#print axioms Project04.Formal.walshSampleCount

theorem walshSample_weight (x : Fin n → Fin m) (f : Fin m → ℝ) :
    (∑ a, f (x a)) = ∑ j, f j * (walshSampleCount x j : ℝ) := by
  symm
  simp only [walshSampleCount, Finset.natCast_card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul_boole, if_pos (Finset.mem_univ _)]

#print axioms Project04.Formal.walshSample_weight

theorem walshSample_mass (x : Fin n → Fin m) :
    (∑ j, (walshSampleCount x j : ℝ)) = (n : ℝ) := by
  simpa using (walshSample_weight x (fun _ => 1)).symm

#print axioms Project04.Formal.walshSample_mass

theorem walshSample_total (x : Fin n → Fin m) :
    (∑ j, walshSampleCount x j) = n := by
  exact_mod_cast walshSample_mass x

#print axioms Project04.Formal.walshSample_total

/-- Equal sample size and number of cells give ρ = 1. At the first
index the score is the null score, not the constant character. -/
theorem walshSample_score (r : ℕ) (x : Fin (2 ^ r) → Fin (2 ^ r)) (i : Fin (2 ^ r)) :
    (∑ a, walshModelScore r i (x a)) / Real.sqrt ((2 ^ r : ℕ) : ℝ) =
      walshEmpirical (walshFamily r) (walshFamilyFirst r) (walshSampleCount x) 1 i := by
  by_cases hi : i = walshFamilyFirst r
  · simp [walshModelScore, walshEmpirical, hi]
  rw [walshSample_weight x (walshModelScore r i)]
  simp only [walshModelScore, walshEmpirical, if_neg hi, walshFamily,
    Real.sqrt_one, inv_one, mul_one, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

#print axioms Project04.Formal.walshSample_score

/-- Pathwise inverse transform of the original sample sums at n = m. -/
theorem walshSample_inverse (r : ℕ) (x : Fin (2 ^ r) → Fin (2 ^ r)) :
    walshInverse (walshFamily r)
        (fun i => (∑ a, walshModelScore r i (x a)) / Real.sqrt ((2 ^ r : ℕ) : ℝ)) =
      fun j => (walshSampleCount x j : ℝ) - 1 := by
  have ht : (∑ j, (walshSampleCount x j : ℝ)) = ((2 ^ r : ℕ) : ℝ) * 1 := by
    rw [walshSample_mass, mul_one]
  rw [funext (walshSample_score r x),
    walshFamily_score r (walshSampleCount x) zero_lt_one ht,
    walshTransform_left (walshFamily_cols r)]
  funext j
  simp [walshCentered]

#print axioms Project04.Formal.walshSample_inverse

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem walshSample_measurable (X : Ω → Fin n → Fin m)
    (hX : ∀ a, Measurable (fun ω => X ω a)) (j : Fin m) :
    Measurable (fun ω => (walshSampleCount (X ω) j : ℝ)) :=
  (measurable_of_finite (fun x : Fin n → Fin m => (walshSampleCount x j : ℝ))).comp
    (measurable_pi_lambda X hX)

#print axioms Project04.Formal.walshSample_measurable

/-- Uniform positive lower bound in the original score coordinates.
The sample may have any law and may be dependent on Z. -/
theorem walshSample_diagonal {r : ℕ} [IsProbabilityMeasure μ]
    (hr : 2 ≤ (2 ^ r : ℕ)) {Z : Ω → Fin (2 ^ r) → ℝ} (hZ : WalshJointLaw r μ Z)
    (X : Ω → Fin (2 ^ r) → Fin (2 ^ r)) (hX : ∀ a, Measurable (fun ω => X ω a)) :
    0 < (gaussianReal 0 1).real (Set.Iic (-4)) ∧
    (gaussianReal 0 1).real (Set.Iic (-4)) ≤
      ∫ ω, (∑ i, ((∑ a, walshModelScore r i (X ω a)) / Real.sqrt ((2 ^ r : ℕ) : ℝ)
        - Z ω i) ^ 2) / ((2 ^ r : ℕ) : ℝ) ∂μ := by
  have h := walshMarginal_diagonal hr hZ (fun ω => walshSampleCount (X ω))
    (fun j => (walshSample_measurable X hX j).aemeasurable)
    (ae_of_all μ fun ω => walshSample_mass (X ω))
  simpa only [walshSample_score] using h

#print axioms Project04.Formal.walshSample_diagonal

end Project04.Formal
