import Project04.Basics
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Deterministic orthogonal transform in normalized coordinates.
A is H / √m. The row standing for the null parameter has score zero. -/

namespace Project04.Formal

variable {m : ℕ}

noncomputable def walshApply (A : Fin m → Fin m → ℝ) (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ j, A i j * x j

noncomputable def walshInverse (A : Fin m → Fin m → ℝ) (x : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ i, A i j * x i

/-- The row and column hypotheses are kept separate. -/
def walshRows (A : Fin m → Fin m → ℝ) : Prop :=
  ∀ i k, (∑ j, A i j * A k j) = if i = k then 1 else 0

def walshCols (A : Fin m → Fin m → ℝ) : Prop :=
  ∀ j k, (∑ i, A i j * A i k) = if j = k then 1 else 0

variable {A : Fin m → Fin m → ℝ}

theorem walshTransform_right (hr : walshRows A) (x : Fin m → ℝ) :
    walshApply A (walshInverse A x) = x := by
  funext i
  calc
    _ = ∑ k, (∑ j, A i j * A k j) * x k := by
      simp only [walshApply, walshInverse, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = x i := by
      unfold walshRows at hr
      simp [hr, ite_mul]

theorem walshTransform_left (hc : walshCols A) (x : Fin m → ℝ) :
    walshInverse A (walshApply A x) = x :=
  walshTransform_right (A := fun i j => A j i) hc x

theorem walshTransform_adjoint (A : Fin m → Fin m → ℝ) (x y : Fin m → ℝ) :
    (∑ j, walshInverse A x j * y j) = ∑ i, x i * walshApply A y i := by
  simp only [walshApply, walshInverse, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem walshTransform_sum_sq (hr : walshRows A) (x y : Fin m → ℝ) :
    (∑ i, (x i - y i) ^ 2) =
      ∑ j, (walshInverse A x j - walshInverse A y j) ^ 2 := by
  let d := fun i => x i - y i
  have h := walshTransform_adjoint A d (walshInverse A d)
  rw [walshTransform_right hr d] at h
  simpa only [d, walshInverse, mul_sub, Finset.sum_sub_distrib, sq] using h.symm

theorem walshTransform_mse (hr : walshRows A) (x y : Fin m → ℝ) :
    (∑ i, (x i - y i) ^ 2) / (m : ℝ) =
      (∑ j, (walshInverse A x j - walshInverse A y j) ^ 2) / (m : ℝ) := by
  rw [walshTransform_sum_sq hr x y]

/-- Squared coefficient norm after deleting the constant row r. -/
theorem walshTransform_drop (hc : walshCols A) (r j : Fin m) :
    (∑ i, (if i = r then 0 else A i j) ^ 2) = 1 - A r j ^ 2 := by
  apply eq_sub_iff_add_eq.mpr
  calc
    _ = (∑ i, (if i = r then 0 else A i j) ^ 2) +
        (∑ i, if i = r then A i j ^ 2 else 0) := by simp
    _ = ∑ i, A i j * A i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i = r <;> simp [h, sq]
    _ = 1 := by simpa only [if_true] using hc j j

/-- ρ is the expected count n/m in an individual cell. -/
noncomputable def walshCentered (N : Fin m → ℕ) (ρ : ℝ) (j : Fin m) : ℝ :=
  (N j : ℝ) * (Real.sqrt ρ)⁻¹ - Real.sqrt ρ

noncomputable def walshEmpirical (A : Fin m → Fin m → ℝ)
    (r : Fin m) (N : Fin m → ℕ) (ρ : ℝ) (i : Fin m) : ℝ :=
  if i = r then 0 else (∑ j, A i j * (N j : ℝ)) * (Real.sqrt ρ)⁻¹

theorem walshTransform_scale {ρ : ℝ} (hρ : 0 < ρ) :
    ρ * (Real.sqrt ρ)⁻¹ = Real.sqrt ρ := by
  rw [← div_eq_mul_inv]
  exact (div_eq_iff (Real.sqrt_pos.mpr hρ).ne').mpr (Real.mul_self_sqrt hρ.le).symm

theorem walshTransform_formula (N : Fin m → ℕ) {n : ℕ}
    (hρ : 0 < (n : ℝ) / m) (j : Fin m) :
    walshCentered N ((n : ℝ) / m) j =
      Real.sqrt ((m : ℝ) / n) * ((N j : ℝ) - (n : ℝ) / m) := by
  have hratio : (m : ℝ) / n = ((n : ℝ) / m)⁻¹ := by rw [inv_div]
  rw [walshCentered, hratio, Real.sqrt_inv, mul_comm (Real.sqrt _ )⁻¹,
    sub_mul, walshTransform_scale hρ]

theorem walshTransform_floor (N : Fin m → ℕ) (ρ : ℝ) (j : Fin m) :
    -Real.sqrt ρ ≤ walshCentered N ρ j := by
  have h : 0 ≤ (N j : ℝ) * (Real.sqrt ρ)⁻¹ :=
    mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  unfold walshCentered
  linarith only [h]

/-- The nonconstant rows already annihilate the uniform mean. On the
constant row, the total-count constraint gives exactly zero. -/
theorem walshTransform_score (hr : walshRows A) {r : Fin m} {c : ℝ}
    (hrow : ∀ j, A r j = c) (hcn : c ≠ 0)
    {N : Fin m → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (ht : (∑ j, (N j : ℝ)) = (m : ℝ) * ρ) :
    walshEmpirical A r N ρ = walshApply A (walshCentered N ρ) := by
  funext i
  by_cases hi : i = r
  · subst i
    have hz : (∑ j, walshCentered N ρ j) = 0 := by
      unfold walshCentered
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ht, mul_assoc, walshTransform_scale hρ,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sub_self]
    simp only [walshEmpirical, if_true, walshApply, hrow, ← Finset.mul_sum, hz, mul_zero]
  · have h0 := hr i r
    simp only [hrow, if_neg hi, ← Finset.sum_mul] at h0
    have hs : (∑ j, A i j) = 0 := (mul_eq_zero.mp h0).resolve_right hcn
    simp only [walshEmpirical, if_neg hi, walshApply, walshCentered, mul_sub,
      ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, zero_mul, sub_zero]

/-- Interface for a pathwise squared-error barrier. -/
theorem walshTransform_barrier (hr : walshRows A) (hc : walshCols A)
    (N : Fin m → ℕ) (ρ : ℝ) (y : Fin m → ℝ) :
    (∀ j, -Real.sqrt ρ ≤ walshCentered N ρ j) ∧
    (∑ i, (walshApply A (walshCentered N ρ) i - y i) ^ 2) / (m : ℝ) =
      (∑ j, (walshCentered N ρ j - walshInverse A y j) ^ 2) / (m : ℝ) := by
  refine ⟨walshTransform_floor N ρ, ?_⟩
  rw [walshTransform_mse hr, walshTransform_left hc]

theorem walshTransform_equal (hc : walshCols A) (N : Fin m → ℕ) (hm : 0 < (m : ℝ)) :
    walshInverse A (walshApply A (walshCentered N ((m : ℝ) / m))) =
      fun j => (N j : ℝ) - 1 := by
  rw [walshTransform_left hc, div_self hm.ne']
  funext j
  simp [walshCentered]

end Project04.Formal

#print axioms Project04.Formal.walshApply
#print axioms Project04.Formal.walshInverse
#print axioms Project04.Formal.walshRows
#print axioms Project04.Formal.walshCols
#print axioms Project04.Formal.walshTransform_right
#print axioms Project04.Formal.walshTransform_left
#print axioms Project04.Formal.walshTransform_adjoint
#print axioms Project04.Formal.walshTransform_sum_sq
#print axioms Project04.Formal.walshTransform_mse
#print axioms Project04.Formal.walshTransform_drop
#print axioms Project04.Formal.walshCentered
#print axioms Project04.Formal.walshEmpirical
#print axioms Project04.Formal.walshTransform_scale
#print axioms Project04.Formal.walshTransform_formula
#print axioms Project04.Formal.walshTransform_floor
#print axioms Project04.Formal.walshTransform_score
#print axioms Project04.Formal.walshTransform_barrier
#print axioms Project04.Formal.walshTransform_equal
