import Project04.Formal.WalshFamily
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Field

/-! One-observation Walsh laws, including the null score.
The bounds are simultaneous over all binary cube dimensions. -/

namespace Project04.Formal
noncomputable section

def walshModelScore (r : ℕ) (i j : Fin (2 ^ r)) : ℝ :=
  if i = walshFamilyFirst r then 0 else walshFamilySign r i j

def walshModelTilt (n : ℕ) : ℝ :=
  Real.sqrt (1 - 1 / (4 * (n : ℝ))) / Real.sqrt (n : ℝ)

def walshModelMass (r n : ℕ) (i j : Fin (2 ^ r)) : ℝ :=
  (1 + walshModelTilt n * walshModelScore r i j) / ((2 ^ r : ℕ) : ℝ)

def walshModelEnergy (r : ℕ) (i : Fin (2 ^ r)) : ℝ :=
  ∑ j, walshModelScore r i j ^ 2 / ((2 ^ r : ℕ) : ℝ)

def walshModelRoot (r n : ℕ) (i j : Fin (2 ^ r)) : ℝ :=
  Real.sqrt (1 - walshModelEnergy r i / (4 * (n : ℝ))) +
    walshModelScore r i j / (2 * Real.sqrt (n : ℝ))

#print axioms Project04.Formal.walshModelScore
#print axioms Project04.Formal.walshModelTilt
#print axioms Project04.Formal.walshModelMass
#print axioms Project04.Formal.walshModelEnergy
#print axioms Project04.Formal.walshModelRoot

theorem walshModel_centered (r : ℕ) (i : Fin (2 ^ r)) :
    (∑ j, walshModelScore r i j) = 0 := by
  by_cases h : i = walshFamilyFirst r
  · simp [walshModelScore, h]
  · have hs := walshFamily_centered r i h
    simp only [walshFamily, ← Finset.sum_mul] at hs
    simp only [walshModelScore, if_neg h]
    exact (mul_eq_zero.mp hs).resolve_right
      (inv_ne_zero (Real.sqrt_pos.mpr (walshFamily_pos r)).ne')

#print axioms Project04.Formal.walshModel_centered

theorem walshModel_square (r : ℕ) (i j : Fin (2 ^ r)) :
    walshModelScore r i j ^ 2 = if i = walshFamilyFirst r then 0 else 1 := by
  by_cases h : i = walshFamilyFirst r <;>
    simp [walshModelScore, h, walshFamily_signed]

#print axioms Project04.Formal.walshModel_square

theorem walshModel_bound (r : ℕ) (i j : Fin (2 ^ r)) :
    |walshModelScore r i j| ≤ 1 := by
  rw [← Real.sqrt_sq_eq_abs, walshModel_square]
  split <;> norm_num

#print axioms Project04.Formal.walshModel_bound

theorem walshModel_energy (r : ℕ) (i : Fin (2 ^ r)) :
    walshModelEnergy r i = if i = walshFamilyFirst r then 0 else 1 := by
  unfold walshModelEnergy
  simp only [walshModel_square]
  rw [← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  split
  · rw [mul_zero, zero_div]
  · rw [mul_one, div_self (walshFamily_pos r).ne']

#print axioms Project04.Formal.walshModel_energy

theorem walshModel_null (r n : ℕ) (j : Fin (2 ^ r)) :
    walshModelMass r n (walshFamilyFirst r) j = 1 / ((2 ^ r : ℕ) : ℝ) := by
  simp [walshModelMass, walshModelScore]

#print axioms Project04.Formal.walshModel_null

variable {n : ℕ}

theorem walshModel_tilt (hn : 0 < n) :
    (n : ℝ) * walshModelTilt n ^ 2 = 1 - 1 / (4 * (n : ℝ)) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have h0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one h1
  have ha : 0 ≤ 1 - 1 / (4 * (n : ℝ)) := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by linarith : 0 < 4 * (n : ℝ))).mpr (by linarith)
  rw [walshModelTilt, div_pow, Real.sq_sqrt ha, Real.sq_sqrt h0.le,
    mul_div_cancel₀ _ h0.ne']

#print axioms Project04.Formal.walshModel_tilt

/-- The Walsh signs are unscaled. The null row has zero energy and
root density one. Every non-null row has energy one. -/
theorem walshModel_root (r : ℕ) (hn : 0 < n) (i j : Fin (2 ^ r)) :
    0 < walshModelRoot r n i j ∧
    walshModelRoot r n i j ^ 2 = 1 + walshModelTilt n * walshModelScore r i j := by
  unfold walshModelRoot
  rw [walshModel_energy]
  by_cases hi : i = walshFamilyFirst r
  · simp [hi, walshModelScore]
  rw [if_neg hi]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have h0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one h1
  have hs : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr h1
  have ha : 1 / (4 * (n : ℝ)) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  constructor
  · have hl : (1 : ℝ) / 2 < Real.sqrt (1 - 1 / (4 * (n : ℝ))) :=
      Real.lt_sqrt_of_sq_lt (by linarith)
    have hg := (abs_le.mp (walshModel_bound r i j)).1
    have hd : -(1 / 2 : ℝ) ≤ walshModelScore r i j / (2 * Real.sqrt (n : ℝ)) :=
      (le_div_iff₀ (by linarith : 0 < 2 * Real.sqrt (n : ℝ))).mpr (by linarith)
    linarith
  · have hg := walshModel_square r i j
    rw [if_neg hi] at hg
    rw [add_sq, Real.sq_sqrt (by linarith : 0 ≤ 1 - 1 / (4 * (n : ℝ))),
      div_pow, hg, mul_pow, Real.sq_sqrt h0.le, walshModelTilt]
    ring

#print axioms Project04.Formal.walshModel_root

theorem walshModel_positive (r : ℕ) (hn : 0 < n) (i j : Fin (2 ^ r)) :
    0 < walshModelMass r n i j := by
  obtain ⟨hp, he⟩ := walshModel_root r hn i j
  rw [walshModelMass, ← he]
  exact div_pos (pow_pos hp _) (walshFamily_pos r)

#print axioms Project04.Formal.walshModel_positive

theorem walshModel_law (r : ℕ) (hn : 0 < n) (i : Fin (2 ^ r)) :
    IsLaw (walshModelMass r n i) := by
  refine ⟨fun j => (walshModel_positive r hn i j).le, ?_⟩
  unfold walshModelMass
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, walshModel_centered,
    mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, div_self (walshFamily_pos r).ne']

#print axioms Project04.Formal.walshModel_law

/-- The common-baseline bound used for the product-law condition. -/
theorem walshModel_near (r : ℕ) (hn : 0 < n) (i j : Fin (2 ^ r)) :
    |walshModelMass r n i j - walshModelMass r n (walshFamilyFirst r) j| ≤
      1 / Real.sqrt (n : ℝ) * walshModelMass r n (walshFamilyFirst r) j := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht : 0 ≤ walshModelTilt n :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hu : walshModelTilt n ≤ 1 / Real.sqrt (n : ℝ) :=
    div_le_div_of_nonneg_right (Real.sqrt_le_one.mpr
      (sub_le_self _ (div_nonneg zero_le_one (mul_nonneg (by norm_num) hn0.le))))
      (Real.sqrt_nonneg _)
  rw [walshModel_null, walshModelMass, ← sub_div, add_sub_cancel_left, abs_div,
    abs_of_pos (walshFamily_pos r), abs_mul, abs_of_nonneg ht, ← mul_div_assoc, mul_one]
  apply div_le_div_of_nonneg_right _ (walshFamily_pos r).le
  exact (mul_le_of_le_one_right ht (walshModel_bound r i j)).trans hu

#print axioms Project04.Formal.walshModel_near

theorem walshModel_density (r : ℕ) (hn : 0 < n) (i j : Fin (2 ^ r)) :
    Real.sqrt (walshModelMass r n i j / walshModelMass r n (walshFamilyFirst r) j) =
      walshModelRoot r n i j := by
  obtain ⟨hp, he⟩ := walshModel_root r hn i j
  rw [walshModel_null, walshModelMass, ← he, div_div_eq_mul_div, div_one,
    div_mul_cancel₀ _ (walshFamily_pos r).ne', Real.sqrt_sq hp.le]

#print axioms Project04.Formal.walshModel_density

theorem walshModel_massRoot (r : ℕ) (hn : 0 < n) (i j : Fin (2 ^ r)) :
    Real.sqrt (walshModelMass r n i j) =
      walshModelRoot r n i j / Real.sqrt ((2 ^ r : ℕ) : ℝ) := by
  obtain ⟨hp, he⟩ := walshModel_root r hn i j
  rw [walshModelMass, ← he, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hp.le]

#print axioms Project04.Formal.walshModel_massRoot

theorem walshModel_deviation (r : ℕ) (hn : 0 < n) (i j : Fin (2 ^ r)) :
    (n : ℝ) * (walshModelRoot r n i j - 1) ^ 2 ≤ 1 := by
  obtain ⟨hp, he⟩ := walshModel_root r hn i j
  have ht : (n : ℝ) * walshModelTilt n ^ 2 ≤ 1 := by
    rw [walshModel_tilt hn]
    exact sub_le_self _ (div_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  have hg : walshModelScore r i j ^ 2 ≤ 1 := by
    rw [walshModel_square]
    split <;> norm_num
  calc
    _ ≤ (n : ℝ) * (walshModelRoot r n i j ^ 2 - 1) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hm : 1 ≤ (walshModelRoot r n i j + 1) ^ 2 := by nlinarith
      calc
        _ ≤ (walshModelRoot r n i j - 1) ^ 2 * (walshModelRoot r n i j + 1) ^ 2 :=
          le_mul_of_one_le_right (sq_nonneg _) hm
        _ = _ := by ring
    _ = (n : ℝ) * walshModelTilt n ^ 2 * walshModelScore r i j ^ 2 := by rw [he]; ring
    _ ≤ 1 := mul_le_one₀ ht (sq_nonneg _) hg

#print axioms Project04.Formal.walshModel_deviation

/-- Condition (B), with the sum of squared root differences as H². -/
theorem walshModel_hellinger (r : ℕ) (hn : 0 < n) (i k : Fin (2 ^ r)) :
    (n : ℝ) * (∑ j, (Real.sqrt (walshModelMass r n i j) -
      Real.sqrt (walshModelMass r n k j)) ^ 2) ≤ 4 := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _j : Fin (2 ^ r), (4 : ℝ) / ((2 ^ r : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [walshModel_massRoot r hn i j, walshModel_massRoot r hn k j, ← sub_div,
        div_pow, Real.sq_sqrt (walshFamily_pos r).le, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (walshFamily_pos r).le
      have h := mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
        (sq_nonneg (walshModelRoot r n i j + walshModelRoot r n k j - 2))
      nlinarith only [h, walshModel_deviation r hn i j, walshModel_deviation r hn k j]
    _ = 4 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (walshFamily_pos r).ne']

#print axioms Project04.Formal.walshModel_hellinger

/-- Condition (L) with one cutoff for every dimension and every row. -/
theorem walshModel_lindeberg {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (r : ℕ) (i : Fin (2 ^ r)),
      (∑ j, (if ε * Real.sqrt (n : ℝ) < |walshModelScore r i j|
        then walshModelScore r i j ^ 2 else 0) / ((2 ^ r : ℕ) : ℝ)) = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / ε) ^ 2)
  refine ⟨N, fun n hn r i => ?_⟩
  have h : (1 / ε) ^ 2 ≤ (n : ℝ) := hN.le.trans (Nat.cast_le.mpr hn)
  have hc : 1 ≤ ε * Real.sqrt (n : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp (Real.le_sqrt_of_sq_le h)
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg (not_lt_of_ge ((walshModel_bound r i j).trans hc)), zero_div]

#print axioms Project04.Formal.walshModel_lindeberg

end
end Project04.Formal
