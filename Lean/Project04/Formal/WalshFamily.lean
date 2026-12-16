import Project04.Formal.WalshTransform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.NormNum

/-! A Walsh family on every binary cube, transported to Fin (2^r).
The first index always labels the all-false vector. -/

namespace Project04.Formal

def walshFamilyFirst (r : ℕ) : Fin (2 ^ r) := ⟨0, pow_pos (by decide) r⟩

/-- Any enumeration suffices after moving the trivial character to index zero. -/
noncomputable def walshFamilyIndex (r : ℕ) : Fin (2 ^ r) ≃ (Fin r → Bool) :=
  let e : Fin (2 ^ r) ≃ (Fin r → Bool) :=
    (Fintype.equivFinOfCardEq (α := Fin r → Bool)
      (n := 2 ^ r) (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])).symm
  e.trans (Equiv.swap (e (walshFamilyFirst r)) (fun _ => false))

noncomputable def walshFamilyBit (a b : Bool) : ℝ :=
  if a = true ∧ b = true then -1 else 1

noncomputable def walshFamilySign (r : ℕ) (i j : Fin (2 ^ r)) : ℝ :=
  ∏ t, walshFamilyBit (walshFamilyIndex r i t) (walshFamilyIndex r j t)

/-- The normalized matrix A = H / √m. -/
noncomputable def walshFamily (r : ℕ) (i j : Fin (2 ^ r)) : ℝ :=
  walshFamilySign r i j * (Real.sqrt ((2 ^ r : ℕ) : ℝ))⁻¹

theorem walshFamily_index (r : ℕ) :
    walshFamilyIndex r (walshFamilyFirst r) = fun _ => false := by
  simp only [walshFamilyIndex, Equiv.trans_apply, Equiv.swap_apply_left]

theorem walshFamily_bit (a b : Bool) :
    (∑ c : Bool, walshFamilyBit a c * walshFamilyBit b c) =
      if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [Fintype.sum_bool, walshFamilyBit]

/-- The sum over the cube factors into r two-point sums. -/
theorem walshFamily_cube (r : ℕ) (a b : Fin r → Bool) :
    (∑ c : Fin r → Bool, (∏ t, walshFamilyBit (a t) (c t)) *
      (∏ t, walshFamilyBit (b t) (c t))) =
      if a = b then ((2 ^ r : ℕ) : ℝ) else 0 := by
  calc
    _ = ∏ t, ∑ x : Bool, walshFamilyBit (a t) x * walshFamilyBit (b t) x := by
      rw [Fintype.prod_sum (κ := fun _ => Bool)
        (fun t : Fin r => fun x => walshFamilyBit (a t) x * walshFamilyBit (b t) x)]
      simp only [Finset.prod_mul_distrib]
    _ = _ := by
      simp only [walshFamily_bit]
      by_cases hab : a = b
      · subst b
        simp
      · rw [if_neg hab]
        have hex : ∃ t, a t ≠ b t := by
          by_contra h
          exact hab (funext fun t => by
            by_contra hn
            exact h ⟨t, hn⟩)
        obtain ⟨t, ht⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

theorem walshFamily_signed (r : ℕ) (i j : Fin (2 ^ r)) :
    walshFamilySign r i j ^ 2 = 1 := by
  rw [sq, walshFamilySign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one (fun t _ => ?_)
  unfold walshFamilyBit
  split <;> norm_num

/-- H Hᵀ = m I for m = 2^r, including the one-point cube. -/
theorem walshFamily_gram (r : ℕ) (i k : Fin (2 ^ r)) :
    (∑ j, walshFamilySign r i j * walshFamilySign r k j) =
      if i = k then ((2 ^ r : ℕ) : ℝ) else 0 := by
  let e := walshFamilyIndex r
  calc
    _ = ∑ c : Fin r → Bool, (∏ t, walshFamilyBit (e i t) (c t)) *
        (∏ t, walshFamilyBit (e k t) (c t)) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [walshFamily_cube]
      by_cases h : i = k
      · rw [if_pos (congrArg e h), if_pos h]
      · have hne : e i ≠ e k := fun he => h (e.injective he)
        rw [if_neg hne, if_neg h]

theorem walshFamily_symm (r : ℕ) (i j : Fin (2 ^ r)) :
    walshFamily r i j = walshFamily r j i := by
  unfold walshFamily walshFamilySign
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [walshFamilyBit, and_comm]

theorem walshFamily_pos (r : ℕ) : 0 < ((2 ^ r : ℕ) : ℝ) :=
  Nat.cast_pos.mpr (pow_pos (by decide) r)

theorem walshFamily_rows (r : ℕ) : walshRows (walshFamily r) := by
  intro i k
  calc
    _ = (∑ j, walshFamilySign r i j * walshFamilySign r k j) *
        ((Real.sqrt ((2 ^ r : ℕ) : ℝ))⁻¹) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold walshFamily
      ring
    _ = _ := by
      rw [walshFamily_gram, inv_pow, Real.sq_sqrt (walshFamily_pos r).le]
      by_cases h : i = k
      · rw [if_pos h, if_pos h, mul_inv_cancel₀ (walshFamily_pos r).ne']
      · rw [if_neg h, if_neg h, zero_mul]

theorem walshFamily_cols (r : ℕ) : walshCols (walshFamily r) := by
  intro j k
  calc
    _ = ∑ i, walshFamily r j i * walshFamily r k i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [walshFamily_symm r i j, walshFamily_symm r i k]
    _ = _ := walshFamily_rows r j k

theorem walshFamily_first (r : ℕ) (j : Fin (2 ^ r)) :
    walshFamily r (walshFamilyFirst r) j = (Real.sqrt ((2 ^ r : ℕ) : ℝ))⁻¹ := by
  simp [walshFamily, walshFamilySign, walshFamily_index, walshFamilyBit]

theorem walshFamily_centered (r : ℕ) (i : Fin (2 ^ r)) (hi : i ≠ walshFamilyFirst r) :
    (∑ j, walshFamily r i j) = 0 := by
  have h := walshFamily_rows r i (walshFamilyFirst r)
  simp only [walshFamily_first, if_neg hi, ← Finset.sum_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (inv_ne_zero (Real.sqrt_pos.mpr (walshFamily_pos r)).ne')

/-- Column energy after replacing the constant row by the null score. -/
theorem walshFamily_drop (r : ℕ) (j : Fin (2 ^ r)) :
    (∑ i, (if i = walshFamilyFirst r then 0 else walshFamily r i j) ^ 2) =
      1 - ((2 ^ r : ℕ) : ℝ)⁻¹ := by
  rw [walshTransform_drop (walshFamily_cols r), walshFamily_first,
    inv_pow, Real.sq_sqrt (walshFamily_pos r).le]

theorem walshFamily_score (r : ℕ) (N : Fin (2 ^ r) → ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (ht : (∑ j, (N j : ℝ)) = ((2 ^ r : ℕ) : ℝ) * ρ) :
    walshEmpirical (walshFamily r) (walshFamilyFirst r) N ρ =
      walshApply (walshFamily r) (walshCentered N ρ) :=
  walshTransform_score (walshFamily_rows r) (walshFamily_first r)
    (inv_ne_zero (Real.sqrt_pos.mpr (walshFamily_pos r)).ne') hρ ht

end Project04.Formal

#print axioms Project04.Formal.walshFamilyFirst
#print axioms Project04.Formal.walshFamilyIndex
#print axioms Project04.Formal.walshFamilyBit
#print axioms Project04.Formal.walshFamilySign
#print axioms Project04.Formal.walshFamily
#print axioms Project04.Formal.walshFamily_index
#print axioms Project04.Formal.walshFamily_bit
#print axioms Project04.Formal.walshFamily_cube
#print axioms Project04.Formal.walshFamily_signed
#print axioms Project04.Formal.walshFamily_gram
#print axioms Project04.Formal.walshFamily_symm
#print axioms Project04.Formal.walshFamily_pos
#print axioms Project04.Formal.walshFamily_rows
#print axioms Project04.Formal.walshFamily_cols
#print axioms Project04.Formal.walshFamily_first
#print axioms Project04.Formal.walshFamily_centered
#print axioms Project04.Formal.walshFamily_drop
#print axioms Project04.Formal.walshFamily_score
