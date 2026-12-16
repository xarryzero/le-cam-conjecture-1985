import Project04.Basics
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A direct finite-alphabet sufficient condition for (C).
The sample space is the set of ordered strings, not the histogram space. -/

namespace Project04.Formal

open Finset Filter
open scoped Topology

variable {ι : Type*} {n : ℕ} {μ p q : ι → ℝ}

/-- Pointwise relative error around a common mass function. -/
def productContiguityNear (n : ℕ) (μ p : ι → ℝ) : Prop :=
  ∀ i, |p i - μ i| ≤ 1 / Real.sqrt (n : ℝ) * μ i

noncomputable def productContiguityPath (n : ℕ) (p : ι → ℝ) (x : Fin n → ι) : ℝ :=
  ∏ k, p (x k)

noncomputable def productContiguityEvent (p : ι → ℝ) (E : Finset (Fin n → ι)) : ℝ :=
  ∑ x ∈ E, productContiguityPath n p x

theorem productContiguity_floor (hn : 4 ≤ n) (hμ : ∀ i, 0 < μ i)
    (hq : productContiguityNear n μ q) (i : ι) :
    μ i / 2 ≤ q i ∧ 0 < q i := by
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 2 ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by linarith only [h4])
  have hr : 1 / Real.sqrt (n : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by linarith only [hs] : 0 < Real.sqrt (n : ℝ))).mpr
    linarith only [hs]
  have hlo : μ i / 2 ≤ q i := by
    linarith only [(abs_le.mp (hq i)).1, mul_le_mul_of_nonneg_right hr (hμ i).le]
  exact ⟨hlo, (div_pos (hμ i) zero_lt_two).trans_le hlo⟩

theorem productContiguity_cell (hn : 4 ≤ n) (hμ : ∀ i, 0 < μ i)
    (hp : productContiguityNear n μ p) (hq : productContiguityNear n μ q) (i : ι) :
    (p i - q i) ^ 2 / q i ≤ 8 / (n : ℝ) * μ i := by
  obtain ⟨hl, hpos⟩ := productContiguity_floor hn hμ hq i
  have hd : |p i - q i| ≤ 2 * (1 / Real.sqrt (n : ℝ)) * μ i := by
    have hpi := abs_le.mp (hp i)
    have hqi := abs_le.mp (hq i)
    exact abs_le.mpr ⟨by linarith only [hpi.1, hqi.2], by linarith only [hpi.2, hqi.1]⟩
  apply (div_le_iff₀ hpos).mpr
  calc
    _ = |p i - q i| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * (1 / Real.sqrt (n : ℝ)) * μ i) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
    _ = 8 / (n : ℝ) * μ i * (μ i / 2) := by
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl
      (mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) (hμ i).le)

theorem productContiguity_path_pos (hp : ∀ i, 0 < p i) (x : Fin n → ι) :
    0 < productContiguityPath n p x :=
  prod_pos fun k _ => hp (x k)

theorem productContiguity_null (hp : ∀ i, 0 < p i) (E : Finset (Fin n → ι)) :
    productContiguityEvent p E = 0 ↔ E = ∅ := by
  constructor
  · intro hz
    by_contra he
    have h : 0 < productContiguityEvent p E :=
      sum_pos (fun x _ => productContiguity_path_pos hp x) (nonempty_iff_ne_empty.mpr he)
    exact h.ne' hz
  · intro he
    rw [he, productContiguityEvent, sum_empty]

section Finite

variable [Fintype ι]

theorem productContiguity_law (n : ℕ) (hp : IsLaw p) :
    IsLaw (productContiguityPath n p) := by
  refine ⟨fun x => prod_nonneg fun k _ => hp.1 (x k), ?_⟩
  unfold productContiguityPath
  rw [← Fintype.sum_pow, hp.2, one_pow]

theorem productContiguity_chi (hn : 4 ≤ n) (hm : IsLaw μ) (hμ : ∀ i, 0 < μ i)
    (hp : productContiguityNear n μ p) (hq : productContiguityNear n μ q) :
    ∑ i, (p i - q i) ^ 2 / q i ≤ 8 / (n : ℝ) := by
  calc
    _ ≤ ∑ i, 8 / (n : ℝ) * μ i := sum_le_sum fun i _ => productContiguity_cell hn hμ hp hq i
    _ = _ := by rw [← mul_sum, hm.2, mul_one]

theorem productContiguity_second (hp : IsLaw p) (hq : IsLaw q) (hpos : ∀ i, 0 < q i) :
    (∑ i, p i ^ 2 / q i) = (∑ i, (p i - q i) ^ 2 / q i) + 1 := by
  have h (i : ι) : p i ^ 2 / q i = (p i - q i) ^ 2 / q i + 2 * p i - q i := by
    apply sub_eq_zero.mp
    have he : q i * (q i)⁻¹ = 1 := mul_inv_cancel₀ (hpos i).ne'
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc
      _ = (2 * p i - q i) * (q i * (q i)⁻¹ - 1) := by ring
      _ = 0 := by rw [he, sub_self, mul_zero]
  rw [sum_congr rfl (fun i _ => h i), sum_sub_distrib, sum_add_distrib, ← mul_sum,
    hp.2, hq.2]
  ring

/-- Exact tensorization on all ordered strings of length n. -/
theorem productContiguity_tensor (n : ℕ) (p q : ι → ℝ) :
    (∑ x : Fin n → ι, (productContiguityPath n p x) ^ 2 / productContiguityPath n q x) =
      (∑ i, p i ^ 2 / q i) ^ n := by
  rw [Fintype.sum_pow]
  refine sum_congr rfl fun x _ => ?_
  simp only [productContiguityPath, prod_div_distrib, prod_pow]

/-- Cauchy--Schwarz on the event, including the empty event. -/
theorem productContiguity_cauchy (p : ι → ℝ) (hpos : ∀ i, 0 < q i) (E : Finset ι) :
    (∑ i ∈ E, p i) ^ 2 ≤ (∑ i, p i ^ 2 / q i) * ∑ i ∈ E, q i := by
  have h0 (i : ι) := div_nonneg (sq_nonneg (p i)) (hpos i).le
  refine (sum_sq_le_sum_mul_sum_of_sq_eq_mul E (r := p) (f := fun i => p i ^ 2 / q i)
    (g := q) (fun i _ => h0 i) (fun i _ => (hpos i).le)
    (fun i _ => (div_mul_cancel₀ _ (hpos i).ne').symm)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun i _ _ => h0 i))
    (sum_nonneg fun i _ => (hpos i).le)

theorem productContiguity_bound (hn : 4 ≤ n)
    (hm : IsLaw μ) (hμ : ∀ i, 0 < μ i) (hpl : IsLaw p) (hql : IsLaw q)
    (hp : productContiguityNear n μ p) (hq : productContiguityNear n μ q) :
    (∑ i, p i ^ 2 / q i) ^ n ≤ Real.exp 8 := by
  have hpos (i : ι) := (productContiguity_floor hn hμ hq i).2
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 4) hn)
  have hbase : (∑ i, p i ^ 2 / q i) ≤ Real.exp (8 / (n : ℝ)) := by
    rw [productContiguity_second hpl hql hpos]
    linarith only [productContiguity_chi hn hm hμ hp hq, Real.add_one_le_exp (8 / (n : ℝ))]
  calc
    _ ≤ Real.exp (8 / (n : ℝ)) ^ n :=
      pow_le_pow_left₀ (sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hpos i).le) hbase n
    _ = _ := by
      rw [← Real.exp_nat_mul, mul_comm (n : ℝ), div_mul_cancel₀ _ hn'.ne']

theorem productContiguity_event (hn : 4 ≤ n)
    (hm : IsLaw μ) (hμ : ∀ i, 0 < μ i) (hpl : IsLaw p) (hql : IsLaw q)
    (hp : productContiguityNear n μ p) (hq : productContiguityNear n μ q)
    (E : Finset (Fin n → ι)) :
    (productContiguityEvent p E) ^ 2 ≤ Real.exp 8 * productContiguityEvent q E := by
  have hpos : ∀ x, 0 < productContiguityPath n q x :=
    productContiguity_path_pos (fun i => (productContiguity_floor hn hμ hq i).2)
  have h := productContiguity_cauchy (productContiguityPath n p) hpos E
  rw [productContiguity_tensor] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (productContiguity_bound hn hm hμ hpl hql hp hq) (sum_nonneg fun x _ => (hpos x).le))

end Finite

theorem productContiguity_transfer {P Q : ℕ → ℝ}
    (h : ∀ᶠ k in atTop, 0 ≤ P k ∧ (P k) ^ 2 ≤ Real.exp 8 * Q k)
    (hQ : Tendsto Q atTop (𝓝 0)) : Tendsto P atTop (𝓝 0) := by
  have hs : Tendsto (fun k => Real.sqrt (Real.exp 8 * Q k)) atTop (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using (hQ.const_mul (Real.exp 8)).sqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (h.mono fun _ hk => hk.1) (h.mono fun _ hk => Real.le_sqrt_of_sq_le hk.2)

/-- Arbitrary triangular arrays, including growing finite alphabets.
The same event is tested on both sides. No fixed parameter pair is required. -/
theorem productContiguity_mutual {α : ℕ → Type*} [∀ k, Fintype (α k)]
    (base left right : ∀ k, α k → ℝ)
    (h : ∀ᶠ k in atTop, IsLaw (base k) ∧ (∀ i, 0 < base k i) ∧
      IsLaw (left k) ∧ IsLaw (right k) ∧
      productContiguityNear k (base k) (left k) ∧ productContiguityNear k (base k) (right k))
    (E : ∀ k, Finset (Fin k → α k)) :
    Tendsto (fun k => productContiguityEvent (left k) (E k)) atTop (𝓝 0) ↔
      Tendsto (fun k => productContiguityEvent (right k) (E k)) atTop (𝓝 0) := by
  constructor
  · intro ht
    refine productContiguity_transfer ?_ ht
    filter_upwards [h, eventually_ge_atTop 4] with k hk hk4
    obtain ⟨hm, hμ, hl, hr, hpl, hpr⟩ := hk
    exact ⟨sum_nonneg fun x _ => (productContiguity_law k hr).1 x,
      productContiguity_event hk4 hm hμ hr hl hpr hpl (E k)⟩
  · intro ht
    refine productContiguity_transfer ?_ ht
    filter_upwards [h, eventually_ge_atTop 4] with k hk hk4
    obtain ⟨hm, hμ, hl, hr, hpl, hpr⟩ := hk
    exact ⟨sum_nonneg fun x _ => (productContiguity_law k hl).1 x,
      productContiguity_event hk4 hm hμ hl hr hpl hpr (E k)⟩

end Project04.Formal

#print axioms Project04.Formal.productContiguityNear
#print axioms Project04.Formal.productContiguityPath
#print axioms Project04.Formal.productContiguityEvent
#print axioms Project04.Formal.productContiguity_floor
#print axioms Project04.Formal.productContiguity_cell
#print axioms Project04.Formal.productContiguity_path_pos
#print axioms Project04.Formal.productContiguity_null
#print axioms Project04.Formal.productContiguity_law
#print axioms Project04.Formal.productContiguity_chi
#print axioms Project04.Formal.productContiguity_second
#print axioms Project04.Formal.productContiguity_tensor
#print axioms Project04.Formal.productContiguity_cauchy
#print axioms Project04.Formal.productContiguity_bound
#print axioms Project04.Formal.productContiguity_event
#print axioms Project04.Formal.productContiguity_transfer
#print axioms Project04.Formal.productContiguity_mutual
