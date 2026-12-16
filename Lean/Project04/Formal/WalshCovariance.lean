import Project04.Formal.WalshModel
import Project04.Formal.ProductContiguity
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators

/-! Covariance of the actual normalized scores on ordered samples
from the uniform null law. The score at the trivial character is zero. -/

namespace Project04.Formal

open Finset

variable {ι : Type*} {n : ℕ}

noncomputable def walshCovarianceSum (n : ℕ) (f : ι → ℝ) (x : Fin n → ι) : ℝ :=
  (∑ a, f (x a)) / Real.sqrt (n : ℝ)

section Finite

variable [Fintype ι] {p : ι → ℝ}

theorem walshCovariance_sum {κ : Type*} [Fintype κ] (p : ι → ℝ) (f : κ → ι → ℝ) :
    risk p (fun x => ∑ a, f a x) = ∑ a, risk p (f a) := by
  simp only [risk, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem walshCovariance_div (p f : ι → ℝ) (c : ℝ) :
    risk p (fun x => f x / c) = risk p f / c := by
  simp only [risk, Finset.sum_div, mul_div_assoc]

/-- The factorization follows from a finite sum over every ordered string. -/
theorem walshCovariance_factor (p : ι → ℝ) (f : Fin n → ι → ℝ) :
    risk (productContiguityPath n p) (fun x => ∏ a, f a (x a)) =
      ∏ a, risk p (f a) := by
  unfold risk productContiguityPath
  rw [Fintype.prod_sum (κ := fun _ => ι) (fun a : Fin n => fun j => p j * f a j)]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib]

theorem walshCovariance_single (hp : IsLaw p) (a : Fin n) (f : ι → ℝ) :
    risk (productContiguityPath n p) (fun x => f (x a)) = risk p f := by
  let u (b : Fin n) (j : ι) := if b = a then f j else 1
  have hu (x : Fin n → ι) : (∏ b, u b (x b)) = f (x a) :=
    Fintype.prod_ite_eq' a (fun b => f (x b))
  have he (b : Fin n) : risk p (u b) = if b = a then risk p f else 1 := by
    by_cases hb : b = a
    · simp only [u, if_pos hb]
    · simp only [u, if_neg hb, risk, mul_one, hp.2]
  have h := walshCovariance_factor p u
  simp only [hu, he, Fintype.prod_ite_eq'] at h
  exact h

/-- A centered first factor kills every contribution at distinct times. -/
theorem walshCovariance_two (hp : IsLaw p) (a b : Fin n) (f g : ι → ℝ)
    (hf : risk p f = 0) :
    risk (productContiguityPath n p) (fun x => f (x a) * g (x b)) =
      if b = a then risk p (fun j => f j * g j) else 0 := by
  by_cases hba : b = a
  · subst b
    rw [if_pos rfl]
    exact walshCovariance_single hp a (fun j => f j * g j)
  rw [if_neg hba]
  let u (t : Fin n) (j : ι) := (if t = a then f j else 1) * (if t = b then g j else 1)
  have hu (x : Fin n → ι) : (∏ t, u t (x t)) = f (x a) * g (x b) := by
    unfold u
    rw [prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_eq']
  have ha : risk p (u a) = 0 := by
    have huf : u a = f := by
      funext j
      unfold u
      rw [if_pos rfl, if_neg (Ne.symm hba), mul_one]
    rw [huf, hf]
  have h := walshCovariance_factor p u
  simp only [hu] at h
  exact h.trans (prod_eq_zero (mem_univ a) ha)

theorem walshCovariance_center (n : ℕ) (hp : IsLaw p) (f : ι → ℝ) (hf : risk p f = 0) :
    risk (productContiguityPath n p) (walshCovarianceSum n f) = 0 := by
  unfold walshCovarianceSum
  rw [walshCovariance_div, walshCovariance_sum _ (fun a (x : Fin n → ι) => f (x a))]
  simp only [walshCovariance_single hp, hf, sum_const_zero, zero_div]

/-- Exact second moment without any large-sample approximation. -/
theorem walshCovariance_iid (hn : 0 < n) (hp : IsLaw p) (f g : ι → ℝ) (hf : risk p f = 0) :
    risk (productContiguityPath n p) (fun x => walshCovarianceSum n f x *
      walshCovarianceSum n g x) = risk p (fun j => f j * g j) := by
  let v (a b : Fin n) (x : Fin n → ι) := f (x a) * g (x b)
  have hu (a : Fin n) :
      risk (productContiguityPath n p) (fun x => ∑ b, v a b x) =
        risk p (fun j => f j * g j) := by
    rw [walshCovariance_sum _ (v a)]
    calc
      _ = ∑ b, if b = a then risk p (fun j => f j * g j) else 0 :=
        sum_congr rfl fun b _ => walshCovariance_two hp a b f g hf
      _ = _ := by simp
  have he (x : Fin n → ι) : walshCovarianceSum n f x * walshCovarianceSum n g x =
      (∑ a, ∑ b, v a b x) / (n : ℝ) := by
    unfold walshCovarianceSum v
    rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n), Fintype.sum_mul_sum]
  simp only [he]
  rw [walshCovariance_div, walshCovariance_sum _ (fun a x => ∑ b, v a b x)]
  simp only [hu, sum_const, card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'

end Finite

theorem walshCovariance_mean (r n : ℕ) (i : Fin (2 ^ r)) :
    risk (walshModelMass r n (walshFamilyFirst r)) (walshModelScore r i) = 0 := by
  simp only [risk, walshModel_null, ← mul_sum, walshModel_centered, mul_zero]

theorem walshCovariance_gram (r n : ℕ) (i k : Fin (2 ^ r)) :
    risk (walshModelMass r n (walshFamilyFirst r))
      (fun j => walshModelScore r i j * walshModelScore r k j) =
      if i = k ∧ i ≠ walshFamilyFirst r then 1 else 0 := by
  simp only [risk, walshModel_null, ← mul_sum]
  by_cases hi : i = walshFamilyFirst r
  · simp [walshModelScore, hi]
  by_cases hk : k = walshFamilyFirst r
  · simp [walshModelScore, hk, hi]
  simp only [walshModelScore, if_neg hi, if_neg hk, walshFamily_gram]
  by_cases h : i = k
  · rw [if_pos h, if_pos ⟨h, hi⟩, div_mul_cancel₀ _ (walshFamily_pos r).ne']
  · simp [h]

theorem walshCovariance_path_mean (r : ℕ) (hn : 0 < n) (i : Fin (2 ^ r)) :
    risk (productContiguityPath n (walshModelMass r n (walshFamilyFirst r)))
      (walshCovarianceSum n (walshModelScore r i)) = 0 :=
  walshCovariance_center n (walshModel_law r hn _) _ (walshCovariance_mean r n i)

theorem walshCovariance_path_cross (r : ℕ) (hn : 0 < n) (i k : Fin (2 ^ r)) :
    risk (productContiguityPath n (walshModelMass r n (walshFamilyFirst r)))
      (fun x => walshCovarianceSum n (walshModelScore r i) x *
        walshCovarianceSum n (walshModelScore r k) x) =
      if i = k ∧ i ≠ walshFamilyFirst r then 1 else 0 :=
  (walshCovariance_iid hn (walshModel_law r hn (walshFamilyFirst r))
    (walshModelScore r i) (walshModelScore r k) (walshCovariance_mean r n i)).trans
    (walshCovariance_gram r n i k)

end Project04.Formal

#print axioms Project04.Formal.walshCovarianceSum
#print axioms Project04.Formal.walshCovariance_sum
#print axioms Project04.Formal.walshCovariance_div
#print axioms Project04.Formal.walshCovariance_factor
#print axioms Project04.Formal.walshCovariance_single
#print axioms Project04.Formal.walshCovariance_two
#print axioms Project04.Formal.walshCovariance_center
#print axioms Project04.Formal.walshCovariance_iid
#print axioms Project04.Formal.walshCovariance_mean
#print axioms Project04.Formal.walshCovariance_gram
#print axioms Project04.Formal.walshCovariance_path_mean
#print axioms Project04.Formal.walshCovariance_path_cross
