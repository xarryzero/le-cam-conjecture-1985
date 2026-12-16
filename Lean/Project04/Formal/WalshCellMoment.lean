import Project04.Formal.WalshSample
import Project04.Formal.WalshCovariance

/-! Exact occupancy moments obtained from a centered one-cell
indicator. No count distribution is assumed independently of the path law. -/

namespace Project04.Formal

open Finset

variable {m n : ℕ} {p : Fin m → ℝ}

noncomputable def walshCellCentered (p : Fin m → ℝ) (j i : Fin m) : ℝ :=
  (if i = j then 1 else 0) - p j

theorem walshCellMoment_center (hp : IsLaw p) (j : Fin m) :
    risk p (walshCellCentered p j) = 0 := by
  simp only [risk, walshCellCentered, mul_sub, mul_ite, mul_one, mul_zero,
    sum_sub_distrib, ← sum_mul, hp.2, one_mul]
  simp

theorem walshCellMoment_single (hp : IsLaw p) (j : Fin m) :
    risk p (fun i => walshCellCentered p j i * walshCellCentered p j i) =
      p j * (1 - p j) := by
  have hz : (∑ i, p i * walshCellCentered p j i) = 0 := walshCellMoment_center hp j
  unfold risk
  calc
    _ = ∑ i, ((if i = j then p j * (1 - p j) else 0) -
          p i * walshCellCentered p j i * p j) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i = j
      · subst i
        simp only [walshCellCentered, if_true]
        ring
      · simp only [walshCellCentered, if_neg h]
        ring
    _ = _ := by
      rw [sum_sub_distrib, ← sum_mul, hz, zero_mul, sub_zero]
      simp

theorem walshCellMoment_count (p : Fin m → ℝ) (j : Fin m) (x : Fin n → Fin m) :
    (∑ a, walshCellCentered p j (x a)) = (walshSampleCount x j : ℝ) - (n : ℝ) * p j := by
  simp only [walshCellCentered, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul,
    walshSampleCount, natCast_card_filter]

theorem walshCellMoment_mean (n : ℕ) (hp : IsLaw p) (j : Fin m) :
    risk (productContiguityPath n p)
      (fun x => (walshSampleCount x j : ℝ) - (n : ℝ) * p j) = 0 := by
  simp only [← walshCellMoment_count]
  rw [walshCovariance_sum _ (fun a (x : Fin n → Fin m) => walshCellCentered p j (x a))]
  simp only [walshCovariance_single hp, walshCellMoment_center hp, sum_const_zero]

/-- For every finite alphabet and positive sample size the exact second
central moment is n pⱼ (1 - pⱼ). -/
theorem walshCellMoment_iid (hn : 0 < n) (hp : IsLaw p) (j : Fin m) :
    risk (productContiguityPath n p)
      (fun x => ((walshSampleCount x j : ℝ) - (n : ℝ) * p j) ^ 2) =
      (n : ℝ) * p j * (1 - p j) := by
  have h := walshCovariance_iid hn hp (walshCellCentered p j) (walshCellCentered p j)
    (walshCellMoment_center hp j)
  have he (x : Fin n → Fin m) :
      walshCovarianceSum n (walshCellCentered p j) x *
        walshCovarianceSum n (walshCellCentered p j) x =
      ((walshSampleCount x j : ℝ) - (n : ℝ) * p j) ^ 2 / (n : ℝ) := by
    unfold walshCovarianceSum
    rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n), walshCellMoment_count, sq]
  simp only [he] at h
  rw [walshCovariance_div, walshCellMoment_single hp, div_eq_iff (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'] at h
  rw [h]
  ring

/-- At n = m = 2^r the reference mean count equals one in every cell. -/
theorem walshCellMoment (r : ℕ) (j : Fin (2 ^ r)) :
    risk (productContiguityPath (2 ^ r) (walshModelMass r (2 ^ r) (walshFamilyFirst r)))
      (fun x => ((walshSampleCount x j : ℝ) - 1) ^ 2) = 1 - 1 / ((2 ^ r : ℕ) : ℝ) := by
  have hn : 0 < (2 ^ r : ℕ) := pow_pos (by decide) r
  have h := walshCellMoment_iid hn (walshModel_law r hn (walshFamilyFirst r)) j
  simpa only [walshModel_null, mul_div_cancel₀ _ (walshFamily_pos r).ne', one_mul] using h

end Project04.Formal

#print axioms Project04.Formal.walshCellCentered
#print axioms Project04.Formal.walshCellMoment_center
#print axioms Project04.Formal.walshCellMoment_single
#print axioms Project04.Formal.walshCellMoment_count
#print axioms Project04.Formal.walshCellMoment_mean
#print axioms Project04.Formal.walshCellMoment_iid
#print axioms Project04.Formal.walshCellMoment
