import Project04.Formal.WalshCovariance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Walsh log likelihood is exactly affine in the
normalized score on every ordered sample for a non-null parameter. -/

namespace Project04.Formal
open Real

noncomputable def walshLogIntercept (n : ℕ) : ℝ :=
  (n : ℝ) / 2 * (log (1 + walshModelTilt n) + log (1 - walshModelTilt n))

noncomputable def walshLogSlope (n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) / 2 * (log (1 + walshModelTilt n) - log (1 - walshModelTilt n))

#print axioms Project04.Formal.walshLogIntercept
#print axioms Project04.Formal.walshLogSlope

variable {r n : ℕ}

theorem walshLogRatio_range (hn : 0 < n) :
    0 < walshModelTilt n ∧ walshModelTilt n < 1 ∧
    2 / 3 ≤ Real.sqrt (n : ℝ) * walshModelTilt n ∧
    Real.sqrt (n : ℝ) * walshModelTilt n ≤ 1 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hs : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr h1
  have hs0 : 0 < Real.sqrt (n : ℝ) := lt_of_lt_of_le zero_lt_one hs
  have hp : 0 < 1 / (4 * (n : ℝ)) :=
    div_pos zero_lt_one (by linarith only [h1])
  have hh : 1 / (4 * (n : ℝ)) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [h1])
  have lo : 2 / 3 ≤ Real.sqrt (1 - 1 / (4 * (n : ℝ))) :=
    Real.le_sqrt_of_sq_le (by linarith only [hh])
  have hi : Real.sqrt (1 - 1 / (4 * (n : ℝ))) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by linarith only [hp])
  unfold walshModelTilt
  rw [mul_div_cancel₀ _ hs0.ne']
  exact ⟨div_pos (by linarith only [lo]) hs0,
    (div_lt_iff₀ hs0).mpr (by linarith only [hi, hs]), lo, hi.le⟩

#print axioms Project04.Formal.walshLogRatio_range

/-- A lower bound for the slope, uniform in sample size. -/
theorem walshLogRatio_slope (hn : 0 < n) : 1 / 2 ≤ walshLogSlope n := by
  obtain ⟨hp, ht, hlo, _⟩ := walshLogRatio_range hn
  have h1 : 0 < 1 + walshModelTilt n := by linarith only [hp]
  have h2 : (1 + walshModelTilt n)⁻¹ ≤ 1 - walshModelTilt n / 2 := by
    rw [← one_div, div_le_iff₀ h1]
    nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr ht.le)]
  have h3 : 3 / 2 * walshModelTilt n ≤
      log (1 + walshModelTilt n) - log (1 - walshModelTilt n) := by
    linarith only [h2, Real.one_sub_inv_le_log_of_pos h1,
      Real.log_le_sub_one_of_pos (sub_pos.mpr ht)]
  unfold walshLogSlope
  linarith only [hlo, mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (n : ℝ))]

#print axioms Project04.Formal.walshLogRatio_slope

/-- Multiplication by the size of the cube cancels the common uniform mass. -/
theorem walshLogRatio_factor (r n : ℕ) (i j : Fin (2 ^ r)) :
    walshModelMass r n i j / walshModelMass r n (walshFamilyFirst r) j =
      1 + walshModelTilt n * walshModelScore r i j := by
  rw [walshModel_null, walshModelMass, div_div_eq_mul_div, div_one,
    div_mul_cancel₀ _ (walshFamily_pos r).ne']

#print axioms Project04.Formal.walshLogRatio_factor

theorem walshLogRatio_cell (n : ℕ) {i : Fin (2 ^ r)}
    (hi : i ≠ walshFamilyFirst r) (j : Fin (2 ^ r)) :
    log (walshModelMass r n i j / walshModelMass r n (walshFamilyFirst r) j) =
      (log (1 + walshModelTilt n) + log (1 - walshModelTilt n)) / 2 +
      (log (1 + walshModelTilt n) - log (1 - walshModelTilt n)) / 2 *
        walshModelScore r i j := by
  have hg := walshModel_square r i j
  rw [if_neg hi] at hg
  rw [walshLogRatio_factor]
  rcases sq_eq_one_iff.mp hg with h | h
  · rw [h, mul_one]
    ring
  · rw [h, mul_neg_one, ← sub_eq_add_neg]
    ring

#print axioms Project04.Formal.walshLogRatio_cell

/-- No distributional approximation is used in this identity. -/
theorem walshLogRatio_formula (hn : 0 < n) {i : Fin (2 ^ r)}
    (hi : i ≠ walshFamilyFirst r) (x : Fin n → Fin (2 ^ r)) :
    log (productContiguityPath n (walshModelMass r n i) x /
      productContiguityPath n (walshModelMass r n (walshFamilyFirst r)) x) =
      walshLogIntercept n + walshLogSlope n * walshCovarianceSum n (walshModelScore r i) x := by
  have hs := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).ne'
  have hscale (b s : ℝ) : Real.sqrt (n : ℝ) / 2 * b * (s / Real.sqrt (n : ℝ)) =
      b / 2 * s := by
    calc
      _ = b / 2 * (Real.sqrt (n : ℝ) * (s / Real.sqrt (n : ℝ))) := by ring
      _ = _ := by rw [mul_div_cancel₀ _ hs]
  unfold productContiguityPath
  rw [← Finset.prod_div_distrib, Real.log_prod _ _ (fun a _ =>
    (div_pos (walshModel_positive r hn i (x a))
      (walshModel_positive r hn (walshFamilyFirst r) (x a))).ne')]
  simp_rw [walshLogRatio_cell n hi]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, walshLogIntercept, walshLogSlope,
    walshCovarianceSum, hscale]
  ring

#print axioms Project04.Formal.walshLogRatio_formula

/-- The baseline does not carry the non-null intercept. -/
theorem walshLogRatio_null (x : Fin n → Fin (2 ^ r)) :
    log (productContiguityPath n (walshModelMass r n (walshFamilyFirst r)) x /
      productContiguityPath n (walshModelMass r n (walshFamilyFirst r)) x) = 0 ∧
    walshCovarianceSum n (walshModelScore r (walshFamilyFirst r)) x = 0 := by
  simp [walshCovarianceSum, walshModelScore]

#print axioms Project04.Formal.walshLogRatio_null

theorem walshLogRatio_recover (hn : 0 < n) {i : Fin (2 ^ r)}
    (hi : i ≠ walshFamilyFirst r) (x : Fin n → Fin (2 ^ r)) :
    (log (productContiguityPath n (walshModelMass r n i) x /
      productContiguityPath n (walshModelMass r n (walshFamilyFirst r)) x) -
      walshLogIntercept n) / walshLogSlope n =
      walshCovarianceSum n (walshModelScore r i) x := by
  have hp : 0 < walshLogSlope n := lt_of_lt_of_le (by norm_num) (walshLogRatio_slope hn)
  rw [walshLogRatio_formula hn hi x, add_sub_cancel_left, mul_div_cancel_left₀ _ hp.ne']

#print axioms Project04.Formal.walshLogRatio_recover

theorem walshLogRatio_base (hn : 0 < n) :
    0 < 1 / (2 * (n : ℝ)) ∧ 1 / (2 * (n : ℝ)) ≤ 1 / 2 ∧
    (1 + walshModelTilt n) * (1 - walshModelTilt n) =
      (1 - 1 / (2 * (n : ℝ))) ^ 2 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hs : walshModelTilt n ^ 2 = (1 - 1 / (4 * (n : ℝ))) / (n : ℝ) := by
    apply (eq_div_iff (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne').mpr
    rw [mul_comm, walshModel_tilt hn]
  refine ⟨div_pos zero_lt_one (by linarith only [h1]),
    one_div_le_one_div_of_le (by norm_num) (by linarith only [h1]), ?_⟩
  calc
    _ = 1 - walshModelTilt n ^ 2 := by ring
    _ = _ := by rw [hs]; ring

#print axioms Project04.Formal.walshLogRatio_base

theorem walshLogRatio_intercept (hn : 0 < n) :
    walshLogIntercept n = (n : ℝ) * log (1 - 1 / (2 * (n : ℝ))) := by
  obtain ⟨hp, ht, _, _⟩ := walshLogRatio_range hn
  have ha : 0 < 1 + walshModelTilt n := by linarith only [hp]
  rw [walshLogIntercept, ← Real.log_mul ha.ne' (sub_pos.mpr ht).ne',
    (walshLogRatio_base hn).2.2, Real.log_pow, Nat.cast_ofNat]
  ring

#print axioms Project04.Formal.walshLogRatio_intercept

theorem walshLogRatio_interceptBounds (hn : 0 < n) :
    -1 ≤ walshLogIntercept n ∧ walshLogIntercept n ≤ -(1 / 2) := by
  rw [walshLogRatio_intercept hn]
  obtain ⟨hx, hu, _⟩ := walshLogRatio_base hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc : (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 / 2 := by
    calc
      _ = (n : ℝ) / (n : ℝ) / 2 := by ring
      _ = _ := by rw [div_self hp.ne']
  have ha : 0 < 1 - 1 / (2 * (n : ℝ)) := by linarith only [hu]
  have hl : (1 - 1 / (2 * (n : ℝ)))⁻¹ ≤ 1 + 2 * (1 / (2 * (n : ℝ))) := by
    rw [← one_div, div_le_iff₀ ha]
    nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hu)]
  constructor
  · linarith only [hc, mul_le_mul_of_nonneg_left hl hp.le,
      mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos ha) hp.le]
  · linarith only [hc, mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ha) hp.le]

#print axioms Project04.Formal.walshLogRatio_interceptBounds

theorem walshLogRatio_slopeUpper (hn : 0 < n) : walshLogSlope n ≤ 8 := by
  obtain ⟨hp, ht, _, hsn⟩ := walshLogRatio_range hn
  obtain ⟨_, hu, he⟩ := walshLogRatio_base hn
  have hs : (1 / 2 : ℝ) ^ 2 ≤ (1 - 1 / (2 * (n : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hu]) 2
  have hb : walshModelTilt n ≤ 7 / 8 := by
    nlinarith only [he, hs, sq_nonneg (walshModelTilt n - 7 / 8)]
  have ha : 0 < 1 + walshModelTilt n := by linarith only [hp]
  have hd : 0 < 1 - walshModelTilt n := sub_pos.mpr ht
  have hh : log (1 + walshModelTilt n) - log (1 - walshModelTilt n) ≤
      16 * walshModelTilt n := by
    rw [← Real.log_div ha.ne' hd.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos ha hd)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hd]
    nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hb)]
  unfold walshLogSlope
  linarith only [hsn, mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (n : ℝ))]

#print axioms Project04.Formal.walshLogRatio_slopeUpper

end Project04.Formal
