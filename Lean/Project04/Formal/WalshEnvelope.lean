import Project04.Formal.WalshPosteriorGap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Convert
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Project04.Formal.PosteriorInverse
import Project04.Formal.WalshAnyScalar
import Project04.Formal.WalshLogRatio
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Project04.Formal.PosteriorFloor

section WalshExp

/-! The actual source law in the Walsh obstruction has a uniform exponential
moment for its log likelihoods, including the zero row. -/

open MeasureTheory

namespace Project04.Formal

/-- The symmetric two-point moment bound, proved using the cached derivative API. -/
theorem walshExp_symmetric (t : ℝ) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  let f (x : ℝ) := x * (Real.exp x + Real.exp (-x)) - (Real.exp x - Real.exp (-x))
  have df (x : ℝ) : HasDerivAt f (x * (Real.exp x - Real.exp (-x))) x := by
    have hi := hasDerivAt_id' x
    have hp := Real.hasDerivAt_exp x
    have hm := hi.neg.exp
    convert (hi.mul (hp.add hm)).sub (hp.sub hm) using 1
    ring
  have hf : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · exact fun x _ => (df x).continuousAt.continuousWithinAt
    · exact fun x _ => (df x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
      rw [(df x).deriv]
      exact mul_nonneg hx' (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [hx'])))
  let g (x : ℝ) := Real.exp (-(x * x / 2)) * (Real.exp x + Real.exp (-x))
  have dg (x : ℝ) : HasDerivAt g (-(Real.exp (-(x * x / 2)) * f x)) x := by
    have hi := hasDerivAt_id' x
    convert ((hi.mul hi).div_const 2).neg.exp.mul
      ((Real.hasDerivAt_exp x).add hi.neg.exp) using 1
    unfold f
    ring
  have hg : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · exact fun x _ => (dg x).continuousAt.continuousWithinAt
    · exact fun x _ => (dg x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
      have h0 : f 0 = 0 := by simp [f]
      have hfx : 0 ≤ f x := h0.symm.le.trans
        (hf (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx') hx')
      rw [(dg x).deriv]
      exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le hfx)
  have hpos (x : ℝ) (hx : 0 ≤ x) :
      (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
    have h := hg (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    simp only [g, zero_mul, zero_div, neg_zero, Real.exp_zero, one_mul] at h
    rw [Real.exp_neg (x * x / 2), inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)] at h
    rw [sq]
    linarith only [h]
  rcases le_total 0 t with ht | ht
  · exact hpos t ht
  · simpa only [neg_neg, neg_sq, add_comm] using hpos (-t) (neg_nonneg.mpr ht)

#print axioms Project04.Formal.walshExp_symmetric

/-- Every nonzero row is a centered sign. The zero row has moment one. -/
theorem walshExp_cell (r : ℕ) {n : ℕ} (hn : 0 < n) (i : Fin (2 ^ r)) (t : ℝ) :
    risk (walshModelMass r n (walshFamilyFirst r))
      (fun j => Real.exp (t * walshModelScore r i j)) ≤ Real.exp (t ^ 2 / 2) := by
  let p := walshModelMass r n (walshFamilyFirst r)
  have hp : (∑ j, p j) = 1 := (walshModel_law r hn (walshFamilyFirst r)).2
  by_cases hi : i = walshFamilyFirst r
  · subst i
    simp only [risk, walshModelScore, if_true, mul_zero, Real.exp_zero, mul_one]
    rw [(walshModel_law r hn (walshFamilyFirst r)).2, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  let A := (Real.exp t + Real.exp (-t)) / 2
  let B := (Real.exp t - Real.exp (-t)) / 2
  have he (j : Fin (2 ^ r)) : Real.exp (t * walshModelScore r i j) =
      A + B * walshModelScore r i j := by
    have h := walshModel_square r i j
    rw [if_neg hi] at h
    unfold A B
    rcases sq_eq_one_iff.mp h with e | e
    · rw [e, mul_one]
      ring
    · rw [e, mul_neg_one]
      ring
  have hm : (∑ j, p j * walshModelScore r i j) = 0 := walshCovariance_mean r n i
  calc
    _ = ∑ j, (p j * A + B * (p j * walshModelScore r i j)) := by
      unfold risk
      refine Finset.sum_congr rfl fun j _ => ?_
      change p j * Real.exp (t * walshModelScore r i j) = _
      rw [he]
      ring
    _ = A := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp, hm,
        one_mul, mul_zero, add_zero]
    _ ≤ _ := walshExp_symmetric t

#print axioms Project04.Formal.walshExp_cell

/-- The normalized score is sub-Gaussian for any positive sample size. -/
theorem walshExp_score (r : ℕ) {n : ℕ} (hn : 0 < n) (i : Fin (2 ^ r)) (t : ℝ) :
    risk (productContiguityPath n (walshModelMass r n (walshFamilyFirst r)))
      (fun x => Real.exp (t * walshCovarianceSum n (walshModelScore r i) x)) ≤
      Real.exp (t ^ 2 / 2) := by
  let p := walshModelMass r n (walshFamilyFirst r)
  let u := t / Real.sqrt (n : ℝ)
  let F (j : Fin (2 ^ r)) := Real.exp (u * walshModelScore r i j)
  have hp : IsLaw p := walshModel_law r hn (walshFamilyFirst r)
  have hF : 0 ≤ risk p F :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hp.1 j) (Real.exp_pos _).le
  have he (x : Fin n → Fin (2 ^ r)) :
      Real.exp (t * walshCovarianceSum n (walshModelScore r i) x) = ∏ a, F (x a) := by
    unfold F u walshCovarianceSum
    rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 1
    ring
  calc
    _ = risk (productContiguityPath n p) (fun x => ∏ a, F (x a)) := by simp only [he, p]
    _ = ∏ _a : Fin n, risk p F := walshCovariance_factor p (fun _ : Fin n => F)
    _ = risk p F ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ Real.exp (u ^ 2 / 2) ^ n := pow_le_pow_left₀ hF (walshExp_cell r hn i u) n
    _ = Real.exp (t ^ 2 / 2) := by
      unfold u
      rw [← Real.exp_nat_mul, div_pow, Real.sq_sqrt (Nat.cast_nonneg n),
        ← mul_div_assoc, mul_div_cancel₀ _ (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']

#print axioms Project04.Formal.walshExp_score

/-- Bound the absolute log likelihood using only the established coefficient bounds. -/
theorem walshExp_logBound (r : ℕ) (i : Fin (2 ^ r)) (x : Fin (2 ^ r) → Fin (2 ^ r)) :
    |walshPathLog r i x| ≤ 1 + 8 * |walshCovarianceSum (2 ^ r) (walshModelScore r i) x| := by
  have hn : 0 < (2 ^ r : ℕ) := pow_pos (by decide) r
  by_cases hi : i = walshFamilyFirst r
  · subst i
    obtain ⟨h1, h2⟩ := walshLogRatio_null (n := 2 ^ r) (r := r) x
    rw [walshPathLog, h1, h2, abs_zero, mul_zero, add_zero]
    exact zero_le_one
  have ha : |walshLogIntercept (2 ^ r)| ≤ 1 := by
    obtain ⟨hl, hu⟩ := walshLogRatio_interceptBounds hn
    exact abs_le.mpr ⟨hl, by linarith only [hu]⟩
  have hb : |walshLogSlope (2 ^ r)| ≤ 8 := by
    rw [abs_of_nonneg (by linarith only [walshLogRatio_slope hn] :
      0 ≤ walshLogSlope (2 ^ r))]
    exact walshLogRatio_slopeUpper hn
  rw [walshPathLog, walshLogRatio_formula hn hi]
  refine (abs_add_le _ _).trans (add_le_add ha ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

#print axioms Project04.Formal.walshExp_logBound

theorem walshExp_envelope {z s : ℝ} (h : |z| ≤ 1 + 8 * |s|) :
    Real.exp (4 * |z|) ≤ Real.exp 4 * (Real.exp (32 * s) + Real.exp ((-32) * s)) := by
  have he : Real.exp (32 * |s|) ≤ Real.exp (32 * s) + Real.exp ((-32) * s) := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hs, mul_neg, neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  calc
    _ ≤ Real.exp (4 + 32 * |s|) := Real.exp_le_exp.mpr (by linarith only [h])
    _ ≤ _ := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le

#print axioms Project04.Formal.walshExp_envelope

/-- A constant independent of both the Walsh row and the dimension. -/
theorem walshExp (r : ℕ) (i : Fin (2 ^ r)) :
    risk (productContiguityPath (2 ^ r) (walshModelMass r (2 ^ r) (walshFamilyFirst r)))
      (fun x => Real.exp (4 * |walshPathLog r i x|)) ≤ 2 * Real.exp 516 := by
  let p := productContiguityPath (2 ^ r) (walshModelMass r (2 ^ r) (walshFamilyFirst r))
  let S := walshCovarianceSum (2 ^ r) (walshModelScore r i)
  let M (t : ℝ) (x : Fin (2 ^ r) → Fin (2 ^ r)) := Real.exp (t * S x)
  have hn : 0 < (2 ^ r : ℕ) := pow_pos (by decide) r
  have hp : IsLaw p := productContiguity_law _ (walshModel_law r hn (walshFamilyFirst r))
  have hm (t : ℝ) : risk p (M t) ≤ Real.exp (t ^ 2 / 2) := walshExp_score r hn i t
  calc
    _ ≤ ∑ x, Real.exp 4 * (p x * M 32 x + p x * M (-32) x) := by
      unfold risk
      refine Finset.sum_le_sum fun x _ => ?_
      have h : Real.exp (4 * |walshPathLog r i x|) ≤
          Real.exp 4 * (M 32 x + M (-32) x) := walshExp_envelope (walshExp_logBound r i x)
      refine (mul_le_mul_of_nonneg_left h (hp.1 x)).trans ?_
      exact le_of_eq (by ring)
    _ = Real.exp 4 * (risk p (M 32) + risk p (M (-32))) := by
      unfold risk
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ Real.exp 4 * (Real.exp ((32 : ℝ) ^ 2 / 2) + Real.exp ((-32 : ℝ) ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hm 32) (hm (-32))) (Real.exp_pos _).le
    _ = 2 * Real.exp 516 := by
      rw [show (32 : ℝ) ^ 2 / 2 = 512 by norm_num,
        show (-32 : ℝ) ^ 2 / 2 = 512 by norm_num,
        show (516 : ℝ) = 4 + 512 by norm_num, Real.exp_add]
      ring

#print axioms Project04.Formal.walshExp

/-- Transport the finite bound to any coupling with the prescribed source marginal. -/
theorem walshExp_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r : ℕ} {X : Ω → Fin (2 ^ r) → Fin (2 ^ r)}
    (hX : Measurable X)
    (hl : ∀ x, μ.real {ω | X ω = x} =
      productContiguityPath (2 ^ r) (walshModelMass r (2 ^ r) (walshFamilyFirst r)) x)
    (i : Fin (2 ^ r)) :
    Integrable (fun ω => Real.exp (4 * |walshPathLog r i (X ω)|)) μ ∧
      (∫ ω, Real.exp (4 * |walshPathLog r i (X ω)|) ∂μ) ≤ 2 * Real.exp 516 := by
  obtain ⟨hint, he⟩ := walshPathLaw hX hl (fun x => Real.exp (4 * |walshPathLog r i x|))
  exact ⟨hint, he.trans_le (walshExp r i)⟩

#print axioms Project04.Formal.walshExp_integral

end Project04.Formal

end WalshExp

section GaussianOverlap

/-! A positive lower bound on the mean equal-prior posterior
controls a fourth exponential moment of any Gaussian log likelihood ratio. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Project04.Formal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Y : Ω → ℝ} {v : ℝ≥0} {m : ℝ}

/-- Finite exponential moments at all real arguments, also for point masses. -/
theorem gaussianOverlap_exp (hz : μ.map Y = gaussianReal m v) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * Y ω)) μ := by
  by_contra h
  have h0 := mgf_undef h
  rw [mgf_gaussianReal hz t] at h0
  exact (Real.exp_pos _).ne' h0

#print axioms Project04.Formal.gaussianOverlap_exp

theorem gaussianOverlap_integrable (hz : μ.map Y = gaussianReal m v) : Integrable Y μ := by
  simpa only [pow_one] using
    integrable_pow_of_integrable_exp_mul (one_ne_zero : (1 : ℝ) ≠ 0)
      (gaussianOverlap_exp hz 1) (gaussianOverlap_exp hz (-1)) 1

#print axioms Project04.Formal.gaussianOverlap_integrable

/-- The centered Gaussian is invariant under reflection. -/
theorem gaussianOverlap_zero (v : ℝ≥0) :
    (∫ x, x ∂gaussianReal 0 v) = 0 := by
  have hs : (⟨(-1 : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) = 1 := by
    apply NNReal.eq
    change (-1 : ℝ) ^ 2 = 1
    norm_num
  have hm : (gaussianReal 0 v).map (fun x : ℝ => -1 * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, hs, one_mul]
  have hi : (∫ x, x ∂(gaussianReal 0 v).map (fun x : ℝ => -1 * x)) =
      ∫ x, -1 * x ∂gaussianReal 0 v :=
    integral_map (f := fun x : ℝ => x) (measurable_id'.const_mul (-1 : ℝ)).aemeasurable
      measurable_id'.aestronglyMeasurable
  rw [hm, integral_const_mul] at hi
  linarith only [hi]

#print axioms Project04.Formal.gaussianOverlap_zero

/-- Center the pushforward by a translation. In particular the Gaussian
log likelihood ratio under the origin has expectation minus half its variance. -/
theorem gaussianOverlap_mean [IsProbabilityMeasure μ]
    (hy : Measurable Y) (hz : μ.map Y = gaussianReal m v) :
    (∫ ω, Y ω ∂μ) = m := by
  have hm : μ.map (fun ω => Y ω + -m) = gaussianReal 0 v := by
    change μ.map ((fun x : ℝ => x + -m) ∘ Y) = _
    rw [← Measure.map_map (measurable_id'.add_const (-m)) hy, hz,
      gaussianReal_map_add_const, add_neg_cancel]
  have hi : (∫ x, x ∂μ.map (fun ω => Y ω + -m)) = ∫ ω, Y ω + -m ∂μ :=
    integral_map (f := fun x : ℝ => x) (hy.add_const (-m)).aemeasurable
      measurable_id'.aestronglyMeasurable
  rw [hm, gaussianOverlap_zero, integral_add (gaussianOverlap_integrable hz)
    (integrable_const (-m)), integral_const, measureReal_univ_eq_one, one_smul] at hi
  linarith only [hi]

#print axioms Project04.Formal.gaussianOverlap_mean

/-- At either sign, the equal-prior posterior is bounded by the square
root of the likelihood ratio. -/
theorem gaussianOverlap_point (x : ℝ) : postLogistic x ≤ Real.exp ((1 / 2) * x) := by
  rcases le_total x 0 with h | h
  · have he : postLogistic x ≤ Real.exp x :=
      div_le_self (Real.exp_pos x).le (le_add_of_nonneg_right (Real.exp_pos x).le)
    exact he.trans (Real.exp_le_exp.mpr (by linarith only [h]))
  · exact (postLogistic_bounds x).2.trans (Real.one_le_exp (by linarith only [h]))

#print axioms Project04.Formal.gaussianOverlap_point

theorem gaussianOverlap_affinity [IsProbabilityMeasure μ] (hy : Measurable Y)
    (hz : μ.map Y = gaussianReal (-(v : ℝ) / 2) v) :
    (∫ ω, postLogistic (Y ω) ∂μ) ≤ Real.exp (-((v : ℝ) / 8)) := by
  have hf : Continuous postLogistic := continuous_iff_continuousAt.mpr
    (fun x => (postLogistic_deriv x).continuousAt)
  have hi : Integrable (fun ω => postLogistic (Y ω)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (hf.measurable.comp hy).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (postLogistic_bounds _).1]
    exact (postLogistic_bounds _).2
  refine (integral_mono hi (gaussianOverlap_exp hz (1 / 2))
    (fun ω => gaussianOverlap_point (Y ω))).trans ?_
  change mgf Y μ (1 / 2) ≤ _
  rw [mgf_gaussianReal hz, Real.exp_le_exp]
  apply le_of_eq
  ring

#print axioms Project04.Formal.gaussianOverlap_affinity

/-- Raising the reciprocal affinity bound to power 80 controls the
larger of the two mgfs at arguments 4 and -4. -/
theorem gaussianOverlap_power [IsProbabilityMeasure μ] {B : ℝ} (hy : Measurable Y)
    (hz : μ.map Y = gaussianReal (-(v : ℝ) / 2) v) (hB : 1 ≤ B)
    (h : 1 / B ≤ ∫ ω, postLogistic (Y ω) ∂μ) :
    Real.exp (10 * (v : ℝ)) ≤ B ^ 80 := by
  have ht := h.trans (gaussianOverlap_affinity hy hz)
  rw [one_div, Real.exp_neg] at ht
  have he : Real.exp ((v : ℝ) / 8) ≤ B :=
    (inv_le_inv₀ (zero_lt_one.trans_le hB) (Real.exp_pos _)).mp ht
  have hp := pow_le_pow_left₀ (Real.exp_pos _).le he 80
  rw [← Real.exp_nat_mul, Nat.cast_ofNat,
    show (80 : ℝ) * ((v : ℝ) / 8) = 10 * (v : ℝ) by ring] at hp
  exact hp

#print axioms Project04.Formal.gaussianOverlap_power

theorem gaussianOverlap_abs (x : ℝ) :
    Real.exp (4 * |x|) ≤ Real.exp (4 * x) + Real.exp (-4 * x) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h, mul_neg, neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

#print axioms Project04.Formal.gaussianOverlap_abs

/-- A dimension-free fourth exponential moment for the log likelihood ratio.
The lower bound refers to the expectation under the origin. -/
theorem gaussianOverlap [IsProbabilityMeasure μ] {B : ℝ} (hy : Measurable Y)
    (hz : μ.map Y = gaussianReal (-(v : ℝ) / 2) v) (hB : 1 ≤ B)
    (h : 1 / B ≤ ∫ ω, postLogistic (Y ω) ∂μ) :
    Integrable (fun ω => Real.exp (4 * |Y ω|)) μ ∧
    (∫ ω, Real.exp (4 * |Y ω|) ∂μ) ≤ 2 * B ^ 80 := by
  have hb := gaussianOverlap_power hy hz hB h
  have hp := gaussianOverlap_exp hz 4
  have hn := gaussianOverlap_exp hz (-4)
  have ha : Measurable (fun ω => |Y ω|) := continuous_abs.measurable.comp hy
  have hi : Integrable (fun ω => Real.exp (4 * |Y ω|)) μ := by
    refine (hp.add'' hn).mono'
      (Real.continuous_exp.measurable.comp (ha.const_mul (4 : ℝ))).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact gaussianOverlap_abs (Y ω)
  refine ⟨hi, (integral_mono hi (hp.add'' hn) (fun ω => gaussianOverlap_abs (Y ω))).trans ?_⟩
  rw [integral_add hp hn]
  change mgf Y μ 4 + mgf Y μ (-4) ≤ _
  rw [mgf_gaussianReal hz 4, mgf_gaussianReal hz (-4), two_mul]
  apply add_le_add
  · apply le_trans _ hb
    rw [Real.exp_le_exp,
      show -(v : ℝ) / 2 * 4 + (v : ℝ) * 4 ^ 2 / 2 = 6 * (v : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) v.property
  · apply le_trans _ hb
    rw [Real.exp_le_exp]
    apply le_of_eq
    ring

#print axioms Project04.Formal.gaussianOverlap

end Project04.Formal

end GaussianOverlap

section WalshGaussian

/-! Transport a finite Gaussian log likelihood family to
a coupling, then center and rescale with the exact Walsh log slope. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Project04.Formal

/-- Finite Gaussian log ratios under the origin. Covariance may be singular.
The third condition is joint normality expressed through linear projections. -/
def JointGaussianLogs {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → I → ℝ) : Prop :=
  (∀ i, Measurable (fun ω => Y ω i)) ∧
  (∀ i, ∃ v : ℝ≥0, μ.map (fun ω => Y ω i) = gaussianReal (-(v : ℝ) / 2) v) ∧
  (∀ a : I → ℝ, ∃ v : ℝ≥0,
    μ.map (fun ω => ∑ i, a i * (Y ω i - ∫ w, Y w i ∂μ)) = gaussianReal 0 v)

#print axioms Project04.Formal.JointGaussianLogs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Pulling the entire vector back through one measure-preserving map
keeps both its marginal laws and the laws of its centered projections. -/
theorem jointGaussianLogs_map {I Λ : Type*} [Fintype I] [MeasurableSpace Λ]
    {Y : Ω → I → ℝ} {ρ : Measure Λ} {F : Λ → Ω}
    (hy : JointGaussianLogs μ Y) (h : Measurable F) (he : ρ.map F = μ) :
    JointGaussianLogs ρ (fun z => Y (F z)) := by
  obtain ⟨hY, hL, hJ⟩ := hy
  have hp (f : Ω → ℝ) (hf : Measurable f) :
      ρ.map (fun z => f (F z)) = μ.map f :=
    (Measure.map_map (μ := ρ) hf h).symm.trans (congrArg (Measure.map f) he)
  have hm (i : I) : (∫ z, Y (F z) i ∂ρ) = ∫ w, Y w i ∂μ := by
    have hi := integral_map (μ := ρ) (f := fun w => Y w i) h.aemeasurable
      (hY i).aestronglyMeasurable
    rw [he] at hi
    exact hi.symm
  refine ⟨fun i => (hY i).comp h, ?_, ?_⟩
  · intro i
    obtain ⟨v, hv⟩ := hL i
    exact ⟨v, (hp _ (hY i)).trans hv⟩
  · intro a
    obtain ⟨v, hv⟩ := hJ a
    have hs : Measurable (fun w => ∑ i, a i * (Y w i - ∫ x, Y x i ∂μ)) :=
      Finset.measurable_sum Finset.univ
        (f := fun i w => a i * (Y w i - ∫ x, Y x i ∂μ))
        (fun i _ => measurable_const.mul ((hY i).sub measurable_const))
    refine ⟨v, ?_⟩
    simp only [hm]
    exact (hp _ hs).trans hv

#print axioms Project04.Formal.jointGaussianLogs_map

/-- Produce precisely the inverse marginal, centering and affine hypotheses
of walshPosteriorGap. No covariance matching is imposed on the candidate. -/
theorem walshGaussian [IsProbabilityMeasure μ] {r : ℕ} {Y : Ω → Fin (2 ^ r) → ℝ}
    (hr : 2 ≤ (2 ^ r : ℕ)) (hy : JointGaussianLogs μ Y) :
    ∃ Z : Ω → Fin (2 ^ r) → ℝ,
      (∀ j, ∃ v : ℝ≥0, μ.map (fun ω => walshInverse (walshFamily r) (Z ω) j) =
        gaussianReal 0 v) ∧
      (∀ i, Integrable (fun ω => Z ω i) μ ∧ (∫ ω, Z ω i ∂μ) = 0) ∧
      (∀ i, ∃ c : ℝ, ∀ ω, Y ω i = c + walshLogSlope (2 ^ r) * Z ω i) := by
  let b := walshLogSlope (2 ^ r)
  have hn : 0 < (2 ^ r : ℕ) := lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hr
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) (walshLogRatio_slope hn)
  let m := fun i => ∫ w, Y w i ∂μ
  let Z := fun ω i => (Y ω i - m i) / b
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨v, hv⟩ := hy.2.2 (fun i => walshFamily r i j / b)
    have he : (fun ω => walshInverse (walshFamily r) (Z ω) j) =
        (fun ω => ∑ i, walshFamily r i j / b * (Y ω i - m i)) := by
      funext ω
      unfold walshInverse Z
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    refine ⟨v, ?_⟩
    rw [he]
    exact hv
  · intro i
    obtain ⟨v, hv⟩ := hy.2.1 i
    have hi := gaussianOverlap_integrable hv
    have hc : Integrable (fun _ : Ω => m i) μ := integrable_const _
    refine ⟨(hi.sub hc).div_const b, ?_⟩
    change (∫ ω, (Y ω i - m i) / b ∂μ) = 0
    rw [integral_div, integral_sub hi hc, integral_const, measureReal_univ_eq_one, one_smul]
    change (m i - m i) / b = 0
    rw [sub_self, zero_div]
  · intro i
    refine ⟨m i, fun ω => ?_⟩
    change Y ω i = m i + b * ((Y ω i - m i) / b)
    rw [mul_div_cancel₀ _ hb.ne']
    ring

#print axioms Project04.Formal.walshGaussian

end Project04.Formal

end WalshGaussian

section GaussianDensity

/-! Start from uncentered Gaussian log densities under the
reference state. Their means are forced by the probability laws. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Project04.Formal

/-- Joint Gaussianity of raw finite log ratios, allowing singular laws.
There is no relation between a projection's mean and variance in this definition. -/
def GaussianRatios {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → I → ℝ) : Prop :=
  (∀ i, Measurable (fun ω => Y ω i)) ∧
  ∀ a : I → ℝ, ∃ (m : ℝ) (v : ℝ≥0),
    μ.map (fun ω => ∑ i, a i * Y ω i) = gaussianReal m v

#print axioms Project04.Formal.GaussianRatios

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → I → ℝ}

/-- Select one raw log ratio by the corresponding unit vector. -/
theorem gaussianDensity_coordinate (hy : GaussianRatios μ Y) (i : I) :
    ∃ (m : ℝ) (v : ℝ≥0), μ.map (fun ω => Y ω i) = gaussianReal m v := by
  classical
  obtain ⟨m, v, hv⟩ := hy.2 (fun j => if j = i then 1 else 0)
  exact ⟨m, v, by simpa [ite_mul] using hv⟩

#print axioms Project04.Formal.gaussianDensity_coordinate

/-- A real Gaussian whose exponential has mean one has the prescribed drift.
The variance parameter can be zero. -/
theorem gaussianDensity_drift {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hx : μ.map X = gaussianReal m v) (hn : (∫ ω, Real.exp (X ω) ∂μ) = 1) :
    m = -(v : ℝ) / 2 := by
  have he : mgf X μ 1 = 1 := by
    simpa only [mgf, one_mul] using hn
  rw [mgf_gaussianReal hx 1, mul_one, one_pow, mul_one] at he
  have hl := congrArg Real.log he
  rw [Real.log_exp, Real.log_one] at hl
  linarith only [hl]

#print axioms Project04.Formal.gaussianDensity_drift

/-- Center a whole projection using the actual integrals of the coordinates. -/
theorem gaussianDensity_center [IsProbabilityMeasure μ] (hy : GaussianRatios μ Y)
    (a : I → ℝ) :
    ∃ v : ℝ≥0, μ.map (fun ω => ∑ i, a i * (Y ω i - ∫ w, Y w i ∂μ)) =
      gaussianReal 0 v := by
  let S := fun ω => ∑ i, a i * Y ω i
  obtain ⟨m, v, hv⟩ := hy.2 a
  change μ.map S = gaussianReal m v at hv
  have hs : Measurable S :=
    Finset.measurable_sum Finset.univ (f := fun i ω => a i * Y ω i)
      (fun i _ => measurable_const.mul (hy.1 i))
  have hi (i : I) : Integrable (fun ω => a i * Y ω i) μ := by
    obtain ⟨_, _, h⟩ := gaussianDensity_coordinate hy i
    exact (gaussianOverlap_integrable h).const_mul (a i)
  have hm : (∑ i, a i * (∫ w, Y w i ∂μ)) = m := by
    have h := gaussianOverlap_mean hs hv
    unfold S at h
    rw [integral_finset_sum Finset.univ (f := fun i ω => a i * Y ω i) (fun i _ => hi i)] at h
    simpa only [integral_const_mul] using h
  have he : (fun ω => ∑ i, a i * (Y ω i - ∫ w, Y w i ∂μ)) =
      (fun x : ℝ => x + -m) ∘ S := by
    funext ω
    simp only [Function.comp_apply, S, mul_sub, Finset.sum_sub_distrib, hm]
    rw [sub_eq_add_neg]
  refine ⟨v, ?_⟩
  rw [he, ← Measure.map_map (measurable_id'.add_const (-m)) hs, hv,
    gaussianReal_map_add_const, add_neg_cancel]

#print axioms Project04.Formal.gaussianDensity_center

/-- Probability normalization follows from the density identity on the whole space.
Neither the marginal drift nor the centered joint condition needs to be supplied. -/
theorem gaussianDensity {Q : I → Measure Ω} [∀ i, IsProbabilityMeasure (Q i)] (i0 : I)
    (hy : GaussianRatios (Q i0) Y)
    (hd : ∀ i s, MeasurableSet s → (Q i).real s = ∫ ω in s, Real.exp (Y ω i) ∂(Q i0)) :
    JointGaussianLogs (Q i0) Y := by
  refine ⟨hy.1, ?_, gaussianDensity_center hy⟩
  intro i
  obtain ⟨m, v, hv⟩ := gaussianDensity_coordinate hy i
  have hu := hd i Set.univ MeasurableSet.univ
  rw [measureReal_univ_eq_one, setIntegral_univ] at hu
  have hm := gaussianDensity_drift hv hu.symm
  exact ⟨v, hm ▸ hv⟩

#print axioms Project04.Formal.gaussianDensity

end Project04.Formal

end GaussianDensity

section WalshTolerance

/-! A single positive tolerance for the Walsh obstruction, and its
consequence for a comparison error indexed by all sample sizes. -/

open Filter ProbabilityTheory
open scoped Topology

namespace Project04.Formal

/-- Choose η once, independently of the number of labels or observations. -/
theorem walshTolerance {C : ℝ} (hc : 0 < C) :
    ∃ η : ℝ, 0 < η ∧
      10 * η + 2 * η ^ 2 ≤ (1 / (8 * (2 * Real.exp 516))) ^ 2 ∧
      64 * Real.sqrt (C * (10 * η + 2 * η ^ 2)) <
        min ((gaussianReal 0 1).real (Set.Iic (-4))) (1 / 24) := by
  let f : ℝ → ℝ := fun t => 10 * t + 2 * t ^ 2
  let g : ℝ → ℝ := fun t => 64 * Real.sqrt (C * f t)
  let a : ℝ := (1 / (8 * (2 * Real.exp 516))) ^ 2
  let b : ℝ := min ((gaussianReal 0 1).real (Set.Iic (-4))) (1 / 24)
  have ha : 0 < a := pow_pos (one_div_pos.mpr
    (mul_pos (by norm_num : (0 : ℝ) < 8) (mul_pos zero_lt_two (Real.exp_pos 516)))) 2
  have hf : Continuous f :=
    (continuous_const.mul continuous_id).add (continuous_const.mul (continuous_id.pow 2))
  have hg : Continuous g := continuous_const.mul (continuous_const.mul hf).sqrt
  have hf0 : f 0 = 0 := by simp [f]
  have hg0 : g 0 = 0 := by simp [g, hf0]
  obtain ⟨u, hu, hfu⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hf)
    (0 : ℝ) (show (0 : ℝ) ∈ f ⁻¹' Set.Iio a from hf0.trans_lt ha)
  obtain ⟨v, hv, hgv⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hg)
    (0 : ℝ) (show (0 : ℝ) ∈ g ⁻¹' Set.Iio b from hg0.trans_lt walshAnyScalar_pos)
  obtain ⟨η, hη, hsmall⟩ := exists_between (lt_min hc (lt_min hu hv))
  have hdist : dist η 0 < min u v := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη]
    exact hsmall.trans_le (min_le_right _ _)
  have h1 : f η < a := hfu (Metric.mem_ball.mpr (hdist.trans_le (min_le_left _ _)))
  have h2 : g η < b := hgv (Metric.mem_ball.mpr (hdist.trans_le (min_le_right _ _)))
  exact ⟨η, hη, h1.le, h2⟩

#print axioms Project04.Formal.walshTolerance

/-- A fixed positive floor along dyadic sample sizes excludes a zero limit. -/
theorem walshTolerance_limit {η : ℝ} (hη : 0 < η) {d : ℕ → ℝ}
    (hd : ∀ r : ℕ, 1 ≤ r → η ≤ d (2 ^ r)) : ¬ Tendsto d atTop (𝓝 0) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hη))
  have hle : N ≤ 2 ^ (N + 1) :=
    (Nat.le_succ N).trans Nat.lt_two_pow_self.le
  exact (not_lt_of_ge (hd (N + 1) (Nat.succ_pos N))) (hN _ hle)

#print axioms Project04.Formal.walshTolerance_limit

end Project04.Formal

end WalshTolerance

section WalshExclusion

/-! A simultaneous posterior coupling to Gaussian log
likelihoods forces a dimension-free error bound. No target variance bound
or exponential integrability assumption is needed. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Project04.Formal

/-- Source plus target bounds for the fourth exponential moment of absolute logs. -/
noncomputable def walshExclusionBound : ℝ :=
  2 * Real.exp 516 + 2 * (8 * (2 * Real.exp 516)) ^ 80

#print axioms Project04.Formal.walshExclusionBound

theorem walshExclusionBound_pos : 0 < walshExclusionBound := by
  have h : 0 < 2 * Real.exp 516 := mul_pos zero_lt_two (Real.exp_pos _)
  have k : 0 < 8 * (2 * Real.exp 516) := mul_pos (by positivity) h
  exact add_pos h (mul_pos zero_lt_two (pow_pos k 80))

#print axioms Project04.Formal.walshExclusionBound_pos

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Transfer the source overlap to one Gaussian coordinate, bounding its
exponential moment even when the variance is unknown or zero. -/
theorem walshExclusion_moment {x y : Ω → ℝ} {v : ℝ≥0}
    (hx : Measurable x) (hy : Measurable y)
    (hz : μ.map y = gaussianReal (-(v : ℝ) / 2) v)
    (hi : Integrable (fun ω => Real.exp (4 * |x ω|)) μ)
    (hc : (∫ ω, Real.exp (4 * |x ω|) ∂μ) ≤ 2 * Real.exp 516)
    (hd : (∫ ω, (postLogistic (x ω) - postLogistic (y ω)) ^ 2 ∂μ) ≤
      (1 / (8 * (2 * Real.exp 516))) ^ 2) :
    Integrable (fun ω => Real.exp (4 * |x ω|) + Real.exp (4 * |y ω|)) μ ∧
      (∫ ω, Real.exp (4 * |x ω|) + Real.exp (4 * |y ω|) ∂μ) ≤ walshExclusionBound := by
  have hs : 1 ≤ 2 * Real.exp 516 := by
    linarith only [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 516)]
  have hb : 1 ≤ 8 * (2 * Real.exp 516) := by linarith only [hs]
  have h := posteriorFloor hx hy hs hi hc hd
  obtain ⟨hj, hu⟩ := gaussianOverlap hy hz hb h
  refine ⟨hi.add'' hj, ?_⟩
  rw [integral_add hi hj]
  exact add_le_add hc hu

#print axioms Project04.Formal.walshExclusion_moment

variable {r : ℕ} {X : Ω → Fin (2 ^ r) → Fin (2 ^ r)} {Y : Ω → Fin (2 ^ r) → ℝ}

/-- Every sufficiently accurate joint posterior coupling satisfies this
lower obstruction, uniformly over the Walsh order and Gaussian target. -/
theorem walshExclusion (hX : Measurable X)
    (hl : ∀ x, μ.real {ω | X ω = x} =
      productContiguityPath (2 ^ r) (walshModelMass r (2 ^ r) (walshFamilyFirst r)) x)
    (hr : 2 ≤ (2 ^ r : ℕ)) (hy : JointGaussianLogs μ Y) {δ : ℝ}
    (hsmall : δ ≤ (1 / (8 * (2 * Real.exp 516))) ^ 2)
    (hd : ∀ i, (∫ ω, (postLogistic (walshPathLog r i (X ω)) -
      postLogistic (Y ω i)) ^ 2 ∂μ) ≤ δ) :
    min ((gaussianReal 0 1).real (Set.Iic (-4))) (1 / 24) ≤
      64 * Real.sqrt (walshExclusionBound * δ) := by
  have hm (i : Fin (2 ^ r)) :
      Integrable (fun ω => Real.exp (4 * |walshPathLog r i (X ω)|) +
        Real.exp (4 * |Y ω i|)) μ ∧
      (∫ ω, Real.exp (4 * |walshPathLog r i (X ω)|) +
        Real.exp (4 * |Y ω i|) ∂μ) ≤ walshExclusionBound := by
    have hx : Measurable (fun ω => walshPathLog r i (X ω)) :=
      (measurable_of_finite (walshPathLog r i)).comp hX
    obtain ⟨hi, hc⟩ := walshExp_integral hX hl i
    obtain ⟨v, hv⟩ := hy.2.1 i
    exact walshExclusion_moment hx (hy.1 i) hv hi hc ((hd i).trans hsmall)
  obtain ⟨Z, hZ, hmean, ha⟩ := walshGaussian hr hy
  exact walshPosteriorGap (Z := Z) (Y := Y) hX hl hr hZ hmean hy.1 ha
    walshExclusionBound_pos (fun i => (hm i).1) (fun i => (hm i).2) hd

#print axioms Project04.Formal.walshExclusion

end Project04.Formal

end WalshExclusion
