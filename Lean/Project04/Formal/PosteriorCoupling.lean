import Project04.A03.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite observation alphabets. The input to the comparison is
uniform simulation of tests in each direction. The correction kernel is
built from the two reference laws, before quantifying over alternatives. -/

namespace Project04.Formal

open Project04.A03

variable {X Y G : Type*}

/-- Equal-prior posterior of the second state, set to zero on common nulls. -/
noncomputable def binaryPost (p r : X → ℝ) (x : X) : ℝ := r x / (p x + r x)

#print axioms Project04.Formal.binaryPost

theorem binaryPost_balance {p r : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hr : ∀ x, 0 ≤ r x)
    (x : X) : (p x + r x) * binaryPost p r x = r x ∧
    (0 ≤ binaryPost p r x ∧ binaryPost p r x ≤ 1) := by
  unfold binaryPost
  rcases (add_nonneg (hp x) (hr x)).eq_or_lt with h | h
  · have hz : r x = 0 := by linarith only [h, hp x, hr x]
    simp [hz]
  · exact ⟨mul_div_cancel₀ _ h.ne', div_nonneg (hr x) h.le,
      (div_le_one h).mpr (le_add_of_nonneg_left (hp x))⟩

#print axioms Project04.Formal.binaryPost_balance

/-- Conversion to the likelihood-ratio notation on reference support. -/
theorem binaryPost_odds {p r : X → ℝ} {x : X} (hp : 0 < p x) :
    binaryPost p r x = (r x / p x) / (1 + r x / p x) := by
  rw [binaryPost, ← div_self hp.ne', ← add_div, div_div_div_cancel_right₀ hp.ne']

#print axioms Project04.Formal.binaryPost_odds

theorem post_square_test {a b : X → ℝ} (ha : IsTest a) (hb : IsTest b) :
    IsTest (fun x => (a x - b x) ^ 2) := by
  intro x
  have h : |a x - b x| ≤ 1 := abs_le.mpr
    ⟨by linarith only [(ha x).1, (hb x).2], by linarith only [(ha x).2, (hb x).1]⟩
  exact ⟨sq_nonneg _, by simpa only [one_pow] using (sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2)⟩

#print axioms Project04.Formal.post_square_test

variable [Fintype X] [Fintype Y]

/-- Twice the equal-prior risk for the two squared losses. -/
noncomputable def postLoss (p r a : X → ℝ) : ℝ :=
  risk p (fun x => (0 - a x) ^ 2) + risk r (fun x => (1 - a x) ^ 2)

#print axioms Project04.Formal.postLoss

noncomputable def postCost (K : X → Y → ℝ) (p a : X → ℝ) (b : Y → ℝ) : ℝ :=
  risk p (fun x => risk (K x) (fun y => (a x - b y) ^ 2))

#print axioms Project04.Formal.postCost

/-- Uniform, one-sided risk error for tests. Complementary tests give the other side. -/
def postSim (K : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) (η : ℝ) : Prop :=
  ∀ f, IsTest f → risk (push K p) f ≤ risk q f + η

#print axioms Project04.Formal.postSim

variable {p r : X → ℝ} {q s : Y → ℝ} {K : X → Y → ℝ} {R : Y → X → ℝ} {η : ℝ}

theorem postLoss_transfer (h₀ : postSim K p q η) (h₁ : postSim K r s η)
    {b : Y → ℝ} (hb : IsTest b) :
    postLoss (push K p) (push K r) b ≤ postLoss q s b + 2 * η := by
  have hz : IsTest (fun _ : Y => (0 : ℝ)) := fun _ => ⟨le_rfl, zero_le_one⟩
  have ho : IsTest (fun _ : Y => (1 : ℝ)) := fun _ => ⟨zero_le_one, le_rfl⟩
  unfold postLoss
  linarith only [h₀ _ (post_square_test hz hb), h₁ _ (post_square_test ho hb)]

#print axioms Project04.Formal.postLoss_transfer

/-- Exact projection identity. Cross terms vanish conditionally at each input x. -/
theorem postLoss_project (hp : IsLaw p) (hr : IsLaw r) (hK : IsKernel K) (b : Y → ℝ) :
    postLoss (push K p) (push K r) b =
      postLoss p r (binaryPost p r) +
        postCost K (fun x => p x + r x) (binaryPost p r) b := by
  unfold postLoss postCost
  rw [risk_push_eq_pull, risk_push_eq_pull]
  simp only [pull, risk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  let a := binaryPost p r x
  have ha : (p x + r x) * a = r x := (binaryPost_balance hp.1 hr.1 x).1
  have hconst :
      p x * (0 - a) ^ 2 + r x * (1 - a) ^ 2 =
        ∑ y, K x y * (p x * (0 - a) ^ 2 + r x * (1 - a) ^ 2) := by
    rw [← Finset.sum_mul, (hK x).2, one_mul]
  change p x * (∑ y, K x y * (0 - b y) ^ 2) + r x * (∑ y, K x y * (1 - b y) ^ 2) =
    (p x * (0 - a) ^ 2 + r x * (1 - a) ^ 2) + (p x + r x) * ∑ y, K x y * (a - b y) ^ 2
  rw [hconst, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro y _
  have hcell : p x * (0 - b y) ^ 2 + r x * (1 - b y) ^ 2 =
      p x * (0 - a) ^ 2 + r x * (1 - a) ^ 2 + (p x + r x) * (a - b y) ^ 2 := by
    linarith only [congrArg (fun z : ℝ => (a - b y) * z) ha]
  linarith only [congrArg (fun z : ℝ => K x y * z) hcell]

#print axioms Project04.Formal.postLoss_project

theorem postCost_nonneg (hK : IsKernel K) (hp : ∀ x, 0 ≤ p x) (a : X → ℝ) (b : Y → ℝ) :
    0 ≤ postCost K p a b :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hp x)
    (Finset.sum_nonneg fun y _ => mul_nonneg ((hK x).1 y) (sq_nonneg _))

#print axioms Project04.Formal.postCost_nonneg

/-- Both jumps in risk are paid under the equal mixture; deleting the
alternative part gives the reference-law estimate. -/
theorem postCost_bounds (hp : IsLaw p) (hr : IsLaw r) (hq : IsLaw q) (hs : IsLaw s)
    (hK : IsKernel K) (hR : IsKernel R)
    (hf₀ : postSim K p q η) (hf₁ : postSim K r s η)
    (hb₀ : postSim R q p η) (hb₁ : postSim R s r η) :
    postCost K (fun x => p x + r x) (binaryPost p r) (binaryPost q s) / 2 ≤ 2 * η ∧
    postCost K p (binaryPost p r) (binaryPost q s) ≤ 4 * η := by
  have hf := postLoss_transfer hf₀ hf₁
    (b := binaryPost q s) (fun y => (binaryPost_balance hq.1 hs.1 y).2)
  have hb := postLoss_transfer hb₀ hb₁
    (b := binaryPost p r) (fun x => (binaryPost_balance hp.1 hr.1 x).2)
  rw [postLoss_project hp hr hK] at hf
  rw [postLoss_project hq hs hR] at hb
  have hn := postCost_nonneg hR (p := fun y => q y + s y)
    (fun y => add_nonneg (hq.1 y) (hs.1 y)) (binaryPost q s) (binaryPost p r)
  have hm : postCost K (fun x => p x + r x) (binaryPost p r) (binaryPost q s) ≤ 4 * η :=
    by linarith only [hf, hb, hn]
  refine ⟨by linarith only [hm], ?_⟩
  have hsplit : postCost K (fun x => p x + r x) (binaryPost p r) (binaryPost q s) =
      postCost K p (binaryPost p r) (binaryPost q s) +
      postCost K r (binaryPost p r) (binaryPost q s) := by
    simp only [postCost, risk, add_mul, Finset.sum_add_distrib]
  linarith only [hm, hsplit, postCost_nonneg hK hr.1 (binaryPost p r) (binaryPost q s)]

#print axioms Project04.Formal.postCost_bounds

/-- Normalize a deficit vector. In the zero deficit case the fallback
law is immaterial, since no redraw will occur. -/
theorem post_normalize {v : Y → ℝ} (hq : IsLaw q) (hv : ∀ y, 0 ≤ v y) :
    ∃ u : Y → ℝ, IsLaw u ∧ ∀ y, (∑ z, v z) * u y = v y := by
  rcases (Finset.sum_nonneg (s := Finset.univ) (fun y _ => hv y)).eq_or_lt with hz | hp
  · refine ⟨q, hq, fun y => ?_⟩
    have hy := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hv z)).mp hz.symm y
      (Finset.mem_univ y)
    rw [← hz, zero_mul, hy]
  · refine ⟨fun y => v y / (∑ z, v z), ⟨fun y => div_nonneg (hv y) hp.le, ?_⟩,
      fun _ => mul_div_cancel₀ _ hp.ne'⟩
    simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hp.ne']

#print axioms Project04.Formal.post_normalize

/-- Finite reference coupling. Retain the common mass and redraw the
remaining mass according to the normalized deficit. The expected redraw
probability is bounded by the risk gap of a single test. -/
theorem post_redraw {m : Y → ℝ} (hm : IsLaw m) (hq : IsLaw q)
    (h : ∀ f, IsTest f → risk m f ≤ risk q f + η) :
    ∃ (B : Y → Y → ℝ) (d : Y → ℝ), IsKernel B ∧ push B m = q ∧
      risk m d ≤ η ∧ ∀ y f, IsTest f → risk (B y) f ≤ f y + d y := by
  classical
  let c := fun y => min (m y) (q y)
  let a := fun y => c y / m y
  let d := fun y => 1 - a y
  have hc (y) : 0 ≤ c y := le_min (hm.1 y) (hq.1 y)
  have ha (y) : m y * a y = c y ∧ 0 ≤ a y ∧ a y ≤ 1 := by
    unfold a
    rcases (hm.1 y).eq_or_lt with hz | hp
    · have hz' : c y = 0 := le_antisymm ((min_le_left _ _).trans hz.ge) (hc y)
      simp [hz']
    · exact ⟨mul_div_cancel₀ _ hp.ne', div_nonneg (hc y) hp.le,
        (div_le_one hp).mpr (min_le_left _ _)⟩
  have hd (y) : 0 ≤ d y := sub_nonneg.mpr (ha y).2.2
  have hmd (y) : m y * d y = m y - c y := by rw [show d y = 1 - a y from rfl,
    mul_sub, mul_one, (ha y).1]
  have hmass : risk m d = ∑ z, (q z - c z) := by
    simp only [risk, hmd, Finset.sum_sub_distrib, hm.2, hq.2]
  have hcost : risk m d ≤ η := by
    let f : Y → ℝ := fun y => if q y < m y then 1 else 0
    have hf : IsTest f := by
      intro y
      unfold f
      split <;> simp
    have he : risk m d = risk m f - risk q f := by
      unfold risk
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [hmd]
      by_cases hy : q y < m y
      · simp [c, f, hy, min_eq_right hy.le]
      · simp [c, f, hy, min_eq_left (le_of_not_gt hy)]
    linarith only [h f hf, he]
  obtain ⟨u, hu, hdef⟩ := post_normalize (v := fun z => q z - c z) hq
    (fun _ => sub_nonneg.mpr (min_le_right _ _))
  let B := fun y z => (if z = y then a y else 0) + d y * u z
  have hB : IsKernel B := by
    intro y
    constructor
    · intro z
      exact add_nonneg (by split <;> first | exact (ha y).2.1 | exact le_rfl)
        (mul_nonneg (hd y) (hu.1 z))
    · simp only [B, Finset.sum_add_distrib, ← Finset.mul_sum, hu.2, mul_one]
      simp [d]
  refine ⟨B, d, hB, ?_, hcost, ?_⟩
  · funext z
    calc
      push B m z = m z * a z + risk m d * u z := by
        simp only [push, B, mul_add, Finset.sum_add_distrib, risk, Finset.sum_mul, mul_assoc]
        simp [mul_ite]
      _ = q z := by rw [(ha z).1, hmass, hdef z]; ring
  · intro y f hf
    have he : risk (B y) f = a y * f y + d y * risk u f := by
      simp only [risk, B, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      simp [ite_mul]
    rw [he]
    exact add_le_add
      ((mul_le_mul_of_nonneg_right (ha y).2.2 (hf y).1).trans_eq (one_mul _))
      ((mul_le_mul_of_nonneg_left (risk_bounds hu hf).2 (hd y)).trans_eq (mul_one _))

#print axioms Project04.Formal.post_redraw

theorem post_risk_mono_add {f g d : X → ℝ} (hp : IsLaw p)
    (h : ∀ x, f x ≤ g x + d x) : risk p f ≤ risk p g + risk p d := by
  unfold risk
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro x _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h x) (hp.1 x)

#print axioms Project04.Formal.post_risk_mono_add

/-- Squared errors of [0,1]-valued predictions cost at most one on redraws. -/
theorem postCost_correct {B : Y → Y → ℝ} {d : Y → ℝ}
    (hp : IsLaw p) (hK : IsKernel K)
    (hB : ∀ y f, IsTest f → risk (B y) f ≤ f y + d y)
    {a : X → ℝ} {b : Y → ℝ} (ha : IsTest a) (hb : IsTest b) :
    postCost (compKernel K B) p a b ≤ postCost K p a b + risk (push K p) d := by
  rw [risk_push_eq_pull]
  apply post_risk_mono_add hp
  intro x
  change risk (push B (K x)) (fun y => (a x - b y) ^ 2) ≤
    risk (K x) (fun y => (a x - b y) ^ 2) + risk (K x) d
  rw [risk_push_eq_pull]
  exact post_risk_mono_add (hK x) fun y =>
    hB y _ (post_square_test (a := fun _ => a x) (fun _ => ha x) hb)

#print axioms Project04.Formal.postCost_correct

/-- One exact coupling of reference laws, with a bound for every parameter.
The construction does not choose a separate kernel for each binary problem. -/
theorem posterior_common_coupling {P : G → X → ℝ} {Q : G → Y → ℝ}
    (hp : IsLaw p) (hq : IsLaw q) (hP : ∀ g, IsLaw (P g)) (hQ : ∀ g, IsLaw (Q g))
    (hK : IsKernel K) (hR : IsKernel R)
    (hf₀ : postSim K p q η) (hf : ∀ g, postSim K (P g) (Q g) η)
    (hb₀ : postSim R q p η) (hb : ∀ g, postSim R (Q g) (P g) η) :
    ∃ U : X → Y → ℝ, IsKernel U ∧ push U p = q ∧
      ∀ g, postCost U p (binaryPost p (P g)) (binaryPost q (Q g)) ≤ 5 * η := by
  obtain ⟨B, d, hB, hpush, hd, hrow⟩ := post_redraw (isLaw_push hK hp) hq hf₀
  refine ⟨compKernel K B, isKernel_comp hK hB, (push_comp K B p).trans hpush, ?_⟩
  intro g
  have hc := postCost_correct hp hK hrow
    (a := binaryPost p (P g)) (b := binaryPost q (Q g))
    (fun x => (binaryPost_balance hp.1 (hP g).1 x).2)
    (fun y => (binaryPost_balance hq.1 (hQ g).1 y).2)
  have href := (postCost_bounds hp (hP g) hq (hQ g) hK hR hf₀ (hf g) hb₀ (hb g)).2
  linarith only [hc, href, hd]

#print axioms Project04.Formal.posterior_common_coupling

end Project04.Formal
