import Project04.Formal.PosteriorCoupling
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Project04.Formal.FiniteSeparator
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.Convex.Topology

section BayesComparison

/-! Finite decision problems in the comparison of statistical experiments.
Each loss row is in [0,1]. The weights can be unnormalised and the
finite list of states may have repetitions. -/

open MeasureTheory
open Project04.A03

namespace Project04.Formal

variable {I X Ω : Type} [Fintype X] [MeasurableSpace Ω]

/-- Two directions of comparison, expressed in terms of actual decision rules.
The error is charged once per unit weight. -/
def BayesComparison (P : I → X → ℝ) (Q : I → Measure Ω) (η : ℝ) : Prop :=
  ∀ (D A : Type) [Fintype D] [Fintype A] [Nonempty A]
    (θ : D → I) (w : D → ℝ) (f : D → A → ℝ),
    (∀ d, 0 ≤ w d) → (∀ d, IsTest (f d)) →
    (∀ g : Ω → A, (∀ a, MeasurableSet {ω | g ω = a}) →
      ∃ r : X → A, (∑ d, w d * risk (P (θ d)) (fun x => f d (r x))) ≤
        ∑ d, w d * ((∫ ω, f d (g ω) ∂(Q (θ d))) + η)) ∧
    (∀ r : X → A, ∃ g : Ω → A, (∀ a, MeasurableSet {ω | g ω = a}) ∧
      (∑ d, w d * (∫ ω, f d (g ω) ∂(Q (θ d)))) ≤
        ∑ d, w d * (risk (P (θ d)) (fun x => f d (r x)) + η))

#print axioms Project04.Formal.BayesComparison

variable {P : I → X → ℝ} {Q : I → Measure Ω} {η : ℝ}

/-- The two decisions have unit weights, so the unnormalised loss
increases by at most twice the comparison error. -/
theorem bayesComparison_reverse (h : BayesComparison P Q η)
    (hp : ∀ i, IsLaw (P i)) (i0 : I) :
    ∀ i, ∃ g : Ω → X, (∀ x, MeasurableSet {ω | g ω = x}) ∧
      (∫ ω, (binaryPost (P i0) (P i) (g ω)) ^ 2 ∂(Q i0)) +
      (∫ ω, (1 - binaryPost (P i0) (P i) (g ω)) ^ 2 ∂(Q i)) ≤
        postLoss (P i0) (P i) (binaryPost (P i0) (P i)) + 2 * η := by
  intro i
  letI : Nonempty X := by
    by_contra hx
    letI : IsEmpty X := ⟨fun x => hx ⟨x⟩⟩
    have hm := (hp i0).2
    simp at hm
  let u := binaryPost (P i0) (P i)
  let θ : Bool → I := fun | true => i0 | false => i
  let f : Bool → X → ℝ := fun
    | true => fun x => (u x) ^ 2
    | false => fun x => (1 - u x) ^ 2
  have hu : IsTest u := fun x => (binaryPost_balance (hp i0).1 (hp i).1 x).2
  have hf : ∀ d, IsTest (f d) := by
    intro d
    cases d
    · exact post_square_test (a := fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) hu
    · have hz : IsTest (fun _ : X => (0 : ℝ)) := fun _ => ⟨le_rfl, zero_le_one⟩
      change IsTest (fun x => (u x) ^ 2)
      simpa only [sub_zero] using post_square_test hu hz
  unfold BayesComparison at h
  obtain ⟨g, hg, he⟩ := (h Bool X θ (fun _ => 1) f (fun _ => zero_le_one) hf).2 id
  refine ⟨g, hg, ?_⟩
  simp only [Fintype.sum_bool, one_mul] at he
  rw [add_add_add_comm, ← two_mul] at he
  unfold postLoss
  simp only [zero_sub, neg_sq]
  exact he

#print axioms Project04.Formal.bayesComparison_reverse

/-- A deterministic finite decision rule is a stochastic matrix with the
same risks for every input row and every action loss. -/
theorem bayesComparison_kernel {J : Type} [Fintype J] (r : X → J) :
    ∃ K : X → J → ℝ, IsKernel K ∧
      ∀ (p : X → ℝ) (u : J → ℝ), risk (push K p) u = risk p (fun x => u (r x)) := by
  classical
  let K : X → J → ℝ := fun x j => if j = r x then 1 else 0
  have hK : IsKernel K := by
    intro x
    constructor
    · intro j
      by_cases hj : j = r x <;> simp [K, hj]
    · simp [K]
  refine ⟨K, hK, ?_⟩
  intro p u
  rw [risk_push_eq_pull]
  have he : pull K u = fun x => u (r x) := by
    funext x
    simp [pull, risk, K, ite_mul]
  rw [he]

#print axioms Project04.Formal.bayesComparison_kernel

/-- Fix the target bins and the entire finite loss problem before choosing K. -/
theorem bayesComparison_forward {D J : Type} [Fintype D] [Fintype J] [Nonempty J]
    (h : BayesComparison P Q η) (θ : D → I) (w : D → ℝ) (f : D → J → ℝ)
    (hw : ∀ d, 0 ≤ w d) (hf : ∀ d, IsTest (f d))
    (g : Ω → J) (hg : ∀ j, MeasurableSet {ω | g ω = j}) :
    ∃ K : X → J → ℝ, IsKernel K ∧
      (∑ d, w d * risk (push K (P (θ d))) (f d)) ≤
        ∑ d, w d * ((∫ ω, f d (g ω) ∂(Q (θ d))) + η) := by
  unfold BayesComparison at h
  obtain ⟨r, hr⟩ := (h D J θ w f hw hf).1 g hg
  obtain ⟨K, hK, he⟩ := bayesComparison_kernel r
  refine ⟨K, hK, ?_⟩
  simpa only [he] using hr

#print axioms Project04.Formal.bayesComparison_forward

end Project04.Formal

end BayesComparison

section BayesRisk

/-! Finite weighted decision problems. Strict slack between errors is used
only for positive total weight, so no attainment hypothesis is needed. -/

open MeasureTheory
open Project04.A03

namespace Project04.Formal

variable {I X Ω : Type} [Fintype X] [MeasurableSpace Ω]
variable {D A : Type} [Fintype D]

def bayesRiskSource (P : I → X → ℝ) (θ : D → I) (w : D → ℝ) (f : D → A → ℝ) : Set ℝ :=
  {s | ∃ r : X → A, (∑ d, w d * risk (P (θ d)) (fun x => f d (r x))) = s}

#print axioms Project04.Formal.bayesRiskSource

def bayesRiskTarget (Q : I → Measure Ω) (θ : D → I) (w : D → ℝ) (f : D → A → ℝ) : Set ℝ :=
  {s | ∃ g : Ω → A, (∀ a, MeasurableSet {ω | g ω = a}) ∧
    (∑ d, w d * (∫ ω, f d (g ω) ∂(Q (θ d)))) = s}

#print axioms Project04.Formal.bayesRiskTarget

def BayesRiskBound (P : I → X → ℝ) (Q : I → Measure Ω) (δ : ℝ) : Prop :=
  ∀ (D A : Type) [Fintype D] [Fintype A] [Nonempty A]
    (θ : D → I) (w : D → ℝ) (f : D → A → ℝ),
    (∀ d, 0 ≤ w d) → (∀ d, IsTest (f d)) →
      |sInf (bayesRiskSource P θ w f) - sInf (bayesRiskTarget Q θ w f)| ≤ δ * ∑ d, w d

#print axioms Project04.Formal.BayesRiskBound

theorem bayesRiskSource_nonempty [Nonempty A] (P : I → X → ℝ)
    (θ : D → I) (w : D → ℝ) (f : D → A → ℝ) :
    (bayesRiskSource P θ w f).Nonempty := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  exact ⟨_, fun _ => a, rfl⟩

#print axioms Project04.Formal.bayesRiskSource_nonempty

theorem bayesRiskTarget_nonempty [Nonempty A] (Q : I → Measure Ω)
    (θ : D → I) (w : D → ℝ) (f : D → A → ℝ) :
    (bayesRiskTarget Q θ w f).Nonempty := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  refine ⟨_, fun _ => a, ?_, rfl⟩
  intro b
  by_cases e : a = b <;> simp [e]

#print axioms Project04.Formal.bayesRiskTarget_nonempty

theorem bayesRiskSource_bounds {P : I → X → ℝ} (hp : ∀ i, IsLaw (P i))
    (θ : D → I) (w : D → ℝ) (f : D → A → ℝ)
    (hw : ∀ d, 0 ≤ w d) (hf : ∀ d, IsTest (f d)) :
    ∀ s ∈ bayesRiskSource P θ w f, 0 ≤ s ∧ s ≤ ∑ d, w d := by
  rintro _ ⟨r, rfl⟩
  have hr (d : D) : 0 ≤ risk (P (θ d)) (fun x => f d (r x)) ∧
      risk (P (θ d)) (fun x => f d (r x)) ≤ 1 :=
    risk_bounds (hp (θ d)) (fun x => hf d (r x))
  exact ⟨Finset.sum_nonneg (fun d _ => mul_nonneg (hw d) (hr d).1),
    Finset.sum_le_sum (fun d _ =>
      (mul_le_mul_of_nonneg_left (hr d).2 (hw d)).trans_eq (mul_one _))⟩

#print axioms Project04.Formal.bayesRiskSource_bounds

theorem bayesRiskTarget_bounds (Q : I → Measure Ω) [∀ i, IsProbabilityMeasure (Q i)]
    (θ : D → I) (w : D → ℝ) (f : D → A → ℝ)
    (hw : ∀ d, 0 ≤ w d) (hf : ∀ d, IsTest (f d)) :
    ∀ s ∈ bayesRiskTarget Q θ w f, 0 ≤ s ∧ s ≤ ∑ d, w d := by
  rintro _ ⟨g, _, rfl⟩
  have hr (d : D) : 0 ≤ (∫ ω, f d (g ω) ∂(Q (θ d))) ∧
      (∫ ω, f d (g ω) ∂(Q (θ d))) ≤ 1 := by
    refine ⟨integral_nonneg (fun ω => (hf d (g ω)).1), ?_⟩
    have he : ∀ᵐ ω ∂(Q (θ d)), ‖f d (g ω)‖ ≤ (1 : ℝ) := by
      refine ae_of_all _ fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hf d (g ω)).1]
      exact (hf d (g ω)).2
    have hi := norm_integral_le_of_norm_le_const he
    rw [Real.norm_eq_abs, measureReal_univ_eq_one, mul_one] at hi
    exact (le_abs_self _).trans hi
  exact ⟨Finset.sum_nonneg (fun d _ => mul_nonneg (hw d) (hr d).1),
    Finset.sum_le_sum (fun d _ =>
      (mul_le_mul_of_nonneg_left (hr d).2 (hw d)).trans_eq (mul_one _))⟩

#print axioms Project04.Formal.bayesRiskTarget_bounds

/-- Select a real decision cost just above the infimum of the other
experiment, allowing a strictly larger discrepancy per unit weight. -/
theorem bayesRisk_approx {S T : Set ℝ} {m δ η : ℝ} (hS : S.Nonempty)
    (hT : BddBelow T) (hm : 0 < m) (he : δ < η)
    (hd : sInf S - sInf T ≤ δ * m) {v : ℝ} (hv : v ∈ T) :
    ∃ u ∈ S, u ≤ v + m * η := by
  have hs : sInf S < v + m * η := by
    linarith only [hd, csInf_le hT hv, mul_lt_mul_of_pos_right he hm]
  obtain ⟨u, hu, hlt⟩ := exists_lt_of_csInf_lt hS hs
  exact ⟨u, hu, hlt.le⟩

#print axioms Project04.Formal.bayesRisk_approx

theorem bayesRisk_pay (w v : D → ℝ) (η : ℝ) :
    (∑ d, w d * (v d + η)) = (∑ d, w d * v d) + (∑ d, w d) * η := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]

#print axioms Project04.Formal.bayesRisk_pay

/-- Strict slack converts a bound on optimal values to a comparison
using actual decision rules, without assuming attainment. -/
theorem bayesRisk {P : I → X → ℝ} {Q : I → Measure Ω} [∀ i, IsProbabilityMeasure (Q i)]
    {δ η : ℝ} (h : BayesRiskBound P Q δ) (hp : ∀ i, IsLaw (P i)) (he : δ < η) :
    BayesComparison P Q η := by
  unfold BayesRiskBound at h
  unfold BayesComparison
  intro D A _ _ _ θ w f hw hf
  have hw0 : 0 ≤ ∑ d, w d := Finset.sum_nonneg fun d _ => hw d
  rcases hw0.eq_or_lt with hz | hm
  · have hwz : ∀ d, w d = 0 := fun d =>
      (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun j _ => hw j)).mp
        hz.symm d (Finset.mem_univ d)
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    constructor
    · intro g _
      refine ⟨fun _ => a, ?_⟩
      simp [hwz]
    · intro r
      refine ⟨fun _ => a, ?_, ?_⟩
      · intro b
        by_cases e : a = b <;> simp [e]
      · simp [hwz]
  · have hS := bayesRiskSource_nonempty P θ w f
    have hT := bayesRiskTarget_nonempty Q θ w f
    have hbS : BddBelow (bayesRiskSource P θ w f) :=
      ⟨0, fun s hs => (bayesRiskSource_bounds hp θ w f hw hf s hs).1⟩
    have hbT : BddBelow (bayesRiskTarget Q θ w f) :=
      ⟨0, fun s hs => (bayesRiskTarget_bounds Q θ w f hw hf s hs).1⟩
    have hb := abs_le.mp (h D A θ w f hw hf)
    constructor
    · intro g hg
      have hv : (∑ d, w d * (∫ ω, f d (g ω) ∂(Q (θ d)))) ∈ bayesRiskTarget Q θ w f :=
        ⟨g, hg, rfl⟩
      obtain ⟨_, ⟨r, rfl⟩, hr⟩ := bayesRisk_approx hS hbT hm he hb.2 hv
      refine ⟨r, ?_⟩
      rw [bayesRisk_pay w (fun d => ∫ ω, f d (g ω) ∂(Q (θ d))) η]
      exact hr
    · intro r
      have hv : (∑ d, w d * risk (P (θ d)) (fun x => f d (r x))) ∈
          bayesRiskSource P θ w f := ⟨r, rfl⟩
      have rev : sInf (bayesRiskTarget Q θ w f) - sInf (bayesRiskSource P θ w f) ≤
          δ * ∑ d, w d := by linarith only [hb.1]
      obtain ⟨_, ⟨g, hg, rfl⟩, hg'⟩ := bayesRisk_approx hT hbS hm he rev hv
      refine ⟨g, hg, ?_⟩
      rw [bayesRisk_pay w (fun d => risk (P (θ d)) (fun x => f d (r x))) η]
      exact hg'

#print axioms Project04.Formal.bayesRisk

end Project04.Formal

end BayesRisk

section BayesDistance

/-!
Strong comparison on finite state lists.
The same state may occur more than once.
The comparison works in both directions.
There is no common bound on the number of states or actions.
-/

open MeasureTheory

namespace Project04.Formal

variable {I X Ω : Type} [Fintype X] [MeasurableSpace Ω]

/-- Absolute optimal risk gaps at probability priors, with zero adjoined
to cover an empty parameter space. The list θ may repeat a state. -/
def bayesDistanceValues (P : I → X → ℝ) (Q : I → Measure Ω) : Set ℝ :=
  {r | r = 0 ∨ ∃ (D A : Type) (td : Fintype D) (_ : Fintype A) (_ : Nonempty A)
    (θ : D → I) (w : D → ℝ) (f : D → A → ℝ),
    letI : Fintype D := td
    IsLaw w ∧ (∀ d, IsTest (f d)) ∧
      r = |sInf (bayesRiskSource P θ w f) - sInf (bayesRiskTarget Q θ w f)|}

#print axioms Project04.Formal.bayesDistanceValues

noncomputable def bayesDistance (P : I → X → ℝ) (Q : I → Measure Ω) : ℝ :=
  sSup (bayesDistanceValues P Q)

#print axioms Project04.Formal.bayesDistance

theorem bayesDistance_nonneg (P : I → X → ℝ) (Q : I → Measure Ω) :
    0 ≤ bayesDistance P Q := by
  unfold bayesDistance
  exact Real.sSup_nonneg' ⟨0, Or.inl rfl, le_rfl⟩

#print axioms Project04.Formal.bayesDistance_nonneg

/-- Bounds on attainable risks pass to the infimum without attainment. -/
theorem bayesDistance_interval {S : Set ℝ} {m : ℝ} (hne : S.Nonempty)
    (hb : ∀ s ∈ S, 0 ≤ s ∧ s ≤ m) :
    0 ≤ sInf S ∧ sInf S ≤ m := by
  have hl : ∀ s ∈ S, 0 ≤ s := fun s hs => (hb s hs).1
  refine ⟨le_csInf hne hl, ?_⟩
  obtain ⟨s, hs⟩ := hne
  exact (csInf_le ⟨0, hl⟩ hs).trans (hb s hs).2

#print axioms Project04.Formal.bayesDistance_interval

theorem bayesDistance_values_le_one {P : I → X → ℝ} (hp : ∀ i, IsLaw (P i))
    (Q : I → Measure Ω) [∀ i, IsProbabilityMeasure (Q i)] :
    ∀ r ∈ bayesDistanceValues P Q, r ≤ 1 := by
  intro r hr
  rcases hr with rfl | ⟨D, A, td, _, na, θ, w, f, data⟩
  · exact zero_le_one
  · letI : Fintype D := td
    letI : Nonempty A := na
    rcases data with ⟨hw, hf, rfl⟩
    have hs := bayesDistance_interval (bayesRiskSource_nonempty P θ w f)
      (bayesRiskSource_bounds hp θ w f hw.1 hf)
    have ht := bayesDistance_interval (bayesRiskTarget_nonempty Q θ w f)
      (bayesRiskTarget_bounds Q θ w f hw.1 hf)
    exact abs_le.mpr ⟨by linarith only [hw.2, hs.1, ht.2], by linarith only [hw.2, hs.2, ht.1]⟩

#print axioms Project04.Formal.bayesDistance_values_le_one

theorem bayesDistance_le_one {P : I → X → ℝ} (hp : ∀ i, IsLaw (P i))
    (Q : I → Measure Ω) [∀ i, IsProbabilityMeasure (Q i)] :
    bayesDistance P Q ≤ 1 :=
  csSup_le (s := bayesDistanceValues P Q) ⟨0, Or.inl rfl⟩ (bayesDistance_values_le_one hp Q)

#print axioms Project04.Formal.bayesDistance_le_one

/-- Homogeneity at the level of risk sets. Every source value and every
normalized value can be matched using the same decision rule. -/
theorem bayesDistance_scale {S T : Set ℝ} {m : ℝ} (hm : 0 < m)
    (hs : S.Nonempty) (ht : T.Nonempty)
    (hs0 : ∀ s ∈ S, 0 ≤ s) (ht0 : ∀ t ∈ T, 0 ≤ t)
    (h₁ : ∀ s ∈ S, ∃ t ∈ T, s = t * m)
    (h₂ : ∀ t ∈ T, t * m ∈ S) :
    sInf S = sInf T * m := by
  apply le_antisymm
  · apply (div_le_iff₀ hm).mp
    refine le_csInf ht ?_
    intro t h
    exact (div_le_iff₀ hm).mpr (csInf_le ⟨0, hs0⟩ (h₂ t h))
  · refine le_csInf hs ?_
    intro s h
    obtain ⟨t, mem, rfl⟩ := h₁ s h
    exact mul_le_mul_of_nonneg_right (csInf_le ⟨0, ht0⟩ mem) hm.le

#print axioms Project04.Formal.bayesDistance_scale

/-- The normalized supremum controls every finite weighted decision problem,
including zero total weight. -/
theorem bayesDistance_bound {P : I → X → ℝ} (hp : ∀ i, IsLaw (P i))
    (Q : I → Measure Ω) [∀ i, IsProbabilityMeasure (Q i)] :
    BayesRiskBound P Q (bayesDistance P Q) := by
  unfold BayesRiskBound
  intro D A td ta na θ w f hw hf
  have hs := bayesRiskSource_bounds hp θ w f hw hf
  have ht := bayesRiskTarget_bounds Q θ w f hw hf
  have hsn := bayesRiskSource_nonempty P θ w f
  have htn := bayesRiskTarget_nonempty Q θ w f
  let m := ∑ d, w d
  have hm : 0 ≤ m := Finset.sum_nonneg fun d _ => hw d
  rcases hm.eq_or_lt with hz | hpos
  · have bs := bayesDistance_interval hsn hs
    have bt := bayesDistance_interval htn ht
    have es := le_antisymm (bs.2.trans hz.ge) bs.1
    have et := le_antisymm (bt.2.trans hz.ge) bt.1
    change |sInf (bayesRiskSource P θ w f) - sInf (bayesRiskTarget Q θ w f)| ≤
      bayesDistance P Q * m
    simp only [es, et, sub_self, abs_zero, ← hz, mul_zero, le_refl]
  let u := fun d => w d / m
  have hu : IsLaw u := by
    refine ⟨fun d => div_nonneg (hw d) hpos.le, ?_⟩
    simp only [u, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hpos.ne'
  have hsum (v : D → ℝ) : (∑ d, w d * v d) = (∑ d, u d * v d) * m := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro d _
    rw [mul_right_comm (u d) (v d) m, show u d * m = w d from div_mul_cancel₀ _ hpos.ne']
  have es : sInf (bayesRiskSource P θ w f) = sInf (bayesRiskSource P θ u f) * m := by
    refine bayesDistance_scale hpos hsn (bayesRiskSource_nonempty P θ u f)
      (fun s h => (hs s h).1)
      (fun s h => (bayesRiskSource_bounds hp θ u f hu.1 hf s h).1) ?_ ?_
    · rintro _ ⟨r, rfl⟩
      exact ⟨_, ⟨r, rfl⟩, hsum (fun d => risk (P (θ d)) (fun x => f d (r x)))⟩
    · rintro _ ⟨r, rfl⟩
      exact ⟨r, hsum (fun d => risk (P (θ d)) (fun x => f d (r x)))⟩
  have et : sInf (bayesRiskTarget Q θ w f) = sInf (bayesRiskTarget Q θ u f) * m := by
    refine bayesDistance_scale hpos htn (bayesRiskTarget_nonempty Q θ u f)
      (fun t h => (ht t h).1)
      (fun t h => (bayesRiskTarget_bounds Q θ u f hu.1 hf t h).1) ?_ ?_
    · rintro _ ⟨g, hg, rfl⟩
      exact ⟨_, ⟨g, hg, rfl⟩, hsum (fun d => ∫ ω, f d (g ω) ∂(Q (θ d)))⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact ⟨g, hg, hsum (fun d => ∫ ω, f d (g ω) ∂(Q (θ d)))⟩
  have mem : |sInf (bayesRiskSource P θ u f) - sInf (bayesRiskTarget Q θ u f)| ∈
      bayesDistanceValues P Q :=
    Or.inr ⟨D, A, td, ta, na, θ, u, f, hu, hf, rfl⟩
  have bd : BddAbove (bayesDistanceValues P Q) := ⟨1, bayesDistance_values_le_one hp Q⟩
  rw [es, et, ← sub_mul, abs_mul, abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_right (le_csSup bd mem) hpos.le

#print axioms Project04.Formal.bayesDistance_bound

/-- Conversely any nonnegative weighted-risk bound majorizes the
supremum, by restricting it to priors of unit mass. -/
theorem bayesDistance_minimal {P : I → X → ℝ} {Q : I → Measure Ω}
    {δ : ℝ} (hd : 0 ≤ δ) (h : BayesRiskBound P Q δ) : bayesDistance P Q ≤ δ := by
  unfold BayesRiskBound at h
  unfold bayesDistance
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  intro r hr
  rcases hr with rfl | ⟨D, A, td, ta, na, θ, w, f, data⟩
  · exact hd
  · letI : Fintype D := td
    letI : Fintype A := ta
    letI : Nonempty A := na
    rcases data with ⟨hw, hf, rfl⟩
    have bound := h D A θ w f hw.1 hf
    rwa [hw.2, mul_one] at bound

#print axioms Project04.Formal.bayesDistance_minimal

/-- Passing from infima to actual decisions uses strict slack only here. -/
theorem bayesDistance_comparison {P : I → X → ℝ} {Q : I → Measure Ω}
    [∀ i, IsProbabilityMeasure (Q i)] {η : ℝ}
    (hp : ∀ i, IsLaw (P i)) (he : bayesDistance P Q < η) :
    BayesComparison P Q η :=
  bayesRisk (bayesDistance_bound hp Q) hp he

#print axioms Project04.Formal.bayesDistance_comparison

end Project04.Formal

end BayesDistance

section BayesRandomize

/-!
Finite randomization for decision experiments.
The action set is finite.
A kernel chosen separately for every weighted loss gives a common kernel.
-/

namespace Project04.Formal

open Finset
open scoped Classical

variable {I X Y A : Type*}

/-- The kernel space is a product of ordinary probability simplexes. -/
theorem bayesKernelCompact [Fintype Y] :
    IsCompact {K : X → Y → ℝ | IsKernel K} :=
  isCompact_pi_infinite (X := fun _ : X => Y → ℝ) (s := fun _ => stdSimplex ℝ Y)
    (fun _ => isCompact_stdSimplex Y)

#print axioms Project04.Formal.bayesKernelCompact

theorem bayesKernelConvex [Fintype Y] :
    Convex ℝ {K : X → Y → ℝ | IsKernel K} := by
  intro K hK L hL a b ha hb hab x
  exact convex_stdSimplex ℝ Y (hK x) (hL x) ha hb hab

#print axioms Project04.Formal.bayesKernelConvex

/-- A finite family of continuous affine kernel errors can be bounded
simultaneously if each nonnegative linear combination admits a witness. -/
theorem bayesFiniteSelect [Fintype Y] [Nonempty Y] [Fintype A] (R : (X → Y → ℝ) → A → ℝ)
    {η : ℝ} (hc : Continuous R)
    (hb : ∀ (K L : X → Y → ℝ) (a b : ℝ), a + b = 1 →
      R (a • K + b • L) = a • R K + b • R L)
    (h : ∀ w : A → ℝ, (∀ t, 0 ≤ w t) →
      ∃ K, IsKernel K ∧ (∑ t, w t * R K t) ≤ η * (∑ t, w t)) :
    ∃ K, IsKernel K ∧ ∀ t, R K t ≤ η := by
  let G : (X → Y → ℝ) → (A → ℝ) × (Empty → ℝ) := fun K => (R K, 0)
  let S := G '' {K | IsKernel K}
  let y := Classical.choice (inferInstance : Nonempty Y)
  let K₀ : X → Y → ℝ := fun _ => Pi.single y 1
  have hK₀ : IsKernel K₀ := fun _ => single_mem_stdSimplex ℝ y
  have hne : S.Nonempty := ⟨_, K₀, hK₀, rfl⟩
  have hgc : Continuous G := hc.prodMk continuous_const
  have hsc : IsCompact S := bayesKernelCompact.image hgc
  have hsv : Convex ℝ S := by
    rintro _ ⟨K, hK, rfl⟩ _ ⟨L, hL, rfl⟩ a b ha hb' hab
    refine ⟨a • K + b • L, bayesKernelConvex hK hL ha hb' hab, ?_⟩
    apply Prod.ext
    · exact hb K L a b hab
    · funext e
      exact Empty.elim e
  by_contra hfail
  have hdis : Disjoint S {z | (∀ t, z.1 t ≤ η) ∧ (∀ e, (0 : ℝ) ≤ z.2 e)} := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨K, hK, rfl⟩ hz
    exact hfail ⟨K, hK, hz.1⟩
  obtain ⟨w, d, hw, _, hcut⟩ := finiteSeparator hne hsc hsv hdis
  obtain ⟨K, hK, hbound⟩ := h w hw
  have hlt := hcut (G K) ⟨K, hK, rfl⟩
  change (∑ e, d e * 0) - (∑ t, w t * R K t) < 0 * (∑ e, d e) - η * (∑ t, w t) at hlt
  simp only [mul_zero, sum_const_zero, zero_mul, zero_sub, neg_lt_neg_iff] at hlt
  exact (not_le_of_gt hlt) hbound

#print axioms Project04.Formal.bayesFiniteSelect

/-- A nonnegative combination of tests is a single test times the total
weight. A zero row of weights produces the zero test. -/
theorem bayesAverage [Fintype A] [Fintype Y] (a : A → ℝ) (F : A → Y → ℝ)
    (ha : ∀ t, 0 ≤ a t) (hF : ∀ t, IsTest (F t)) :
    ∃ f : Y → ℝ, IsTest f ∧ ∀ p : Y → ℝ,
      (∑ t, a t) * risk p f = ∑ t, a t * risk p (F t) := by
  let w := ∑ t, a t
  let g := fun y => ∑ t, a t * F t y
  have hg (y) : 0 ≤ g y ∧ g y ≤ w := by
    refine ⟨sum_nonneg (fun t _ => mul_nonneg (ha t) (hF t y).1), ?_⟩
    exact sum_le_sum fun t _ =>
      (mul_le_mul_of_nonneg_left (hF t y).2 (ha t)).trans_eq (mul_one _)
  have hw : 0 ≤ w := sum_nonneg (fun t _ => ha t)
  let f := fun y => g y / w
  have hf : IsTest f := by
    intro y
    refine ⟨div_nonneg (hg y).1 hw, ?_⟩
    rcases hw.eq_or_lt with hz | hp
    · simp [f, ← hz]
    · exact (div_le_one hp).mpr (hg y).2
  have hfg (y) : w * f y = g y := by
    rcases hw.eq_or_lt with hz | hp
    · have hzero := le_antisymm ((hg y).2.trans hz.ge) (hg y).1
      rw [← hz, zero_mul, hzero]
    · exact mul_div_cancel₀ _ hp.ne'
  refine ⟨f, hf, fun p => ?_⟩
  calc
    _ = ∑ y, p y * g y := by
      change w * (∑ y, p y * f y) = _
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by rw [mul_left_comm, hfg]
    _ = ∑ y, ∑ t, p y * (a t * F t y) := by simp only [g, mul_sum]
    _ = ∑ t, ∑ y, p y * (a t * F t y) := sum_comm
    _ = _ := by
      refine sum_congr rfl ?_
      intro t _
      rw [risk, mul_sum]
      exact sum_congr rfl fun y _ => mul_left_comm _ _ _

#print axioms Project04.Formal.bayesAverage

/-- All event indicators, with no randomization. -/
noncomputable def bayesEvent (S : Finset Y) (y : Y) : ℝ :=
  if y ∈ S then 1 else 0

#print axioms Project04.Formal.bayesEvent

theorem bayesEventTest (S : Finset Y) : IsTest (bayesEvent S) := by
  intro y
  unfold bayesEvent
  split <;> simp

#print axioms Project04.Formal.bayesEventTest

/-- The positive set of the signed difference dominates every randomized test. -/
theorem bayesEventBound [Fintype Y] (p q : Y → ℝ) {η : ℝ}
    (h : ∀ S, risk p (bayesEvent S) - risk q (bayesEvent S) ≤ η)
    (f : Y → ℝ) (hf : IsTest f) : risk p f ≤ risk q f + η := by
  let S := univ.filter (fun y => q y < p y)
  have hdiff : risk p f - risk q f ≤ risk p (bayesEvent S) - risk q (bayesEvent S) := by
    unfold risk
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_le_sum ?_
    intro y _
    rw [← sub_mul, ← sub_mul]
    by_cases hy : q y < p y
    · have he : bayesEvent S y = 1 := by simp [bayesEvent, S, hy]
      rw [he]
      exact mul_le_mul_of_nonneg_left (hf y).2 (sub_nonneg.mpr hy.le)
    · have he : bayesEvent S y = 0 := by simp [bayesEvent, S, hy]
      rw [he, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hy)) (hf y).1
  linarith only [hdiff, h S]

#print axioms Project04.Formal.bayesEventBound

variable [Fintype X] [Fintype Y]

/-- Affinity in the kernel includes the fixed target offset. -/
theorem bayesGapBlend (p : X → ℝ) (q f : Y → ℝ) (K L : X → Y → ℝ)
    (a b : ℝ) (hab : a + b = 1) :
    risk (push (a • K + b • L) p) f - risk q f =
      a * (risk (push K p) f - risk q f) + b * (risk (push L p) f - risk q f) := by
  have hpush (y : Y) : push (a • K + b • L) p y =
      a * push K p y + b * push L p y := by
    unfold push
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro x _
    change p x * (a * K x y + b * L x y) = _
    ring
  have he : risk (push (a • K + b • L) p) f =
      a * risk (push K p) f + b * risk (push L p) f := by
    simp only [risk, hpush, add_mul, sum_add_distrib, mul_assoc, mul_sum]
  linarith only [he, congrArg (fun r => r * risk q f) hab]

#print axioms Project04.Formal.bayesGapBlend

theorem bayesGapContinuous (p : X → ℝ) (q f : Y → ℝ) :
    Continuous (fun K : X → Y → ℝ => risk (push K p) f - risk q f) := by
  apply Continuous.sub _ continuous_const
  unfold risk
  apply continuous_finset_sum
  intro y _
  apply Continuous.mul _ continuous_const
  unfold push
  apply continuous_finset_sum
  intro x _
  exact continuous_const.mul ((continuous_apply y).comp (continuous_apply x))

#print axioms Project04.Formal.bayesGapContinuous

/-- Collapse the event prices for each state into one weight and one test.
Both experiments use the very same statewise tests. -/
theorem bayesWeighted [Fintype I] (P : I → X → ℝ) (Q : I → Y → ℝ) {η : ℝ}
    (h : ∀ (w : I → ℝ) (f : I → Y → ℝ), (∀ i, 0 ≤ w i) → (∀ i, IsTest (f i)) →
      ∃ K : X → Y → ℝ, IsKernel K ∧
        (∑ i, w i * risk (push K (P i)) (f i)) ≤ (∑ i, w i * (risk (Q i) (f i) + η)))
    (a : I × Finset Y → ℝ) (ha : ∀ t, 0 ≤ a t) :
    ∃ K : X → Y → ℝ, IsKernel K ∧
      (∑ t, a t * (risk (push K (P t.1)) (bayesEvent t.2) -
        risk (Q t.1) (bayesEvent t.2))) ≤ η * (∑ t, a t) := by
  let w := fun i => ∑ S, a (i, S)
  have hw (i) : 0 ≤ w i := sum_nonneg fun S _ => ha (i, S)
  have hav (i : I) := bayesAverage (fun S => a (i, S)) bayesEvent
    (fun S => ha (i, S)) bayesEventTest
  choose f hf he using hav
  obtain ⟨K, hK, hbound⟩ := h w f hw hf
  have hcollapse (p : I → Y → ℝ) :
      (∑ t, a t * risk (p t.1) (bayesEvent t.2)) = ∑ i, w i * risk (p i) (f i) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => (he i (p i)).symm
  refine ⟨K, hK, ?_⟩
  simp only [mul_sub, sum_sub_distrib]
  rw [hcollapse (fun i => push K (P i)), hcollapse Q, Fintype.sum_prod_type]
  simp only [mul_add, sum_add_distrib, ← sum_mul] at hbound
  change (∑ i, w i * risk (push K (P i)) (f i)) -
    (∑ i, w i * risk (Q i) (f i)) ≤ η * (∑ i, w i)
  linarith only [hbound]

#print axioms Project04.Formal.bayesWeighted

/-- From weighted loss comparisons to a single simultaneous simulator.
No probability or support hypotheses on the displayed rows are needed. -/
theorem bayesRandomize {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y] [Nonempty Y]
    (P : I → X → ℝ) (Q : I → Y → ℝ) {η : ℝ}
    (h : ∀ (w : I → ℝ) (f : I → Y → ℝ), (∀ i, 0 ≤ w i) → (∀ i, IsTest (f i)) →
      ∃ K : X → Y → ℝ, IsKernel K ∧
        (∑ i, w i * risk (push K (P i)) (f i)) ≤ (∑ i, w i * (risk (Q i) (f i) + η))) :
    ∃ K : X → Y → ℝ, IsKernel K ∧ ∀ i, postSim K (P i) (Q i) η := by
  let R := fun (K : X → Y → ℝ) (t : I × Finset Y) =>
    risk (push K (P t.1)) (bayesEvent t.2) - risk (Q t.1) (bayesEvent t.2)
  have hc : Continuous R := continuous_pi fun t =>
    bayesGapContinuous (P t.1) (Q t.1) (bayesEvent t.2)
  have hb : ∀ (K L : X → Y → ℝ) (a b : ℝ), a + b = 1 →
      R (a • K + b • L) = a • R K + b • R L := by
    intro K L a b hab
    funext t
    exact bayesGapBlend (P t.1) (Q t.1) (bayesEvent t.2) K L a b hab
  obtain ⟨K, hK, hall⟩ := bayesFiniteSelect R (η := η) hc hb (bayesWeighted P Q h)
  exact ⟨K, hK, fun i => bayesEventBound (push K (P i)) (Q i) (fun S => hall (i, S))⟩

#print axioms Project04.Formal.bayesRandomize

end Project04.Formal

end BayesRandomize

section PosteriorFinite

/-! One shared forward simulation and a separate upper
bound on the binary prediction risk for each alternative. -/

namespace Project04.Formal

open Project04.A03

/-- The identity channel specializes the projection formula to ordinary
Bayes optimality. The competitor can even take arbitrary real values. -/
theorem posteriorFinite_min {J : Type} [Fintype J] {q s : J → ℝ}
    (hq : IsLaw q) (hs : IsLaw s) (b : J → ℝ) :
    postLoss q s (binaryPost q s) ≤ postLoss q s b := by
  classical
  let D : J → J → ℝ := fun j k => if j = k then 1 else 0
  have hD : IsKernel D := by
    intro j
    constructor
    · intro k
      unfold D
      split <;> simp
    · simp [D]
  have hid (u : J → ℝ) : push D u = u := by
    funext k
    simp [push, D, mul_ite]
  have he := postLoss_project hq hs hD b
  rw [hid q, hid s] at he
  have hn := postCost_nonneg hD (p := fun j => q j + s j)
    (fun j => add_nonneg (hq.1 j) (hs.1 j)) (binaryPost q s) b
  rw [he]
  exact le_add_of_nonneg_right hn

#print axioms Project04.Formal.posteriorFinite_min

/-- The reverse comparison concerns only a single binary squared loss.
The witness need not arise from any reverse simulation channel. -/
theorem posteriorFinite_reference {X J : Type} [Fintype X] [Fintype J]
    {p r : X → ℝ} {q s : J → ℝ} {K : X → J → ℝ} {η : ℝ}
    (hp : IsLaw p) (hr : IsLaw r) (hq : IsLaw q) (hs : IsLaw s)
    (hk : IsKernel K) (hf₀ : postSim K p q η) (hf₁ : postSim K r s η)
    (hrev : ∃ b : J → ℝ, IsTest b ∧
      postLoss q s b ≤ postLoss p r (binaryPost p r) + 2 * η) :
    postCost K p (binaryPost p r) (binaryPost q s) ≤ 4 * η := by
  obtain ⟨b, _, hb⟩ := hrev
  have he := (posteriorFinite_min hq hs b).trans hb
  have hf := postLoss_transfer hf₀ hf₁
    (b := binaryPost q s) (fun j => (binaryPost_balance hq.1 hs.1 j).2)
  rw [postLoss_project hp hr hk] at hf
  have hsplit : postCost K (fun x => p x + r x) (binaryPost p r) (binaryPost q s) =
      postCost K p (binaryPost p r) (binaryPost q s) +
      postCost K r (binaryPost p r) (binaryPost q s) := by
    simp only [postCost, risk, add_mul, Finset.sum_add_distrib]
  linarith only [he, hf, hsplit, postCost_nonneg hk hr.1 (binaryPost p r) (binaryPost q s)]

#print axioms Project04.Formal.posteriorFinite_reference

/-- Correct the baseline marginal once. All alternatives then share the
same coupling, even though their reverse risk witnesses may differ. -/
theorem posteriorFinite {I X J : Type} [Fintype I] [Fintype X] [Fintype J]
    (P : I → X → ℝ) (Q : I → J → ℝ) (i0 : I) {η : ℝ}
    (hp : ∀ i, IsLaw (P i)) (hq : ∀ i, IsLaw (Q i))
    (K : X → J → ℝ) (hk : IsKernel K)
    (hs : ∀ i, postSim K (P i) (Q i) η)
    (hrev : ∀ i, ∃ b : J → ℝ, IsTest b ∧
      postLoss (Q i0) (Q i) b ≤ postLoss (P i0) (P i) (binaryPost (P i0) (P i)) + 2 * η) :
    ∃ U : X → J → ℝ, IsKernel U ∧ push U (P i0) = Q i0 ∧
      ∀ i, postCost U (P i0) (binaryPost (P i0) (P i)) (binaryPost (Q i0) (Q i)) ≤
        5 * η := by
  obtain ⟨B, d, hB, hpush, hd, hrow⟩ :=
    post_redraw (isLaw_push hk (hp i0)) (hq i0) (hs i0)
  refine ⟨compKernel K B, isKernel_comp hk hB, (push_comp K B (P i0)).trans hpush, ?_⟩
  intro i
  have hc := postCost_correct (hp i0) hk hrow
    (a := binaryPost (P i0) (P i)) (b := binaryPost (Q i0) (Q i))
    (fun x => (binaryPost_balance (hp i0).1 (hp i).1 x).2)
    (fun j => (binaryPost_balance (hq i0).1 (hq i).1 j).2)
  have href := posteriorFinite_reference (hp i0) (hp i) (hq i0) (hq i)
    hk (hs i0) (hs i) (hrev i)
  linarith only [hc, href, hd]

#print axioms Project04.Formal.posteriorFinite

end Project04.Formal

end PosteriorFinite
