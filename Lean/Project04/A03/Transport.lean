import Project04.Basics
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite transport of tests

A row is an input law, and a kernel acts from left to right.
The transfer identities are algebraic. Normalization and positivity are
only needed to interpret the transformed rows and tests as probabilities.
-/

namespace Project04.A03

variable {ι κ ν ξ Θ : Type*}

/-- Finite adjoint identity, valid even for signed arrays. -/
theorem risk_push_eq_pull [Fintype ι] [Fintype κ]
    (K : ι → κ → ℝ) (p : ι → ℝ) (φ : κ → ℝ) :
    risk (push K p) φ = risk p (pull K φ) := by
  simp only [pull, risk, push, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- A stochastic kernel preserves total mass without a normalization
assumption on the input. -/
theorem sum_push [Fintype ι] [Fintype κ]
    {K : ι → κ → ℝ} (hK : IsKernel K) (p : ι → ℝ) :
    ∑ j, push K p j = ∑ i, p i := by
  unfold push
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Finset.mul_sum, (hK i).2, mul_one]

theorem isLaw_push [Fintype ι] [Fintype κ]
    {K : ι → κ → ℝ} {p : ι → ℝ} (hK : IsKernel K) (hp : IsLaw p) :
    IsLaw (push K p) := by
  refine ⟨?_, (sum_push hK p).trans hp.2⟩
  intro j
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) ((hK i).1 j)

theorem risk_bounds [Fintype ι]
    {p φ : ι → ℝ} (hp : IsLaw p) (hφ : IsTest φ) :
    0 ≤ risk p φ ∧ risk p φ ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) (hφ i).1
  · calc
      risk p φ ≤ ∑ i, p i := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact (mul_le_mul_of_nonneg_left (hφ i).2 (hp.1 i)).trans_eq (mul_one _)
      _ = 1 := hp.2

theorem isTest_pull [Fintype κ]
    {K : ι → κ → ℝ} {φ : κ → ℝ} (hK : IsKernel K) (hφ : IsTest φ) :
    IsTest (pull K φ) :=
  fun i => risk_bounds (hK i) hφ

/-- First use K, then L. Only the intermediate space is summed over. -/
def compKernel [Fintype κ] (K : ι → κ → ℝ) (L : κ → ν → ℝ) : ι → ν → ℝ :=
  fun i => push L (K i)

theorem isKernel_comp [Fintype κ] [Fintype ν]
    {K : ι → κ → ℝ} {L : κ → ν → ℝ}
    (hK : IsKernel K) (hL : IsKernel L) :
    IsKernel (compKernel K L) :=
  fun i => isLaw_push hL (hK i)

theorem push_comp [Fintype ι] [Fintype κ]
    (K : ι → κ → ℝ) (L : κ → ν → ℝ) (p : ι → ℝ) :
    push (compKernel K L) p = push L (push K p) := by
  funext z
  exact (risk_push_eq_pull K p (fun j => L j z)).symm

theorem pull_comp [Fintype κ] [Fintype ν]
    (K : ι → κ → ℝ) (L : κ → ν → ℝ) (φ : ν → ℝ) :
    pull (compKernel K L) φ = pull K (pull L φ) := by
  funext i
  exact risk_push_eq_pull L (K i) φ

theorem compKernel_assoc [Fintype κ] [Fintype ν]
    (K : ι → κ → ℝ) (L : κ → ν → ℝ) (M : ν → ξ → ℝ) :
    compKernel (compKernel K L) M = compKernel K (compKernel L M) := by
  funext i
  exact (push_comp L M (K i)).symm

/-- A single input test realizes the entire risk function of an output test.
The parameter type need not be finite. -/
theorem transfer_test [Fintype ι] [Fintype κ]
    {K : ι → κ → ℝ} {p : Θ → ι → ℝ} {q : Θ → κ → ℝ} {φ : κ → ℝ}
    (hK : IsKernel K) (hq : ∀ θ, q θ = push K (p θ)) (hφ : IsTest φ) :
    ∃ ψ : ι → ℝ, IsTest ψ ∧ ∀ θ, risk (p θ) ψ = risk (q θ) φ := by
  refine ⟨pull K φ, isTest_pull hK hφ, ?_⟩
  intro θ
  rw [hq θ, risk_push_eq_pull]

end Project04.A03

#print axioms Project04.A03.risk_push_eq_pull
#print axioms Project04.A03.sum_push
#print axioms Project04.A03.isLaw_push
#print axioms Project04.A03.risk_bounds
#print axioms Project04.A03.isTest_pull
#print axioms Project04.A03.compKernel
#print axioms Project04.A03.isKernel_comp
#print axioms Project04.A03.push_comp
#print axioms Project04.A03.pull_comp
#print axioms Project04.A03.compKernel_assoc
#print axioms Project04.A03.transfer_test
