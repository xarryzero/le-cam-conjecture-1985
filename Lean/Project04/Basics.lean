import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- Finite experiments use row vectors. Unnormalised Poisson intensities
   may use the same linear operations, but need not satisfy IsLaw. -/
namespace Project04

def IsLaw {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def IsTest {ι : Type*} (φ : ι → ℝ) : Prop :=
  ∀ i, 0 ≤ φ i ∧ φ i ≤ 1

def IsKernel {ι κ : Type*} [Fintype κ] (K : ι → κ → ℝ) : Prop :=
  ∀ i, IsLaw (K i)

def risk {ι : Type*} [Fintype ι] (p φ : ι → ℝ) : ℝ :=
  ∑ i, p i * φ i

def push {ι κ : Type*} [Fintype ι] (K : ι → κ → ℝ) (p : ι → ℝ) : κ → ℝ :=
  fun j => ∑ i, p i * K i j

def pull {ι κ : Type*} [Fintype κ] (K : ι → κ → ℝ) (φ : κ → ℝ) : ι → ℝ :=
  fun i => risk (K i) φ

end Project04
