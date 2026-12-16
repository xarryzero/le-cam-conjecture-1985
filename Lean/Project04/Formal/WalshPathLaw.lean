import Project04.Basics
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A finite path can be observed on an arbitrary coupling space.
Its atom probabilities determine the expectation of every real path function. -/

namespace Project04.Formal

open MeasureTheory

theorem walshPathLaw {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ι} {p : ι → ℝ} (hm : Measurable X)
    (hl : ∀ x, μ.real {ω | X ω = x} = p x) (f : ι → ℝ) :
    Integrable (fun ω => f (X ω)) μ ∧ (∫ ω, f (X ω) ∂μ) = risk p f := by
  classical
  let s : ι → Set Ω := fun x => {ω | X ω = x}
  have hs : ∀ x, MeasurableSet (s x) := fun x => hm (measurableSet_singleton x)
  let g : ι → Ω → ℝ := fun x => (s x).indicator (fun _ => f x)
  have hi : ∀ x, Integrable (g x) μ :=
    fun x => (integrable_const (μ := μ) (f x)).indicator (hs x)
  have he : (fun ω => f (X ω)) = (fun ω => ∑ x, g x ω) := by
    funext ω
    rw [Finset.sum_eq_single (X ω)]
    · simp [g, s, Set.indicator]
    · intro x _ h
      simp [g, s, Set.indicator, Ne.symm h]
    · simp
  rw [he]
  refine ⟨integrable_finset_sum Finset.univ (f := g) (fun x _ => hi x), ?_⟩
  rw [integral_finset_sum Finset.univ (f := g) (fun x _ => hi x)]
  unfold risk
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∫ ω, (s x).indicator (fun _ => f x) ω ∂μ) = p x * f x
  rw [integral_indicator (hs x), setIntegral_const, smul_eq_mul,
    show μ.real (s x) = p x from hl x]

end Project04.Formal

#print axioms Project04.Formal.walshPathLaw
