import Project04.Basics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The floor obstruction to a common mean-square coupling.
All coordinates may be dependent. The law on the real line can be arbitrary. -/

namespace Project04.Formal

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ}
  {a σ A : ℝ}

/-- Distance from a proposed coupled value to the half-line of possible counts. -/
theorem walshBarrier_point {x z : ℝ} (hx : -a ≤ x) :
    (max (-a - z) 0) ^ 2 ≤ (x - z) ^ 2 := by
  rcases le_total (-a - z) 0 with h | h
  · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · rw [max_eq_left h]
    exact pow_le_pow_left₀ h (sub_le_sub_right hx z) 2

#print axioms Project04.Formal.walshBarrier_point

/-- The exact integral lower bound only uses the marginal of G and the floor of X. -/
theorem walshBarrier_coordinate {X G : Ω → ℝ}
    (hx : ∀ᵐ ω ∂μ, -a ≤ X ω) (hg : AEMeasurable G μ) (hlaw : μ.map G = ν)
    (hi : Integrable (fun ω => (X ω - σ * G ω) ^ 2) μ) :
    Integrable (fun z => (max (-a - σ * z) 0) ^ 2) ν ∧
    (∫ z, (max (-a - σ * z) 0) ^ 2 ∂ν) ≤
      ∫ ω, (X ω - σ * G ω) ^ 2 ∂μ := by
  let f := fun z : ℝ => (max (-a - σ * z) 0) ^ 2
  have hfc : Continuous f :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const).pow 2
  have hle : ∀ᵐ ω ∂μ, f (G ω) ≤ (X ω - σ * G ω) ^ 2 :=
    hx.mono fun _ h => walshBarrier_point h
  have hf : Integrable (f ∘ G) μ := by
    apply hi.mono' (hfc.measurable.comp_aemeasurable hg).aestronglyMeasurable
    filter_upwards [hle] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (f ∘ G) ω from sq_nonneg _)]
    exact h
  rw [← hlaw]
  exact ⟨(integrable_map_measure hfc.measurable.aestronglyMeasurable hg).mpr hf,
    (integral_map hg hfc.measurable.aestronglyMeasurable).trans_le
      (integral_mono_ae hf hi hle)⟩

#print axioms Project04.Formal.walshBarrier_coordinate

/-- On the indicated tail the distance to the count floor is at least one. -/
theorem walshBarrier_tail [IsFiniteMeasure ν]
    (ha : a ≤ A) (hA : 0 ≤ A) (hs : 1 / 2 ≤ σ)
    (hi : Integrable (fun z => (max (-a - σ * z) 0) ^ 2) ν) :
    ν.real (Set.Iic (-(2 * (A + 1)))) ≤ ∫ z, (max (-a - σ * z) 0) ^ 2 ∂ν := by
  let s := Set.Iic (-(2 * (A + 1)))
  have h : (∫ _ in s, (1 : ℝ) ∂ν) ≤ ∫ z in s, (max (-a - σ * z) 0) ^ 2 ∂ν := by
    apply setIntegral_mono_on (integrable_const (μ := ν) (1 : ℝ)).integrableOn hi.integrableOn
      measurableSet_Iic
    intro z hz
    change z ≤ -(2 * (A + 1)) at hz
    have hmul := mul_le_mul_of_nonpos_right hs (show z ≤ 0 by linarith)
    have h1 : 1 ≤ max (-a - σ * z) 0 := le_max_of_le_left (by linarith)
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h1 2
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  exact h.trans (setIntegral_le_integral hi (ae_of_all ν fun _ => sq_nonneg _))

#print axioms Project04.Formal.walshBarrier_tail

/-- Passing from marginal costs to the integral of a weighted sum.
The weights are probabilities on the transformed coordinates. -/
theorem walshBarrier_weighted {ι : Type*} [Fintype ι] {w : ι → ℝ}
    {D : ι → Ω → ℝ} {q : ℝ} (hw : IsLaw w) (hi : ∀ i, Integrable (D i) μ)
    (hq : ∀ i, q ≤ ∫ ω, D i ω ∂μ) :
    q ≤ ∫ ω, ∑ i, w i * D i ω ∂μ := by
  rw [integral_finset_sum Finset.univ
    (f := fun i ω => w i * D i ω) (fun i _ => (hi i).const_mul (w i))]
  calc
    q = ∑ i, w i * q := by rw [← Finset.sum_mul, hw.2, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hq i) (hw.1 i)

#print axioms Project04.Formal.walshBarrier_weighted

variable {m n : ℕ} {X G : Fin m → Ω → ℝ}

/-- Equal weights correspond to the Walsh prior including the zero score. -/
theorem walshBarrier_average (hm : 0 < m)
    (hx : ∀ i, ∀ᵐ ω ∂μ, -a ≤ X i ω) (hg : ∀ i, AEMeasurable (G i) μ)
    (hlaw : ∀ i, μ.map (G i) = ν)
    (hi : ∀ i, Integrable (fun ω => (X i ω - σ * G i ω) ^ 2) μ) :
    Integrable (fun z => (max (-a - σ * z) 0) ^ 2) ν ∧
    (∫ z, (max (-a - σ * z) 0) ^ 2 ∂ν) ≤
      ∫ ω, (∑ i, (X i ω - σ * G i ω) ^ 2) / (m : ℝ) ∂μ := by
  have h := fun i => walshBarrier_coordinate (hx i) (hg i) (hlaw i) (hi i)
  refine ⟨(h ⟨0, hm⟩).1, ?_⟩
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [integral_div, integral_finset_sum Finset.univ
    (f := fun i ω => (X i ω - σ * G i ω) ^ 2) (fun i _ => hi i), le_div_iff₀ hm']
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ => (h i).2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at hs
  exact hs

#print axioms Project04.Formal.walshBarrier_average

/-- The same lower bound for every coupling whenever n / m is bounded. -/
theorem walshBarrier_ratio [IsFiniteMeasure ν] (hm : 2 ≤ m)
    (hA : 0 ≤ A) (hn : (n : ℝ) / m ≤ A ^ 2)
    (hx : ∀ i, ∀ᵐ ω ∂μ, -Real.sqrt ((n : ℝ) / m) ≤ X i ω)
    (hg : ∀ i, AEMeasurable (G i) μ) (hlaw : ∀ i, μ.map (G i) = ν)
    (hi : ∀ i, Integrable (fun ω =>
      (X i ω - Real.sqrt (1 - 1 / (m : ℝ)) * G i ω) ^ 2) μ) :
    ν.real (Set.Iic (-(2 * (A + 1)))) ≤
      ∫ ω, (∑ i, (X i ω - Real.sqrt (1 - 1 / (m : ℝ)) * G i ω) ^ 2) / (m : ℝ) ∂μ := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : (1 : ℝ) / 2 ≤ Real.sqrt (1 - 1 / (m : ℝ)) := by
    have hr : (1 : ℝ) / m ≤ 1 / 2 := (div_le_iff₀ (by linarith : (0 : ℝ) < m)).mpr
      (by linarith)
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hm0 : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hm
  obtain ⟨hf, h⟩ := walshBarrier_average hm0 hx hg hlaw hi
  exact (walshBarrier_tail ((Real.sqrt_le_left hA).mpr hn) hA hs hf).trans h

#print axioms Project04.Formal.walshBarrier_ratio

/-- At n = m the single fixed tail at -4 suffices for every m ≥ 2. -/
theorem walshBarrier_diagonal [IsFiniteMeasure ν] (hm : 2 ≤ m)
    (hx : ∀ i, ∀ᵐ ω ∂μ, -1 ≤ X i ω)
    (hg : ∀ i, AEMeasurable (G i) μ) (hlaw : ∀ i, μ.map (G i) = ν)
    (hi : ∀ i, Integrable (fun ω =>
      (X i ω - Real.sqrt (1 - 1 / (m : ℝ)) * G i ω) ^ 2) μ) :
    ν.real (Set.Iic (-4)) ≤
      ∫ ω, (∑ i, (X i ω - Real.sqrt (1 - 1 / (m : ℝ)) * G i ω) ^ 2) / (m : ℝ) ∂μ := by
  have hm0 : (m : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hm)
    exact hpos.ne'
  have h := walshBarrier_ratio (X := X) (G := G) (μ := μ) (n := m) (A := 1) hm zero_le_one
    (by rw [div_self hm0, one_pow]) (by simpa only [div_self hm0, Real.sqrt_one] using hx)
    hg hlaw hi
  rw [show -(2 * ((1 : ℝ) + 1)) = -4 by norm_num] at h
  exact h

#print axioms Project04.Formal.walshBarrier_diagonal

/-- No minimizing coupling is required. C k may index all coupling costs
at the k-th tested sample size, including along an arbitrary subsequence. -/
theorem walshBarrier_not_tendsto {C : ℕ → Set ℝ} {p : ℝ} (hp : 0 < p)
    (h : ∀ᶠ k in atTop, (C k).Nonempty ∧ ∀ c ∈ C k, p ≤ c) :
    ¬ Tendsto (fun k => sInf (C k)) atTop (𝓝 0) := by
  intro ht
  obtain ⟨k, hk, hlt⟩ := (h.and ((tendsto_order.mp ht).2 p hp)).exists
  exact not_le_of_gt hlt (le_csInf hk.1 hk.2)

#print axioms Project04.Formal.walshBarrier_not_tendsto

end Project04.Formal
