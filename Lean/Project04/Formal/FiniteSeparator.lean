import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.Module.OrderedSMul
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith

/-!
Finite-dimensional separation of a compact convex set
from an orthant.
-/

namespace Project04.Formal

variable {I J : Type*} {α γ : ℝ}

/-- A functional bounded below on the target is nonnegative along
every simultaneous decrease of cold and increase of hot coordinates. -/
theorem finiteSeparatorRay (f : ((I → ℝ) × (J → ℝ)) →L[ℝ] ℝ) {v : ℝ}
    (hv : ∀ z : (I → ℝ) × (J → ℝ), (∀ i, z.1 i ≤ α) ∧ (∀ j, γ ≤ z.2 j) → v < f z)
    (w : (I → ℝ) × (J → ℝ)) (hx : ∀ i, w.1 i ≤ 0) (hy : ∀ j, 0 ≤ w.2 j) :
    0 ≤ f w := by
  let o : (I → ℝ) × (J → ℝ) := (fun _ => α, fun _ => γ)
  have h0 := hv o ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  apply le_of_not_gt
  intro hneg
  let c := (f o - v) / (-f w)
  have hpos : 0 < -f w := neg_pos.mpr hneg
  have hc : 0 ≤ c := (div_pos (sub_pos.mpr h0) hpos).le
  have hr : v < f (o + c • w) := by
    apply hv
    constructor
    · intro i
      change α + c * w.1 i ≤ α
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hc (hx i))
    · intro j
      change γ ≤ γ + c * w.2 j
      exact le_add_of_nonneg_right (mul_nonneg hc (hy j))
  have he : c * (-f w) = f o - v := div_mul_cancel₀ _ hpos.ne'
  rw [map_add, map_smul, smul_eq_mul] at hr
  linarith only [he, hr]

variable [Fintype I] [Fintype J]

/-- Extract signed weights from the continuous functional on the product. -/
theorem finiteSeparatorWeights (f : ((I → ℝ) × (J → ℝ)) →L[ℝ] ℝ) {v : ℝ}
    (hv : ∀ z : (I → ℝ) × (J → ℝ), (∀ i, z.1 i ≤ α) ∧ (∀ j, γ ≤ z.2 j) → v < f z) :
    ∃ (a : I → ℝ) (b : J → ℝ), (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧
      ∀ z : (I → ℝ) × (J → ℝ), f z = (∑ j, b j * z.2 j) - (∑ i, a i * z.1 i) := by
  classical
  let C : I → (I → ℝ) × (J → ℝ) := fun i => (fun k => if i = k then -1 else 0, 0)
  let H : J → (I → ℝ) × (J → ℝ) := fun j => (0, fun k => if j = k then 1 else 0)
  refine ⟨fun i => f (C i), fun j => f (H j), ?_, ?_, ?_⟩
  · intro i
    refine finiteSeparatorRay f hv (C i) ?_ (fun _ => le_rfl)
    intro k
    change (if i = k then (-1 : ℝ) else 0) ≤ 0
    split
    · exact neg_nonpos.mpr zero_le_one
    · exact le_rfl
  · intro j
    refine finiteSeparatorRay f hv (H j) (fun _ => le_rfl) ?_
    intro k
    change 0 ≤ (if j = k then (1 : ℝ) else 0)
    split
    · exact zero_le_one
    · exact le_rfl
  · intro z
    have he : (∑ j, z.2 j • H j) - (∑ i, z.1 i • C i) = z := by
      apply Prod.ext
      · funext k
        simp [Prod.fst_sum, H, C, mul_ite]
      · funext k
        simp [Prod.snd_sum, H, C, mul_ite]
    calc
      f z = f ((∑ j, z.2 j • H j) - (∑ i, z.1 i • C i)) := congrArg f he.symm
      _ = _ := by simp only [map_sub, map_sum, map_smul, smul_eq_mul, mul_comm]

variable {K : Set ((I → ℝ) × (J → ℝ))}

/-- The signed score attains a maximum strictly below the target score.
In particular the gap does not depend on the point of K. -/
theorem finiteSeparatorMax (hne : K.Nonempty) (hcompact : IsCompact K) (hconvex : Convex ℝ K)
    (hdis : Disjoint K {z | (∀ i, z.1 i ≤ α) ∧ (∀ j, γ ≤ z.2 j)}) :
    ∃ (a : I → ℝ) (b : J → ℝ) (u : ℝ), (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧
      IsGreatest ((fun z : (I → ℝ) × (J → ℝ) =>
        (∑ j, b j * z.2 j) - (∑ i, a i * z.1 i)) '' K) u ∧
      u < γ * (∑ j, b j) - α * (∑ i, a i) := by
  let T := Set.Iic (fun _ : I => α) ×ˢ Set.Ici (fun _ : J => γ)
  have hT : Convex ℝ T := (convex_Iic _).prod (convex_Ici _)
  have hclosed : IsClosed T := isClosed_Iic.prod isClosed_Ici
  have hd : Disjoint K T := hdis
  obtain ⟨f, u, v, hK, huv, ht⟩ :=
    geometric_hahn_banach_compact_closed hconvex hcompact hT hclosed hd
  obtain ⟨a, b, ha, hb, hf⟩ := finiteSeparatorWeights (α := α) (γ := γ) f (v := v) ht
  obtain ⟨z, hz, hmax⟩ := hcompact.exists_isMaxOn hne f.continuous.continuousOn
  refine ⟨a, b, f z, ha, hb, ⟨⟨z, hz, (hf z).symm⟩, ?_⟩, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hf w).symm.le.trans (hmax hw)
  · have hv := ht (fun _ => α, fun _ => γ) ⟨Set.mem_Iic.mpr le_rfl, Set.mem_Ici.mpr le_rfl⟩
    rw [hf] at hv
    apply ((hK z hz).trans huv).trans
    rw [mul_comm γ, mul_comm α, Finset.sum_mul, Finset.sum_mul]
    exact hv

/-- Finite-dimensional strict separation with nonnegative cold and hot weights. -/
theorem finiteSeparator (hne : K.Nonempty) (hcompact : IsCompact K) (hconvex : Convex ℝ K)
    (hdis : Disjoint K {z | (∀ i, z.1 i ≤ α) ∧ (∀ j, γ ≤ z.2 j)}) :
    ∃ (a : I → ℝ) (b : J → ℝ), (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧
      ∀ z ∈ K, (∑ j, b j * z.2 j) - (∑ i, a i * z.1 i) <
        γ * (∑ j, b j) - α * (∑ i, a i) := by
  obtain ⟨a, b, u, ha, hb, hmax, hu⟩ := finiteSeparatorMax hne hcompact hconvex hdis
  exact ⟨a, b, ha, hb, fun z hz => (hmax.2 ⟨z, hz, rfl⟩).trans_lt hu⟩

end Project04.Formal

#print axioms Project04.Formal.finiteSeparatorRay
#print axioms Project04.Formal.finiteSeparatorWeights
#print axioms Project04.Formal.finiteSeparatorMax
#print axioms Project04.Formal.finiteSeparator
