import Project04.Formal.WalshTransform
import Project04.Formal.WalshBarrier
import Project04.Formal.GaussianTail

/-! Use the actual Gaussian law of each inverse coordinate.
No independence requirement is placed on the joint coupling. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace Project04.Formal

/-- A normalized orthogonal transform, observed counts and a coupled score vector.
Only the inverse Gaussian marginal law is assumed. -/
structure WalshObstructionData (m n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) where
  A : Fin m → Fin m → ℝ
  rows : walshRows A
  cols : walshCols A
  r : Fin m
  c : ℝ
  row : ∀ j, A r j = c
  nz : c ≠ 0
  N : Ω → Fin m → ℕ
  counts : ∀ j, AEMeasurable (fun ω => (N ω j : ℝ)) μ
  total : ∀ᵐ ω ∂μ, (∑ j, (N ω j : ℝ)) = (n : ℝ)
  Z : Ω → Fin m → ℝ
  marginal : ∀ j, μ.map (fun ω => walshInverse A (Z ω) j) =
    gaussianReal 0 (1 - 1 / (m : ℝ)).toNNReal

variable {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The error in the original score coordinates, including the zero score. -/
noncomputable def walshObstructionCost (D : WalshObstructionData m n μ) : ℝ :=
  ∫ ω, (∑ i, (walshEmpirical D.A D.r (D.N ω) ((n : ℝ) / m) i - D.Z ω i) ^ 2) /
    (m : ℝ) ∂μ

#print axioms Project04.Formal.walshObstructionCost

theorem walshObstruction_standard {V : Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (hV : μ.map V = gaussianReal 0 v.toNNReal) :
    μ.map (fun ω => (Real.sqrt v)⁻¹ * V ω) = gaussianReal 0 1 := by
  let t := (Real.sqrt v)⁻¹
  have hm : AEMeasurable V μ := aemeasurable_of_map_neZero (by rw [hV]; infer_instance)
  let t₂ : ℝ≥0 := ⟨t ^ 2, sq_nonneg t⟩
  have ht : t₂ * v.toNNReal = 1 := by
    apply NNReal.eq
    change ((Real.sqrt v)⁻¹) ^ 2 * (v.toNNReal : ℝ) = 1
    rw [inv_pow, Real.sq_sqrt hv.le, Real.coe_toNNReal v hv.le, inv_mul_cancel₀ hv.ne']
  change μ.map ((fun x : ℝ => t * x) ∘ V) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (measurable_id'.const_mul t).aemeasurable hm,
    hV, gaussianReal_map_const_mul, mul_zero]
  exact congrArg (gaussianReal 0) ht

#print axioms Project04.Formal.walshObstruction_standard

/-- Squared transformed discrepancies are integrable, even for dependent coordinates. -/
theorem walshObstruction_integrable [IsFiniteMeasure μ] (D : WalshObstructionData m n μ)
    (j : Fin m) (ρ σ : ℝ) {G : Ω → ℝ} (hg : μ.map G = gaussianReal 0 1) :
    Integrable (fun ω => (walshCentered (D.N ω) ρ j - σ * G ω) ^ 2) μ := by
  let B := (n : ℝ) * (Real.sqrt ρ)⁻¹ + Real.sqrt ρ
  let U := fun ω => walshCentered (D.N ω) ρ j
  have hu : AEMeasurable U μ := by
    unfold U walshCentered
    exact ((D.counts j).mul aemeasurable_const).sub aemeasurable_const
  have hh : Integrable (fun ω => 2 * B ^ 2 + (2 * σ ^ 2) * G ω ^ 2) μ :=
    (integrable_const _).add ((gaussianTail_integrable_sq hg).const_mul _)
  apply hh.mono'
  · have hs : AEMeasurable (fun ω => σ * G ω) μ :=
      aemeasurable_const.mul (gaussianTail_aemeasurable hg)
    exact ((hu.sub hs).pow_const (2 : ℕ)).aestronglyMeasurable
  filter_upwards [D.total] with ω ht
  have hn : (D.N ω j : ℝ) ≤ n := by
    rw [← ht]
    exact Finset.single_le_sum (f := fun i => (D.N ω i : ℝ))
      (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ j)
  have hu' : |U ω| ≤ B := by
    have hr := Real.sqrt_nonneg ρ
    have hx := mul_le_mul_of_nonneg_right hn (inv_nonneg.mpr hr)
    have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (D.N ω j)) (inv_nonneg.mpr hr)
    unfold U walshCentered B
    rw [abs_le]
    constructor <;> linarith only [hr, hx, h0]
  have hb : U ω ^ 2 ≤ B ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu' 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (U ω - σ * G ω) ^ 2 ≤ _
  nlinarith only [hb, sq_nonneg (U ω + σ * G ω)]

#print axioms Project04.Formal.walshObstruction_integrable

/-- Put the exact positive-part integral and any fixed tail bound back
in the original score system. -/
theorem walshObstruction_ratio [IsProbabilityMeasure μ] (D : WalshObstructionData m n μ)
    (hm : 2 ≤ m) (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) (hρ : (n : ℝ) / m ≤ a ^ 2) :
    (∫ z, (max (-Real.sqrt ((n : ℝ) / m) - Real.sqrt (1 - 1 / (m : ℝ)) * z) 0) ^ 2
      ∂gaussianReal 0 1) ≤ walshObstructionCost D ∧
    (gaussianReal 0 1).real (Set.Iic (-(2 * (a + 1)))) ≤ walshObstructionCost D := by
  have hm0 : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  let ρ := (n : ℝ) / m
  let v := 1 - 1 / (m : ℝ)
  let σ := Real.sqrt v
  let X := fun j ω => walshCentered (D.N ω) ρ j
  let G := fun j ω => σ⁻¹ * walshInverse D.A (D.Z ω) j
  have hpos : 0 < ρ := div_pos (Nat.cast_pos.mpr hn) hmpos
  have hv : 0 < v := sub_pos.mpr ((div_lt_iff₀ hmpos).mpr (by linarith only [hm']))
  have hs : 0 < σ := Real.sqrt_pos.mpr hv
  have hg : ∀ j, μ.map (G j) = gaussianReal 0 1 :=
    fun j => walshObstruction_standard hv (D.marginal j)
  have hmg := fun j => gaussianTail_aemeasurable (hg j)
  have hx : ∀ j, ∀ᵐ ω ∂μ, -Real.sqrt ρ ≤ X j ω :=
    fun j => ae_of_all μ fun ω => walshTransform_floor (D.N ω) ρ j
  have hi : ∀ j, Integrable (fun ω => (X j ω - σ * G j ω) ^ 2) μ :=
    fun j => walshObstruction_integrable D j ρ σ (hg j)
  have hid : walshObstructionCost D =
      ∫ ω, (∑ j, (X j ω - σ * G j ω) ^ 2) / (m : ℝ) ∂μ := by
    unfold walshObstructionCost
    apply integral_congr_ae
    filter_upwards [D.total] with ω ht
    have htotal : (∑ j, (D.N ω j : ℝ)) = (m : ℝ) * ρ := by
      rw [ht, mul_comm, div_mul_cancel₀ _ hmpos.ne']
    rw [walshTransform_score D.rows D.row D.nz hpos htotal,
      (walshTransform_barrier D.rows D.cols (D.N ω) ρ (D.Z ω)).2]
    simp only [X, G, mul_inv_cancel_left₀ hs.ne']
  rw [hid]
  exact ⟨(walshBarrier_average hm0 hx hmg hg hi).2,
    walshBarrier_ratio (n := n) hm ha hρ hx hmg hg hi⟩

#print axioms Project04.Formal.walshObstruction_ratio

/-- The same strictly positive constant works for every diagonal coupling. -/
theorem walshObstruction_diagonal [IsProbabilityMeasure μ] (D : WalshObstructionData m m μ)
    (hm : 2 ≤ m) :
    0 < (gaussianReal 0 1).real (Set.Iic (-4)) ∧
    (gaussianReal 0 1).real (Set.Iic (-4)) ≤ walshObstructionCost D := by
  have hm0 : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hm
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm0
  have h := (walshObstruction_ratio D hm hm0 (a := 1) zero_le_one
    (by rw [div_self hp.ne', one_pow])).2
  rw [show -(2 * ((1 : ℝ) + 1)) = -4 by norm_num] at h
  exact ⟨gaussianTail_pos (-4), h⟩

#print axioms Project04.Formal.walshObstruction_diagonal

/-- Each coupling may live on its own probability space. -/
def walshObstructionCosts (m n : ℕ) : Set ℝ :=
  {u | ∃ (S : Type) (_ : MeasurableSpace S) (P : Measure S),
    IsProbabilityMeasure P ∧ ∃ D : WalshObstructionData m n P, u = walshObstructionCost D}

#print axioms Project04.Formal.walshObstructionCosts

/-- Varying dimensions and arbitrary nonempty subfamilies of attainable costs.
No minimizing coupling and no cardinality bound on the family is needed. -/
theorem walshObstruction_sequence {M N : ℕ → ℕ} {C : ℕ → Set ℝ} {a : ℝ}
    (ha : 0 ≤ a)
    (h : ∀ᶠ k in atTop, 2 ≤ M k ∧ 0 < N k ∧ (N k : ℝ) / M k ≤ a ^ 2 ∧
      (C k).Nonempty ∧ C k ⊆ walshObstructionCosts (M k) (N k)) :
    (∀ᶠ k in atTop, (gaussianReal 0 1).real (Set.Iic (-(2 * (a + 1)))) ≤ sInf (C k)) ∧
    ¬ Tendsto (fun k => sInf (C k)) atTop (𝓝 0) := by
  have hall : ∀ᶠ k in atTop, (C k).Nonempty ∧ ∀ u ∈ C k,
      (gaussianReal 0 1).real (Set.Iic (-(2 * (a + 1)))) ≤ u := by
    filter_upwards [h] with k hk
    obtain ⟨hm, hn, hr, hne, hsub⟩ := hk
    refine ⟨hne, ?_⟩
    intro u hu
    obtain ⟨S, space, P, hP, D, rfl⟩ := hsub hu
    exact (walshObstruction_ratio D hm hn ha hr).2
  exact ⟨hall.mono fun _ hk => le_csInf hk.1 hk.2,
    walshBarrier_not_tendsto (gaussianTail_pos _) hall⟩

#print axioms Project04.Formal.walshObstruction_sequence

theorem walshObstruction_diagonal_sequence {M : ℕ → ℕ} {C : ℕ → Set ℝ}
    (hM : Tendsto M atTop atTop)
    (hC : ∀ᶠ k in atTop, (C k).Nonempty ∧ C k ⊆ walshObstructionCosts (M k) (M k)) :
    ¬ Tendsto (fun k => sInf (C k)) atTop (𝓝 0) := by
  refine (walshObstruction_sequence (M := M) (N := M) (C := C) (a := 1) zero_le_one ?_).2
  filter_upwards [hM.eventually (eventually_ge_atTop 2), hC] with k hk hc
  have hp : 0 < M k := lt_of_lt_of_le (by decide : 0 < 2) hk
  exact ⟨hk, hp, by rw [div_self (Nat.cast_pos.mpr hp : (0 : ℝ) < M k).ne', one_pow], hc⟩

#print axioms Project04.Formal.walshObstruction_diagonal_sequence

end Project04.Formal
