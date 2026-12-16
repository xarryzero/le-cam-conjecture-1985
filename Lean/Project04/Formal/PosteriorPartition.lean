import Project04.Basics
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Archimedean
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Project04.Formal.WalshPathLaw
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Real
import Project04.Formal.PosteriorCoupling
import Project04.Formal.PosteriorInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Field
import Mathlib.MeasureTheory.Measure.Prod
import Project04.Formal.FiniteDecisions

section PosteriorGrid

/-! A common finite observation for a finite family of posterior coordinates.
The first component of the report preserves all prescribed finite labels. -/

namespace Project04.Formal

/-- Points of the nonnegative half-line in a common bin differ by less
than the mesh. No exclusion of the right endpoint of [0,1] is needed. -/
theorem posteriorGrid_bin {x y ε : ℝ} (he : 0 < ε) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ⌊x / ε⌋₊ = ⌊y / ε⌋₊) : |x - y| < ε := by
  have upper (u v : ℝ) (hv : 0 ≤ v) (heq : ⌊u / ε⌋₊ = ⌊v / ε⌋₊) :
      u - v < ε := by
    have hu := Nat.lt_floor_add_one (u / ε)
    rw [heq] at hu
    have hsub : (u - v) / ε < 1 := by
      rw [sub_div]
      linarith only [hu, Nat.floor_le (div_nonneg hv he.le)]
    simpa only [one_mul] using (div_lt_iff₀ he).mp hsub
  exact abs_lt.mpr ⟨by linarith only [upper y x hx h.symm], upper x y hy h⟩

#print axioms Project04.Formal.posteriorGrid_bin

/-- One finite measurable partition preserves every label exactly while
controlling the oscillation of every test on every fibre. -/
theorem posteriorGrid {I X Ω : Type} [Fintype I] [Fintype X] [Nonempty X]
    [MeasurableSpace Ω] (F : I → Ω → X) (a : I → Ω → ℝ)
    (hf : ∀ i x, MeasurableSet {ω | F i ω = x}) (ha : ∀ i, Measurable (a i))
    (hb : ∀ i, IsTest (a i)) {ε : ℝ} (he : 0 < ε) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (g : Ω → J) (b : I → J → X),
      (∀ j, MeasurableSet {ω | g ω = j}) ∧
      (∀ i ω, b i (g ω) = F i ω) ∧
      (∀ i ω ω', g ω = g ω' → |a i ω - a i ω'| ≤ ε) := by
  classical
  have hcell (i : I) (m : ℕ) : MeasurableSet {ω | ⌊a i ω / ε⌋₊ = m} := by
    have hs : {ω | ⌊a i ω / ε⌋₊ = m} =
        (fun ω => a i ω / ε) ⁻¹' Set.Ico (m : ℝ) ((m : ℝ) + 1) := by
      ext ω
      exact Nat.floor_eq_iff (div_nonneg (hb i ω).1 he.le)
    rw [hs]
    exact (ha i).div_const ε measurableSet_Ico
  let n := ⌊(1 : ℝ) / ε⌋₊
  let q : I → Ω → Fin (n + 1) := fun i ω =>
    ⟨⌊a i ω / ε⌋₊, Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (hb i ω).2 he.le))⟩
  let J := (I → X) × (I → Fin (n + 1))
  let g : Ω → J := fun ω => (fun i => F i ω, fun i => q i ω)
  refine ⟨J, inferInstance, inferInstance, g, fun i j => j.1 i, ?_, fun _ _ => rfl, ?_⟩
  · intro j
    have hset : {ω | g ω = j} =
        (⋂ i, {ω | F i ω = j.1 i}) ∩
        (⋂ i, {ω | ⌊a i ω / ε⌋₊ = (j.2 i).val}) := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro h
        exact ⟨fun i => congrArg (fun k : J => k.1 i) h,
          fun i => congrArg (fun k : J => (k.2 i).val) h⟩
      · rintro ⟨hF, hq⟩
        exact Prod.ext (funext hF) (funext fun i => Fin.ext (hq i))
    rw [hset]
    exact (MeasurableSet.iInter fun i => hf i (j.1 i)).inter
      (MeasurableSet.iInter fun i => hcell i (j.2 i).val)
  · intro i ω ω' h
    exact (posteriorGrid_bin he (hb i ω).1 (hb i ω').1
      (congrArg (fun k : J => (k.2 i).val) h)).le

#print axioms Project04.Formal.posteriorGrid

end Project04.Formal

end PosteriorGrid

section PosteriorCells

/-! Section 154.2. Finite report labels of a general observation.
Only the cells need to be measurable. Labels of zero mass are allowed. -/

namespace Project04.Formal

open MeasureTheory

variable {J Ω : Type} [Fintype J] [MeasurableSpace Ω] {g : Ω → J}

/-- A score on the reported label has the same expectation under the
original experiment and the row of cell probabilities. -/
theorem posteriorCells_risk (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hg : ∀ j, MeasurableSet {ω | g ω = j}) (f : J → ℝ) :
    (∫ ω, f (g ω) ∂μ) = risk (fun j => μ.real {ω | g ω = j}) f := by
  letI : MeasurableSpace J := ⊤
  letI : MeasurableSingletonClass J := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hm : Measurable g := measurable_to_countable' (fun j => hg j)
  exact (walshPathLaw (μ := μ) (p := fun j => μ.real {ω | g ω = j})
    hm (fun _ => rfl) f).2

#print axioms Project04.Formal.posteriorCells_risk

/-- Every finite measurable partition supplies a normalized probability row. -/
theorem posteriorCells_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hg : ∀ j, MeasurableSet {ω | g ω = j}) :
    IsLaw (fun j => μ.real {ω | g ω = j}) := by
  refine ⟨fun _ => measureReal_nonneg, ?_⟩
  have h := posteriorCells_risk μ hg (fun _ => (1 : ℝ))
  simpa only [risk, mul_one, integral_const, measureReal_univ_eq_one, one_smul] using h.symm

#print axioms Project04.Formal.posteriorCells_law

/-- The cell containing the sampled observation has positive mass almost surely. -/
theorem posteriorCells_pos (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hg : ∀ j, MeasurableSet {ω | g ω = j}) :
    ∀ᵐ ω ∂μ, 0 < μ.real {w | g w = g ω} := by
  have h : ∀ᵐ ω ∂μ, ∀ j, g ω = j → 0 < μ.real {w | g w = j} := by
    refine ae_all_iff.mpr ?_
    intro j
    by_cases hz : μ.real {w | g w = j} = 0
    · have h0 : μ {w | g w = j} = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hz
      have ha : ∀ᵐ ω ∂μ, g ω ≠ j := measure_zero_iff_ae_nmem.mp h0
      exact ha.mono fun _ hne he => (hne he).elim
    · have hp := lt_of_le_of_ne ((posteriorCells_law μ hg).1 j) (Ne.symm hz)
      exact ae_of_all μ fun _ _ => hp
  exact h.mono fun ω hw => hw (g ω) rfl

#print axioms Project04.Formal.posteriorCells_pos

end Project04.Formal

end PosteriorCells

section PosteriorBin

/-! The posterior after a deterministic report is the cell
average of the original posterior under the equal-prior mixture. -/

open MeasureTheory

namespace Project04.Formal

/-- Only the cell of the given point must have positive reference mass.
The report alphabet need not carry a sigma algebra. -/
theorem posteriorBin {J Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (Y : Ω → ℝ)
    (hy : Measurable Y)
    (hd : ∀ s, MeasurableSet s → ν.real s = ∫ ω in s, Real.exp (Y ω) ∂μ)
    (g : Ω → J) (hg : ∀ j, MeasurableSet {ω | g ω = j}) {ε : ℝ}
    (ha : ∀ ω ω', g ω = g ω' → |postLogistic (Y ω) - postLogistic (Y ω')| ≤ ε)
    (ω : Ω) (h : 0 < μ.real {w | g w = g ω}) :
    |binaryPost (fun j => μ.real {w | g w = j}) (fun j => ν.real {w | g w = j})
      (g ω) - postLogistic (Y ω)| ≤ ε := by
  let s := {w | g w = g ω}
  let a := postLogistic (Y ω)
  let L := fun w => Real.exp (Y w)
  have hs : MeasurableSet s := hg (g ω)
  have hdens : ν.real s = ∫ w in s, L w ∂μ := hd s hs
  have hi : Integrable L μ := by
    refine ⟨(Real.continuous_exp.measurable.comp hy).aestronglyMeasurable, ?_⟩
    by_contra hn
    have hni : ¬ Integrable L μ := fun hi' => hn hi'.2
    have hu : ν.real Set.univ = ∫ w in Set.univ, L w ∂μ := hd _ MeasurableSet.univ
    rw [measureReal_univ_eq_one, setIntegral_univ, integral_undef hni] at hu
    exact one_ne_zero hu
  have h1 : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  have hw : Integrable (fun w => 1 + L w) μ := h1.add'' hi
  have hmass (t : ℝ) :
      (∫ w in s, t * (1 + L w) ∂μ) = t * (μ.real s + ν.real s) := by
    rw [integral_const_mul, integral_add h1.integrableOn hi.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one, ← hdens]
  have hb (w : Ω) (hw' : w ∈ s) :
      (a - ε) * (1 + L w) ≤ L w ∧ L w ≤ (a + ε) * (1 + L w) := by
    have hp : 0 < 1 + L w := add_pos zero_lt_one (Real.exp_pos _)
    have ha' : |L w / (1 + L w) - a| ≤ ε := ha w ω hw'
    obtain ⟨hl, hu⟩ := abs_le.mp ha'
    exact ⟨(le_div_iff₀ hp).mp (by linarith only [hl]),
      (div_le_iff₀ hp).mp (by linarith only [hu])⟩
  have hl := setIntegral_mono_on (hw.const_mul (a - ε)).integrableOn hi.integrableOn hs
    (fun w hw' => (hb w hw').1)
  have hu := setIntegral_mono_on hi.integrableOn (hw.const_mul (a + ε)).integrableOn hs
    (fun w hw' => (hb w hw').2)
  rw [hmass, ← hdens] at hl hu
  have hp : 0 < μ.real s + ν.real s := add_pos_of_pos_of_nonneg h measureReal_nonneg
  change |ν.real s / (μ.real s + ν.real s) - a| ≤ ε
  exact abs_le.mpr ⟨by linarith only [(le_div_iff₀ hp).mpr hl],
    by linarith only [(div_le_iff₀ hp).mpr hu]⟩

end Project04.Formal

#print axioms Project04.Formal.posteriorBin

end PosteriorBin

section PosteriorLift

/-! Lift a shared finite coupling through a measurable partition.
No regular conditional probability on the observation space is required. -/

namespace Project04.Formal

open MeasureTheory Finset
open scoped ENNReal

/-- The normalized coefficients restore the entire measure on each cell.
For a null cell all of its measurable subevents have mass zero. -/
theorem posteriorLift_column {X : Type} [Fintype X] {w : X → ℝ} {a b : ℝ≥0∞}
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = a.toReal) (ha : a ≠ ⊤) (hb : b ≤ a) :
    (∑ x, ENNReal.ofReal (w x / a.toReal) * b) = b := by
  by_cases h : a = 0
  · have hb0 : b = 0 := nonpos_iff_eq_zero.mp (hb.trans_eq h)
    simp [hb0]
  have hp : 0 < a.toReal := ENNReal.toReal_pos h ha
  have hnn (x : X) (_ : x ∈ (univ : Finset X)) : 0 ≤ w x / a.toReal :=
    div_nonneg (hw x) hp.le
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_div,
    hs, div_self hp.ne', ENNReal.ofReal_one, one_mul]

/-- On a null cell the prescribed joint masses also vanish. -/
theorem posteriorLift_atom {X : Type} [Fintype X] {w : X → ℝ} {a : ℝ≥0∞}
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = a.toReal) (ha : a ≠ ⊤) (x : X) :
    ENNReal.ofReal (w x / a.toReal) * a = ENNReal.ofReal (w x) := by
  by_cases h : a = 0
  · have h0 : w x = 0 := by
      have hle : w x ≤ ∑ y, w y := single_le_sum (fun i _ => hw i) (mem_univ x)
      rw [hs, h, ENNReal.toReal_zero] at hle
      exact le_antisymm hle (hw x)
    simp [h, h0]
  have hp : 0 < a.toReal := ENNReal.toReal_pos h ha
  calc
    _ = ENNReal.ofReal (w x / a.toReal) * ENNReal.ofReal a.toReal := by
      rw [ENNReal.ofReal_toReal ha]
    _ = _ := by
      rw [← ENNReal.ofReal_mul (div_nonneg (hw x) hp.le), div_mul_cancel₀ _ hp.ne']

/-- Partition any measurable event by a finite-valued statistic,
without putting a measurable space on the set of labels. -/
theorem posteriorLift_partition {J Ω : Type} [Fintype J] [MeasurableSpace Ω]
    (μ : Measure Ω) (g : Ω → J) (hg : ∀ j, MeasurableSet {ω | g ω = j})
    {t : Set Ω} (ht : MeasurableSet t) :
    (∑ j, μ (t ∩ {ω | g ω = j})) = μ t := by
  let s (j : J) := t ∩ {ω | g ω = j}
  have hd : Pairwise (fun j k => Disjoint (s j) (s k)) := by
    intro j k hjk
    apply Set.disjoint_left.mpr
    intro ω hj hk
    exact hjk ((show g ω = j from hj.2).symm.trans hk.2)
  have hu : (⋃ j, s j) = t := by
    ext ω
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨g ω, h, rfl⟩⟩
  have h := measure_iUnion (μ := μ) (f := s) hd (fun j => ht.inter (hg j))
  rw [hu, tsum_fintype] at h
  exact h.symm

/-- Preserve the prescribed finite joint law and recover the full second
marginal, using one common measure for all subsequent comparisons. -/
theorem posteriorLift {X J Ω : Type} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype J] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : Ω → J) (hg : ∀ j, MeasurableSet {ω | g ω = j})
    {p : X → ℝ} {U : X → J → ℝ} (hp : IsLaw p) (hu : IsKernel U)
    (he : push U p = fun j => μ.real {ω | g ω = j}) :
    ∃ ρ : Measure (X × Ω), IsProbabilityMeasure ρ ∧ ρ.map Prod.snd = μ ∧
      ∀ x j, ρ.real {z | z.1 = x ∧ g z.2 = j} = p x * U x j := by
  let S (j : J) : Set Ω := {ω | g ω = j}
  let w (j : J) (x : X) := p x * U x j
  have hw (j : J) (x : X) : 0 ≤ w j x := mul_nonneg (hp.1 x) ((hu x).1 j)
  have hs (j : J) : (∑ x, w j x) = (μ (S j)).toReal := congrFun he j
  let c (j : J) (x : X) := ENNReal.ofReal (w j x / (μ (S j)).toReal)
  let ρ : Measure (X × Ω) :=
    ∑ j, ∑ x, c j x • (μ.restrict (S j)).map (Prod.mk x)
  have happ (t : Set (X × Ω)) (ht : MeasurableSet t) :
      ρ t = ∑ j, ∑ x, c j x * μ ((Prod.mk x ⁻¹' t) ∩ S j) := by
    unfold ρ
    rw [Measure.finset_sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Measure.finset_sum_apply]
    refine sum_congr rfl fun x _ => ?_
    have hx : Measurable (Prod.mk x : Ω → X × Ω) := measurable_prodMk_left
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hx ht,
      Measure.restrict_apply (hx ht)]
  have hsnd : ρ.map Prod.snd = μ := by
    ext t ht
    rw [Measure.map_apply measurable_snd ht, happ _ (measurable_snd ht)]
    calc
      _ = ∑ j, μ (t ∩ S j) := by
        refine sum_congr rfl fun j _ => ?_
        exact posteriorLift_column (hw j) (hs j) (measure_ne_top μ (S j))
          (measure_mono (Set.inter_subset_right : t ∩ S j ⊆ S j))
      _ = _ := posteriorLift_partition μ g hg ht
  have hprob : IsProbabilityMeasure ρ := by
    constructor
    have h := congrArg (fun ν : Measure Ω => ν Set.univ) hsnd
    change (ρ.map Prod.snd) Set.univ = μ Set.univ at h
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
      measure_univ (μ := μ)] at h
    exact h
  refine ⟨ρ, hprob, hsnd, ?_⟩
  intro x j
  let E : Set (X × Ω) := {z | z.1 = x ∧ g z.2 = j}
  have hm : MeasurableSet E := (measurableSet_singleton x).prod (hg j)
  have hmass : ρ E = ENNReal.ofReal (w j x) := by
    rw [happ E hm, sum_eq_single_of_mem j (mem_univ j)]
    · rw [sum_eq_single_of_mem x (mem_univ x)]
      · have hid : (Prod.mk x ⁻¹' E) ∩ S j = S j := by
          ext ω
          change ((x = x ∧ g ω = j) ∧ g ω = j) ↔ g ω = j
          exact ⟨fun h => h.2, fun h => ⟨⟨rfl, h⟩, h⟩⟩
        rw [hid]
        exact posteriorLift_atom (hw j) (hs j) (measure_ne_top μ (S j)) x
      · intro y _ hy
        have hempty : (Prod.mk y ⁻¹' E) ∩ S j = ∅ := by
          ext ω
          change ((y = x ∧ g ω = j) ∧ g ω = j) ↔ False
          exact ⟨fun h => hy h.1.1, False.elim⟩
        rw [hempty, measure_empty, mul_zero]
    · intro k _ hk
      refine sum_eq_zero fun y _ => ?_
      have hempty : (Prod.mk y ⁻¹' E) ∩ S k = ∅ := by
        ext ω
        change ((y = x ∧ g ω = j) ∧ g ω = k) ↔ False
        exact ⟨fun h => hk (h.2.symm.trans h.1.2), False.elim⟩
      rw [hempty, measure_empty, mul_zero]
  change (ρ E).toReal = w j x
  rw [hmass, ENNReal.toReal_ofReal (hw j x)]

end Project04.Formal

#print axioms Project04.Formal.posteriorLift_column
#print axioms Project04.Formal.posteriorLift_atom
#print axioms Project04.Formal.posteriorLift_partition
#print axioms Project04.Formal.posteriorLift

end PosteriorLift

section PosteriorMSE

/-! A finite coupling lifted to an arbitrary observation space.
The cell error is required only almost everywhere under the second marginal. -/

namespace Project04.Formal

open MeasureTheory

variable {X J Ω : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype J] [MeasurableSpace Ω] {ρ : Measure (X × Ω)} [IsProbabilityMeasure ρ]
    {g : Ω → J} {p : X → ℝ} {U : X → J → ℝ}

omit [Fintype X] in
/-- Sum the disjoint joint cells, including null ones. -/
theorem posteriorMSE_marginal (hg : ∀ j, MeasurableSet {ω | g ω = j}) (hu : IsKernel U)
    (hl : ∀ x j, ρ.real {z | z.1 = x ∧ g z.2 = j} = p x * U x j) (x : X) :
    ρ.real {z | z.1 = x} = p x := by
  let s (j : J) : Set (X × Ω) := {z | z.1 = x ∧ g z.2 = j}
  have hm : ∀ j, MeasurableSet (s j) := fun j => (measurableSet_singleton x).prod (hg j)
  have hd : Pairwise (fun j k => Disjoint (s j) (s k)) := by
    intro j k hjk
    apply Set.disjoint_left.mpr
    intro z hj hk
    exact hjk ((show g z.2 = j from hj.2).symm.trans hk.2)
  have he : (⋃ j, s j) = {z : X × Ω | z.1 = x} := by
    ext z
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨g z.2, h, rfl⟩⟩
  calc
    _ = ∑ j, ρ.real (s j) := by
      rw [← he, measureReal_iUnion_fintype (μ := ρ) (f := s) hd hm]
    _ = ∑ j, p x * U x j := Finset.sum_congr rfl fun j _ => hl x j
    _ = p x := by rw [← Finset.mul_sum, (hu x).2, mul_one]

#print axioms Project04.Formal.posteriorMSE_marginal

/-- The quantized square is integrable and has exactly the finite cost. -/
theorem posteriorMSE_cost (hg : ∀ j, MeasurableSet {ω | g ω = j})
    (hl : ∀ x j, ρ.real {z | z.1 = x ∧ g z.2 = j} = p x * U x j)
    (a : X → ℝ) (b : J → ℝ) :
    Integrable (fun z => (a z.1 - b (g z.2))^2) ρ ∧
    (∫ z, (a z.1 - b (g z.2))^2 ∂ρ) = postCost U p a b := by
  classical
  letI : MeasurableSpace J := ⊤
  letI : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  have hmg : Measurable g := by
    intro s _
    have hpre : g ⁻¹' s = ⋃ j : s, {ω | g ω = j.val} := by
      ext ω
      rw [Set.mem_iUnion]
      change g ω ∈ s ↔ ∃ j : s, g ω = j.val
      exact ⟨fun h => ⟨⟨g ω, h⟩, rfl⟩, fun ⟨j, h⟩ => h.symm ▸ j.property⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun j => hg j.val
  let h : X × Ω → X × J := fun z => (z.1, g z.2)
  let w : X × J → ℝ := fun y => p y.1 * U y.1 y.2
  let f : X × J → ℝ := fun y => (a y.1 - b y.2)^2
  have hm : Measurable h := measurable_fst.prodMk (hmg.comp measurable_snd)
  have hx : ∀ y, ρ.real {z | h z = y} = w y := by
    rintro ⟨x, j⟩
    simpa only [h, w, Prod.mk.injEq] using hl x j
  obtain ⟨hi, he⟩ := walshPathLaw hm hx f
  refine ⟨hi, he.trans ?_⟩
  simp only [postCost, risk, w, f, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

#print axioms Project04.Formal.posteriorMSE_cost

/-- The genuine squared error is integrable. Its upper bound has two
terms, the cost under the finite joint law and the error inside cells. -/
theorem posteriorMSE_bound (hg : ∀ j, MeasurableSet {ω | g ω = j})
    (hl : ∀ x j, ρ.real {z | z.1 = x ∧ g z.2 = j} = p x * U x j)
    (a : X → ℝ) (b : J → ℝ) (c : Ω → ℝ) (ε : ℝ) (hc : Measurable c)
    (he : ∀ᵐ ω ∂(ρ.map Prod.snd), |b (g ω) - c ω| ≤ ε) :
    Integrable (fun z => (a z.1 - c z.2)^2) ρ ∧
    (∫ z, (a z.1 - c z.2)^2 ∂ρ) ≤ 2 * postCost U p a b + 2 * ε^2 := by
  obtain ⟨hi, hcost⟩ := posteriorMSE_cost hg hl a b
  let F := fun z : X × Ω => (a z.1 - c z.2)^2
  let G := fun z : X × Ω => 2 * (a z.1 - b (g z.2))^2 + 2 * ε^2
  have h₁ := hi.const_mul 2
  have h₂ : Integrable (fun _ : X × Ω => 2 * ε^2) ρ := integrable_const _
  have hG : Integrable G ρ := h₁.add'' h₂
  have hfg : ∀ᵐ z ∂ρ, F z ≤ G z := by
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable he] with z hz
    have hs : (b (g z.2) - c z.2)^2 ≤ ε^2 :=
      sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2
    dsimp only [F, G]
    nlinarith only [hs, sq_nonneg (a z.1 - b (g z.2) - (b (g z.2) - c z.2))]
  have hF : Integrable F ρ := by
    have hm : Measurable F :=
      (((measurable_of_countable a).comp measurable_fst).sub
        (hc.comp measurable_snd)).pow_const (2 : ℕ)
    apply hG.mono' hm.aestronglyMeasurable
    filter_upwards [hfg] with z hz
    have hn : 0 ≤ F z := sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact hz
  refine ⟨hF, (integral_mono_ae hF hG hfg).trans_eq ?_⟩
  dsimp only [G]
  rw [integral_add h₁ h₂, integral_const_mul, hcost, integral_const, measureReal_univ_eq_one,
      one_smul]

#print axioms Project04.Formal.posteriorMSE_bound

/-- The first marginal and the approximation guarantee hold for the same
coupling, independently of the choice of the three score functions. -/
theorem posteriorMSE (hg : ∀ j, MeasurableSet {ω | g ω = j}) (hu : IsKernel U)
    (hl : ∀ x j, ρ.real {z | z.1 = x ∧ g z.2 = j} = p x * U x j) :
    (∀ x, ρ.real {z | z.1 = x} = p x) ∧
    ∀ (a : X → ℝ) (b : J → ℝ) (c : Ω → ℝ) (ε : ℝ), Measurable c →
      (∀ᵐ ω ∂(ρ.map Prod.snd), |b (g ω) - c ω| ≤ ε) →
      (∫ z, (a z.1 - c z.2)^2 ∂ρ) ≤ 2 * postCost U p a b + 2 * ε^2 := by
  exact ⟨posteriorMSE_marginal hg hu hl,
    fun a b c ε hc he => (posteriorMSE_bound hg hl a b c ε hc he).2⟩

#print axioms Project04.Formal.posteriorMSE

end Project04.Formal

end PosteriorMSE

section BayesCoupling

/-!
A common finite target report.
The report uses a single measurable partition.
Reverse decisions are retained exactly, even if they differ by state.
-/

open MeasureTheory

namespace Project04.Formal

variable {I X Ω : Type} [Fintype X] [MeasurableSpace Ω]
variable {P : I → X → ℝ} {Q : I → Measure Ω} [∀ i, IsProbabilityMeasure (Q i)] {η : ℝ}

/-- All states share one forward kernel to any fixed finite target report. -/
theorem bayesCoupling_forward [Fintype I] {J : Type} [Fintype J] [Nonempty J]
    (h : BayesComparison P Q η) (g : Ω → J) (hg : ∀ j, MeasurableSet {ω | g ω = j}) :
    ∃ K : X → J → ℝ, IsKernel K ∧
      ∀ i, postSim K (P i) (fun j => (Q i).real {ω | g ω = j}) η := by
  apply bayesRandomize P (fun i j => (Q i).real {ω | g ω = j})
  intro w f hw hf
  obtain ⟨K, hK, hbound⟩ := bayesComparison_forward h (fun i => i) w f hw hf g hg
  refine ⟨K, hK, hbound.trans ?_⟩
  apply le_of_eq
  refine Finset.sum_congr rfl ?_
  intro i _
  exact congrArg (fun x : ℝ => w i * (x + η)) (posteriorCells_risk (Q i) hg (f i))

#print axioms Project04.Formal.bayesCoupling_forward

/-- If a reverse decision factors through the report, cell risks equal
its original risks, with no discretization charge. -/
theorem bayesCoupling_reverse {J : Type} [Fintype J]
    (hp : ∀ i, IsLaw (P i)) (i0 i : I)
    (g : Ω → J) (hg : ∀ j, MeasurableSet {ω | g ω = j})
    (F : Ω → X) (b : J → X) (hb : ∀ ω, b (g ω) = F ω)
    (hr : (∫ ω, (binaryPost (P i0) (P i) (F ω)) ^ 2 ∂(Q i0)) +
      (∫ ω, (1 - binaryPost (P i0) (P i) (F ω)) ^ 2 ∂(Q i)) ≤
        postLoss (P i0) (P i) (binaryPost (P i0) (P i)) + 2 * η) :
    ∃ c : J → ℝ, IsTest c ∧
      postLoss (fun j => (Q i0).real {ω | g ω = j}) (fun j => (Q i).real {ω | g ω = j}) c ≤
        postLoss (P i0) (P i) (binaryPost (P i0) (P i)) + 2 * η := by
  let c := fun j => binaryPost (P i0) (P i) (b j)
  refine ⟨c, fun j => (binaryPost_balance (hp i0).1 (hp i).1 (b j)).2, ?_⟩
  rw [postLoss, ← posteriorCells_risk (Q i0) hg (fun j => (0 - c j) ^ 2),
    ← posteriorCells_risk (Q i) hg (fun j => (1 - c j) ^ 2)]
  simpa only [c, hb, zero_sub, neg_sq] using hr

#print axioms Project04.Formal.bayesCoupling_reverse

/-- A single finite partition controls all requested oscillations, and
a single corrected kernel couples the reference law to its cell law.
The 5η bound concerns the posterior of the cell experiment. -/
theorem bayesCoupling {I X Ω : Type} [Fintype I] [Fintype X] [Nonempty X]
    [MeasurableSpace Ω] {P : I → X → ℝ} {Q : I → Measure Ω}
    [∀ i, IsProbabilityMeasure (Q i)] {η : ℝ}
    (h : BayesComparison P Q η) (hp : ∀ i, IsLaw (P i)) (i0 : I) (he : 0 < η)
    (a : I → Ω → ℝ) (ha : ∀ i, Measurable (a i)) (hb : ∀ i, IsTest (a i)) :
    ∃ (J : Type) (tj : Fintype J) (_ : Nonempty J) (g : Ω → J) (U : X → J → ℝ),
      (∀ j, MeasurableSet {ω | g ω = j}) ∧
      (∀ i ω ω', g ω = g ω' → |a i ω - a i ω'| ≤ η) ∧
      @IsKernel X J tj U ∧
      push U (P i0) = (fun j => (Q i0).real {ω | g ω = j}) ∧
      ∀ i, @postCost X J (inferInstance : Fintype X) tj U (P i0) (binaryPost (P i0) (P i))
        (binaryPost (fun j => (Q i0).real {ω | g ω = j})
          (fun j => (Q i).real {ω | g ω = j})) ≤ 5 * η := by
  choose F hF hr using bayesComparison_reverse h hp i0
  obtain ⟨J, tj, nj, g, b, hg, hfac, hosc⟩ := posteriorGrid F a hF ha hb he
  letI : Fintype J := tj
  letI : Nonempty J := nj
  let R : I → J → ℝ := fun i j => (Q i).real {ω | g ω = j}
  have hR : ∀ i, IsLaw (R i) := fun i => posteriorCells_law (Q i) hg
  obtain ⟨K, hK, hs⟩ := bayesCoupling_forward h g hg
  obtain ⟨U, hu, hpush, hcost⟩ :=
    posteriorFinite P R i0 hp hR K hK hs
      (fun i => bayesCoupling_reverse hp i0 i g hg (F i) (b i) (hfac i) (hr i))
  exact ⟨J, tj, nj, g, U, hg, hosc, hu, hpush, hcost⟩

#print axioms Project04.Formal.bayesCoupling

end Project04.Formal

end BayesCoupling

section BayesPosterior

/-! A single coupling of the reference laws on the original
observation spaces works for every alternative in a finite comparison. -/

open MeasureTheory

namespace Project04.Formal

/-- Positive reference mass is needed only on the cell of a sampled point.
Zero-mass cells do not require a choice of conditional law. -/
theorem bayesPosterior_cell {J Ω : Type} [Fintype J] [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω → ℝ} (hy : Measurable Y)
    (hd : ∀ s, MeasurableSet s → ν.real s = ∫ ω in s, Real.exp (Y ω) ∂μ)
    {g : Ω → J} (hg : ∀ j, MeasurableSet {ω | g ω = j}) {η : ℝ}
    (ha : ∀ ω ω', g ω = g ω' → |postLogistic (Y ω) - postLogistic (Y ω')| ≤ η) :
    ∀ᵐ ω ∂μ, |binaryPost (fun j => μ.real {w | g w = j})
      (fun j => ν.real {w | g w = j}) (g ω) - postLogistic (Y ω)| ≤ η :=
  (posteriorCells_pos μ hg).mono fun ω hw =>
    posteriorBin (μ := μ) (ν := ν) Y hy hd g hg ha ω hw

#print axioms Project04.Formal.bayesPosterior_cell

/-- The partition and the lifted measure are chosen before the alternative.
The finite posterior cost is at most 5η. The last step bounds the true
posterior cost by twice that cost plus twice the squared mesh. -/
theorem bayesPosterior {I X Ω : Type} [Fintype I] [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Ω]
    {P : I → X → ℝ} {Q : I → Measure Ω} [∀ i, IsProbabilityMeasure (Q i)] {η : ℝ}
    (h : BayesComparison P Q η) (hp : ∀ i, IsLaw (P i)) (i0 : I) (he : 0 < η)
    {Y : Ω → I → ℝ} (hy : ∀ i, Measurable (fun ω => Y ω i))
    (hd : ∀ i s, MeasurableSet s → (Q i).real s = ∫ ω in s, Real.exp (Y ω i) ∂(Q i0)) :
    ∃ ρ : Measure (X × Ω), IsProbabilityMeasure ρ ∧ ρ.map Prod.snd = Q i0 ∧
      (∀ x, ρ.real {z | z.1 = x} = P i0 x) ∧
      ∀ i, (∫ z, (binaryPost (P i0) (P i) z.1 - postLogistic (Y z.2 i)) ^ 2 ∂ρ) ≤
        10 * η + 2 * η ^ 2 := by
  let a := fun i ω => postLogistic (Y ω i)
  have hf : Continuous postLogistic := continuous_iff_continuousAt.mpr
    (fun x => (postLogistic_deriv x).continuousAt)
  have ha : ∀ i, Measurable (a i) := fun i => hf.measurable.comp (hy i)
  have hb : ∀ i, IsTest (a i) := fun i ω => postLogistic_bounds (Y ω i)
  obtain ⟨J, tj, _, g, U, hg, hosc, hu, hpush, hcost⟩ :=
    bayesCoupling h hp i0 he a ha hb
  letI : Fintype J := tj
  obtain ⟨ρ, hρ, hsnd, hcell⟩ := posteriorLift (μ := Q i0) g hg (hp i0) hu hpush
  letI : IsProbabilityMeasure ρ := hρ
  obtain ⟨hmarg, hmse⟩ := posteriorMSE (ρ := ρ) hg hu hcell
  refine ⟨ρ, hρ, hsnd, hmarg, ?_⟩
  intro i
  let q := fun (k : I) (j : J) => (Q k).real {ω | g ω = j}
  let b := binaryPost (q i0) (q i)
  have hbin : ∀ᵐ ω ∂(ρ.map Prod.snd), |b (g ω) - a i ω| ≤ η := by
    rw [hsnd]
    exact bayesPosterior_cell (μ := Q i0) (ν := Q i) (Y := fun ω => Y ω i)
      (hy i) (hd i) hg (hosc i)
  have hc : postCost U (P i0) (binaryPost (P i0) (P i)) b ≤ 5 * η := hcost i
  refine (hmse (binaryPost (P i0) (P i)) b (a i) η (ha i) hbin).trans ?_
  linarith only [hc]

#print axioms Project04.Formal.bayesPosterior

end Project04.Formal

end BayesPosterior
