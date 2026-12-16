import Project04.Formal.WalshFamily
import Project04.Formal.WalshObstruction
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Independence.Basic

/-! The inverse coordinates of the score Gaussian have variance
1 - 1/m. We also construct the score law on a finite Gaussian product. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Project04.Formal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A centered Gaussian with identity covariance on the nonconstant
characters and a null first coordinate, specified by all linear forms. -/
def WalshJointLaw (r : ℕ) (μ : Measure Ω) (Z : Ω → Fin (2 ^ r) → ℝ) : Prop :=
  ∀ a : Fin (2 ^ r) → ℝ, μ.map (fun ω => ∑ i, a i * Z ω i) =
    gaussianReal 0 (∑ i, (if i = walshFamilyFirst r then 0 else a i) ^ 2).toNNReal

#print axioms Project04.Formal.WalshJointLaw

/-- Exactly the marginal field in WalshObstructionData at m = 2^r.
No assertion of independence between transformed coordinates is needed. -/
theorem walshMarginal_law {r : ℕ} {Z : Ω → Fin (2 ^ r) → ℝ}
    (hZ : WalshJointLaw r μ Z) (j : Fin (2 ^ r)) :
    μ.map (fun ω => walshInverse (walshFamily r) (Z ω) j) =
      gaussianReal 0 (1 - 1 / ((2 ^ r : ℕ) : ℝ)).toNNReal := by
  have h := hZ (fun i => walshFamily r i j)
  rw [walshFamily_drop] at h
  simpa only [walshInverse, one_div] using h

#print axioms Project04.Formal.walshMarginal_law

/-- Identify a centered Gaussian from its everywhere finite positive mgf.
Positivity rules out a default value on a nonintegrable exponential. -/
theorem walshMarginal_mgf [IsProbabilityMeasure μ] {Y : Ω → ℝ} {v : ℝ≥0}
    (hm : Measurable Y) (h : ∀ t : ℝ, mgf Y μ t = Real.exp ((v : ℝ) * t ^ 2 / 2)) :
    μ.map Y = gaussianReal 0 v := by
  have heq : mgf Y μ = mgf id (gaussianReal 0 v) := by
    funext t
    have hmap : (gaussianReal 0 v).map id = gaussianReal 0 v := Measure.map_id
    rw [h, mgf_gaussianReal hmap, zero_mul, zero_add]
  have hdom : integrableExpSet Y μ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    change Integrable (fun ω => Real.exp (t * Y ω)) μ
    by_contra hn
    exact (Real.exp_pos _).ne' ((h t).symm.trans (mgf_undef hn))
  have hc : complexMGF Y μ = complexMGF id (gaussianReal 0 v) := by
    funext z
    apply eqOn_complexMGF_of_mgf heq
    simp [hdom]
  exact (Measure.ext_of_complexMGF_eq hm.aemeasurable aemeasurable_id hc).trans Measure.map_id

#print axioms Project04.Formal.walshMarginal_mgf

/-- Independent standard normals give the expected law of any finite linear form. -/
theorem walshMarginal_sum [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {U : ι → Ω → ℝ} (hm : ∀ i, Measurable (U i)) (hi : iIndepFun U μ)
    (hl : ∀ i, μ.map (U i) = gaussianReal 0 1) (a : ι → ℝ) :
    μ.map (fun ω => ∑ i, a i * U i ω) =
      gaussianReal 0 (∑ i, a i ^ 2).toNNReal := by
  let W := fun i ω => a i * U i ω
  have hw : ∀ i, Measurable (W i) := fun i => (hm i).const_mul (a i)
  have hwi : iIndepFun W μ :=
    hi.comp (γ := fun _ => ℝ) (fun i x => a i * x) (fun i => measurable_id'.const_mul (a i))
  refine walshMarginal_mgf (Finset.measurable_sum Finset.univ (f := W) fun i _ => hw i) ?_
  intro t
  have hsum : (fun ω => ∑ i, a i * U i ω) = ∑ i, W i := by
    funext ω
    rw [Finset.sum_apply]
  rw [hsum, hwi.mgf_sum hw Finset.univ, Real.coe_toNNReal _ (Finset.sum_nonneg
    (fun i _ => sq_nonneg (a i))), div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  change mgf (a i • U i) μ t = _
  rw [mgf_smul_left, mgf_gaussianReal (hl i), zero_mul, zero_add, NNReal.coe_one, one_mul,
    mul_pow, div_eq_mul_inv]

#print axioms Project04.Formal.walshMarginal_sum

/-- Set the constant score to zero and leave the other coordinates independent. -/
theorem walshMarginal_zeroFirst {r : ℕ} [IsProbabilityMeasure μ]
    {U : Fin (2 ^ r) → Ω → ℝ} (hm : ∀ i, Measurable (U i))
    (hi : iIndepFun U μ) (hl : ∀ i, μ.map (U i) = gaussianReal 0 1) :
    WalshJointLaw r μ (fun ω i => if i = walshFamilyFirst r then 0 else U i ω) := by
  intro a
  have h := walshMarginal_sum hm hi hl
    (fun i => if i = walshFamilyFirst r then 0 else a i)
  simpa only [ite_mul, mul_ite, zero_mul, mul_zero] using h

#print axioms Project04.Formal.walshMarginal_zeroFirst

/-- Each coordinate under a finite product of standard Gaussians is standard. -/
theorem walshMarginal_eval {ι : Type*} [Fintype ι] (j : ι) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).map (fun x : ι → ℝ => x j) =
      gaussianReal 0 1 := by
  classical
  ext s hs
  let T : ι → Set ℝ := fun i => if i = j then s else Set.univ
  have hp : (fun x : ι → ℝ => x j) ⁻¹' s = Set.univ.pi T := by
    ext x
    change x j ∈ s ↔ ∀ i ∈ (Set.univ : Set ι), x i ∈ T i
    constructor
    · intro h i _
      by_cases he : i = j
      · subst i
        simpa only [T, if_pos rfl] using h
      · simp only [T, if_neg he, Set.mem_univ]
    · intro h
      simpa only [T, if_pos rfl] using h j (Set.mem_univ _)
  rw [Measure.map_apply (measurable_pi_apply j) hs, hp, Measure.pi_pi,
    Finset.prod_eq_single_of_mem j (Finset.mem_univ j)]
  · simp only [T, if_pos rfl]
  · intro i _ hij
    simp only [T, if_neg hij, measure_univ]

#print axioms Project04.Formal.walshMarginal_eval

/-- A concrete probability space realizing the score law. -/
theorem walshMarginal_product (r : ℕ) :
    WalshJointLaw r (Measure.pi (fun _ : Fin (2 ^ r) => gaussianReal 0 1))
      (fun x i => if i = walshFamilyFirst r then 0 else x i) := by
  let ν := Measure.pi (fun _ : Fin (2 ^ r) => gaussianReal 0 1)
  let U := fun i : Fin (2 ^ r) => fun x : Fin (2 ^ r) → ℝ => x i
  have hm : ∀ i, Measurable (U i) := fun i => measurable_pi_apply i
  have hl : ∀ i, ν.map (U i) = gaussianReal 0 1 := fun i => walshMarginal_eval i
  have hi : iIndepFun U ν := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (μ := ν) (f := U)
      (fun i => (hm i).aemeasurable)).mpr
    change ν.map id = Measure.pi (fun i => ν.map (U i))
    rw [Measure.map_id]
    exact congrArg (fun p : Fin (2 ^ r) → Measure ℝ => Measure.pi p) (funext hl).symm
  exact walshMarginal_zeroFirst hm hi hl

#print axioms Project04.Formal.walshMarginal_product

/-- Inverse Gaussian marginal in the explicit product model, also for r = 0. -/
theorem walshMarginal_product_law (r : ℕ) (j : Fin (2 ^ r)) :
    (Measure.pi (fun _ : Fin (2 ^ r) => gaussianReal 0 1)).map
      (fun x => walshInverse (walshFamily r)
        (fun i => if i = walshFamilyFirst r then 0 else x i) j) =
      gaussianReal 0 (1 - 1 / ((2 ^ r : ℕ) : ℝ)).toNNReal :=
  walshMarginal_law (walshMarginal_product r) j

#print axioms Project04.Formal.walshMarginal_product_law

/-- Assemble the deterministic cube geometry, the counts and the score law
without assuming any marginal theorem about the inverse transform. -/
noncomputable def walshMarginal_data {r n : ℕ}
    {Z : Ω → Fin (2 ^ r) → ℝ} (hZ : WalshJointLaw r μ Z)
    (N : Ω → Fin (2 ^ r) → ℕ)
    (hN : ∀ j, AEMeasurable (fun ω => (N ω j : ℝ)) μ)
    (ht : ∀ᵐ ω ∂μ, (∑ j, (N ω j : ℝ)) = (n : ℝ)) :
    WalshObstructionData (2 ^ r) n μ where
  A := walshFamily r
  rows := walshFamily_rows r
  cols := walshFamily_cols r
  r := walshFamilyFirst r
  c := (Real.sqrt ((2 ^ r : ℕ) : ℝ))⁻¹
  row := walshFamily_first r
  nz := inv_ne_zero (Real.sqrt_pos.mpr (walshFamily_pos r)).ne'
  N := N
  counts := hN
  total := ht
  Z := Z
  marginal := walshMarginal_law hZ

#print axioms Project04.Formal.walshMarginal_data

/-- On the diagonal the score error stays uniformly positive in the original
coordinates for every coupling satisfying the stated count and Gaussian laws. -/
theorem walshMarginal_diagonal {r : ℕ} [IsProbabilityMeasure μ]
    (hr : 2 ≤ (2 ^ r : ℕ)) {Z : Ω → Fin (2 ^ r) → ℝ} (hZ : WalshJointLaw r μ Z)
    (N : Ω → Fin (2 ^ r) → ℕ)
    (hN : ∀ j, AEMeasurable (fun ω => (N ω j : ℝ)) μ)
    (ht : ∀ᵐ ω ∂μ, (∑ j, (N ω j : ℝ)) = ((2 ^ r : ℕ) : ℝ)) :
    0 < (gaussianReal 0 1).real (Set.Iic (-4)) ∧
    (gaussianReal 0 1).real (Set.Iic (-4)) ≤
      ∫ ω, (∑ i, (walshEmpirical (walshFamily r) (walshFamilyFirst r) (N ω) 1 i
        - Z ω i) ^ 2) / ((2 ^ r : ℕ) : ℝ) ∂μ := by
  have h := walshObstruction_diagonal (walshMarginal_data (n := 2 ^ r) hZ N hN ht) hr
  simpa only [walshObstructionCost, walshMarginal_data, div_self (walshFamily_pos r).ne'] using h

#print axioms Project04.Formal.walshMarginal_diagonal

end Project04.Formal
