import Project04.Formal.LeCamNegative
import Project04.Formal.WalshEnvelope
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Project04.Formal.FiniteDecisions
import Project04.Formal.PosteriorPartition

section GaussianVariance

/-! Gaussian second moments for a change of reference law. All variance
parameters share the same strictly positive scale, including the case v = 0. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Project04.Formal

/-- The single constant needed when comparing Gaussian variance parameters. -/
noncomputable def gaussianVarianceScale : ℝ :=
  ∫ x, x ^ 2 ∂gaussianReal 0 1

#print axioms Project04.Formal.gaussianVarianceScale

/-- The standard left tail contributes a positive amount to the second moment. -/
theorem gaussianVarianceScale_pos : 0 < gaussianVarianceScale := by
  have hm : (gaussianReal 0 1).map (fun x : ℝ => x) = gaussianReal 0 1 :=
    by rw [Measure.map_id']
  have hi : Integrable (fun x : ℝ => (0 - x) ^ 2) (gaussianReal 0 1) := by
    simpa only [zero_sub, neg_sq] using walshAnyScalar_integrable hm
  have hb := walshAnyScalar_large (X := fun _ : ℝ => 0)
    (ae_of_all _ fun _ => by norm_num) hm (by norm_num) hi
  simpa only [gaussianVarianceScale, zero_sub, neg_sq] using
    (gaussianTail_pos (-4)).trans_le hb

#print axioms Project04.Formal.gaussianVarianceScale_pos

/-- Push forward the standard normal by multiplication, without dividing
by the standard deviation. Thus the formula includes the point mass. -/
theorem gaussianVariance_centered (v : ℝ≥0) :
    (∫ x, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) * gaussianVarianceScale := by
  let σ := Real.sqrt (v : ℝ)
  have hs : σ ^ 2 = (v : ℝ) := Real.sq_sqrt v.property
  have hn : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = v := NNReal.eq hs
  have hm : (gaussianReal 0 1).map (fun x : ℝ => σ * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, hn, mul_one]
  have hi : (∫ x, x ^ 2 ∂(gaussianReal 0 1).map (fun x : ℝ => σ * x)) =
      ∫ x, (σ * x) ^ 2 ∂gaussianReal 0 1 :=
    integral_map (f := fun x : ℝ => x ^ 2) (measurable_id'.const_mul σ).aemeasurable
      (measurable_id'.pow_const (2 : ℕ)).aestronglyMeasurable
  rw [hm] at hi
  simp only [mul_pow, hs, integral_const_mul] at hi
  exact hi

#print axioms Project04.Formal.gaussianVariance_centered

/-- Centering at the specified mean and then scaling recovers a common
factor times the variance parameter, on an arbitrary probability space. -/
theorem gaussianVariance {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hx : Measurable X) (hz : μ.map X = gaussianReal m v) :
    Integrable (fun ω => (X ω - m) ^ 2) μ ∧
      (∫ ω, (X ω - m) ^ 2 ∂μ) = (v : ℝ) * gaussianVarianceScale := by
  have hm : μ.map (fun ω => X ω - m) = gaussianReal 0 v := by
    simp only [sub_eq_add_neg]
    change μ.map ((fun x : ℝ => x + -m) ∘ X) = _
    rw [← Measure.map_map (measurable_id'.add_const (-m)) hx, hz,
      gaussianReal_map_add_const, add_neg_cancel]
  have hi : (∫ x, x ^ 2 ∂μ.map (fun ω => X ω - m)) =
      ∫ ω, (X ω - m) ^ 2 ∂μ :=
    integral_map (f := fun x : ℝ => x ^ 2) (hx.sub_const m).aemeasurable
      (measurable_id'.pow_const (2 : ℕ)).aestronglyMeasurable
  rw [hm, gaussianVariance_centered] at hi
  exact ⟨walshAnyScalar_integrable hm, hi.symm⟩

#print axioms Project04.Formal.gaussianVariance

end Project04.Formal

end GaussianVariance

section GaussianQuadratic

/-! The log moment generating function after a change of
Gaussian reference is a quadratic with the original variance coefficient. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Project04.Formal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A B : Ω → ℝ}

/-- Interpolate centered squares at 0 and 1. Only the common, positive
variance scale is canceled, so all Gaussian variances may vanish. -/
theorem gaussianQuadratic_variance {a b t : ℝ} {va vb v₁ vt : ℝ≥0}
    (ha : Measurable A) (hb : Measurable B)
    (hA : μ.map A = gaussianReal a va) (hB : μ.map B = gaussianReal b vb)
    (h₁ : μ.map (fun ω => A ω + B ω) = gaussianReal (a + b) v₁)
    (ht : μ.map (fun ω => A ω + t * B ω) = gaussianReal (a + t * b) vt) :
    (vt : ℝ) = (1 - t) * (va : ℝ) + t * (v₁ : ℝ) + (t ^ 2 - t) * (vb : ℝ) := by
  obtain ⟨ia, ea⟩ := gaussianVariance ha hA
  obtain ⟨ib, eb⟩ := gaussianVariance hb hB
  obtain ⟨i₁, e₁⟩ := gaussianVariance (ha.add hb) h₁
  have et := (gaussianVariance (ha.add (hb.const_mul t)) ht).2
  have he : (fun ω => (A ω + t * B ω - (a + t * b)) ^ 2) =
      (fun ω => (1 - t) * (A ω - a) ^ 2 + t * (A ω + B ω - (a + b)) ^ 2 +
        (t ^ 2 - t) * (B ω - b) ^ 2) := by
    funext ω
    ring
  rw [he, integral_add ((ia.const_mul (1 - t)).add'' (i₁.const_mul t))
    (ib.const_mul (t ^ 2 - t)), integral_add (ia.const_mul (1 - t)) (i₁.const_mul t)] at et
  simp only [integral_const_mul, ea, e₁, eb] at et
  apply mul_right_cancel₀ gaussianVarianceScale_pos.ne'
  rw [← et]
  ring

#print axioms Project04.Formal.gaussianQuadratic_variance

/-- Exponential tilting by A changes only the linear coefficient of
the log moment generating function of B. -/
theorem gaussianQuadratic (ha : Measurable A) (hb : Measurable B)
    (h0 : (∫ ω, Real.exp (A ω) ∂μ) = 1)
    (hB : ∃ (m : ℝ) (v : ℝ≥0), μ.map B = gaussianReal m v)
    (h : ∀ t : ℝ, ∃ (m : ℝ) (v : ℝ≥0),
      μ.map (fun ω => A ω + t * B ω) = gaussianReal m v) :
    ∃ (m : ℝ) (v : ℝ≥0), ∀ t : ℝ,
      (∫ ω, Real.exp (A ω + t * B ω) ∂μ) = Real.exp (m * t + (v : ℝ) * t ^ 2 / 2) := by
  obtain ⟨a, va, hA'⟩ := h 0
  have hA : μ.map A = gaussianReal a va := by
    simpa only [zero_mul, add_zero] using hA'
  obtain ⟨b, vb, hB'⟩ := hB
  have hs (t : ℝ) : ∃ vt : ℝ≥0,
      μ.map (fun ω => A ω + t * B ω) = gaussianReal (a + t * b) vt := by
    obtain ⟨c, vt, ht⟩ := h t
    have hm := gaussianOverlap_mean (ha.add (hb.const_mul t)) ht
    rw [integral_add (gaussianOverlap_integrable hA)
      ((gaussianOverlap_integrable hB').const_mul t), integral_const_mul,
      gaussianOverlap_mean ha hA, gaussianOverlap_mean hb hB'] at hm
    exact ⟨vt, by rw [hm, ht]⟩
  obtain ⟨v₁, h₁'⟩ := hs 1
  have h₁ : μ.map (fun ω => A ω + B ω) = gaussianReal (a + b) v₁ := by
    simpa only [one_mul] using h₁'
  refine ⟨b + ((v₁ : ℝ) - (va : ℝ) - (vb : ℝ)) / 2, vb, fun t => ?_⟩
  obtain ⟨vt, ht⟩ := hs t
  have hv := gaussianQuadratic_variance ha hb hA hB' h₁ ht
  have he := mgf_gaussianReal ht 1
  simp only [mgf, one_mul, mul_one, one_pow] at he
  rw [he, gaussianDensity_drift hA h0, hv]
  congr 1
  ring

#print axioms Project04.Formal.gaussianQuadratic

end Project04.Formal

end GaussianQuadratic

section GaussianIdentify

/-! Identifying a real projection after changing the Gaussian reference state.
The real mgf here is finite everywhere. Its complex extension is consequently
identified on the whole plane, including the imaginary axis. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Project04.Formal

/-- Real mgfs determine the two laws when they agree and the first is
strictly positive on all of ℝ. Positivity excludes the convention for a
nonintegrable exponential, whose Mathlib integral would be zero. -/
theorem gaussianIdentify_eq_map {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Λ} [IsFiniteMeasure ν]
    {Y : Ω → ℝ} {X : Λ → ℝ} (hy : Measurable Y) (hx : Measurable X)
    (hp : ∀ t : ℝ, 0 < mgf Y μ t) (he : mgf Y μ = mgf X ν) :
    μ.map Y = ν.map X := by
  have hd : integrableExpSet Y μ = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    exact mgf_pos_iff.mp (hp t)
  have hc : complexMGF Y μ = complexMGF X ν := by
    funext z
    have hz : z.re ∈ interior (integrableExpSet Y μ) := by
      rw [hd, interior_univ]
      exact Set.mem_univ _
    exact (eqOn_complexMGF_of_mgf he) hz
  exact Measure.ext_of_complexMGF_eq hy.aemeasurable hx.aemeasurable hc

#print axioms Project04.Formal.gaussianIdentify_eq_map

/-- A quadratic log mgf identifies the Gaussian law, including zero variance. -/
theorem gaussianIdentify {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hy : Measurable Y)
    (he : ∀ t : ℝ, (∫ ω, Real.exp (t * Y ω) ∂μ) =
      Real.exp (m * t + (v : ℝ) * t ^ 2 / 2)) :
    μ.map Y = gaussianReal m v := by
  have hg : (gaussianReal m v).map id = gaussianReal m v := Measure.map_id
  have hm : mgf Y μ = mgf id (gaussianReal m v) := by
    funext t
    exact (he t).trans (mgf_gaussianReal hg t).symm
  have hp (t : ℝ) : 0 < mgf Y μ t := by
    rw [hm, mgf_gaussianReal hg t]
    exact Real.exp_pos _
  exact (gaussianIdentify_eq_map hy measurable_id hp hm).trans hg

#print axioms Project04.Formal.gaussianIdentify

end Project04.Formal

end GaussianIdentify

section GaussianTilt

/-! Exponential change of reference on an arbitrary measurable
space. The extended integral identity retains the infinite case. -/

open MeasureTheory
open scoped ENNReal

namespace Project04.Formal

/-- Normalization on the whole space rules out a nonintegrable density.
The event probabilities then identify the original measure exactly. -/
theorem gaussianTilt_measure {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure ν] {A : Ω → ℝ}
    (hd : ∀ s, MeasurableSet s → ν.real s = ∫ ω in s, Real.exp (A ω) ∂μ) :
    ν = μ.withDensity (fun ω => ENNReal.ofReal (Real.exp (A ω))) := by
  have hi : Integrable (fun ω => Real.exp (A ω)) μ := by
    by_contra hn
    have hu := hd Set.univ MeasurableSet.univ
    rw [measureReal_univ_eq_one, setIntegral_univ, integral_undef hn] at hu
    exact one_ne_zero hu
  ext s hs
  calc
    ν s = ENNReal.ofReal (ν.real s) := (ENNReal.ofReal_toReal (measure_ne_top ν s)).symm
    _ = ∫⁻ ω in s, ENNReal.ofReal (Real.exp (A ω)) ∂μ := by
      rw [hd s hs]
      exact ofReal_integral_eq_lintegral_ofReal hi.integrableOn
        (ae_of_all _ fun ω => (Real.exp_pos (A ω)).le)
    _ = _ := (withDensity_apply _ hs).symm

#print axioms Project04.Formal.gaussianTilt_measure

/-- The two exponential set integrals agree in the extended nonnegative
reals, including when the moment diverges. -/
theorem gaussianTilt_lintegral {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure ν] {A : Ω → ℝ} (ha : Measurable A)
    (hd : ∀ s, MeasurableSet s → ν.real s = ∫ ω in s, Real.exp (A ω) ∂μ)
    {B : Ω → ℝ} (hb : Measurable B) (s : Set Ω) (hs : MeasurableSet s) :
    (∫⁻ ω in s, ENNReal.ofReal (Real.exp (B ω)) ∂ν) =
      ∫⁻ ω in s, ENNReal.ofReal (Real.exp (A ω + B ω)) ∂μ := by
  have hA : Measurable (fun ω => Real.exp (A ω)) := Real.continuous_exp.measurable.comp ha
  have hB : Measurable (fun ω => Real.exp (B ω)) := Real.continuous_exp.measurable.comp hb
  rw [gaussianTilt_measure hd,
    setLIntegral_withDensity_eq_setLIntegral_mul μ hA.ennreal_ofReal hB.ennreal_ofReal hs]
  refine lintegral_congr_ae (ae_of_all _ fun ω => ?_)
  change ENNReal.ofReal (Real.exp (A ω)) * ENNReal.ofReal (Real.exp (B ω)) =
    ENNReal.ofReal (Real.exp (A ω + B ω))
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

#print axioms Project04.Formal.gaussianTilt_lintegral

/-- Moving from the law with log density A to its reference adds A to
the exponent. No moment assumption is needed for the Bochner convention. -/
theorem gaussianTilt {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Ω → ℝ} (ha : Measurable A)
    (hd : ∀ s, MeasurableSet s → ν.real s = ∫ ω in s, Real.exp (A ω) ∂μ)
    {B : Ω → ℝ} (hb : Measurable B) (s : Set Ω) (hs : MeasurableSet s) :
    (∫ ω in s, Real.exp (B ω) ∂ν) = ∫ ω in s, Real.exp (A ω + B ω) ∂μ := by
  have hB : Measurable (fun ω => Real.exp (B ω)) := Real.continuous_exp.measurable.comp hb
  have hAB : Measurable (fun ω => Real.exp (A ω + B ω)) :=
    Real.continuous_exp.measurable.comp (ha.add hb)
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω => Real.exp (B ω))
      (ae_of_all _ fun ω => (Real.exp_pos (B ω)).le) hB.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (f := fun ω => Real.exp (A ω + B ω))
      (ae_of_all _ fun ω => (Real.exp_pos (A ω + B ω)).le) hAB.aestronglyMeasurable,
    gaussianTilt_lintegral ha hd hb s hs]

#print axioms Project04.Formal.gaussianTilt

/-- Given two log densities at the old reference, their difference
is the log density at the new reference. -/
theorem gaussianTilt_rebase {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A Y : Ω → ℝ} (ha : Measurable A)
    (hd : ∀ s, MeasurableSet s → ν.real s = ∫ ω in s, Real.exp (A ω) ∂μ)
    (hy : Measurable Y) (s : Set Ω) (hs : MeasurableSet s) :
    (∫ ω in s, Real.exp (Y ω - A ω) ∂ν) = ∫ ω in s, Real.exp (Y ω) ∂μ := by
  simpa only [← add_sub_assoc, add_sub_cancel_left] using gaussianTilt ha hd (hy.sub ha) s hs

#print axioms Project04.Formal.gaussianTilt_rebase

end Project04.Formal

end GaussianTilt

section GaussianRebase

/-! Changing the reference law of a finite Gaussian experiment. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Project04.Formal

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {Y : Ω → I → ℝ}

/-- In the original law, the old reference coordinate and every projection
of the new log ratios are jointly Gaussian, possibly degenerate. -/
theorem gaussianRebase_linear {μ : Measure Ω} (hy : GaussianRatios μ Y)
    (k : I) (a : I → ℝ) (c t : ℝ) :
    ∃ (m : ℝ) (v : ℝ≥0),
      μ.map (fun ω => c * Y ω k + t * ∑ i, a i * (Y ω i - Y ω k)) = gaussianReal m v := by
  classical
  let d := c - t * ∑ i, a i
  let b : I → ℝ := fun i => t * a i + (if i = k then d else 0)
  obtain ⟨m, v, hv⟩ := hy.2 b
  have heq : (fun ω => ∑ i, b i * Y ω i) =
      (fun ω => c * Y ω k + t * ∑ i, a i * (Y ω i - Y ω k)) := by
    funext ω
    have hsum : (∑ i, a i * (Y ω i - Y ω k)) =
        (∑ i, a i * Y ω i) - (∑ i, a i) * Y ω k := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    have hδ : (∑ i, (if i = k then d else 0) * Y ω i) = d * Y ω k := by
      simp [ite_mul]
    calc
      (∑ i, b i * Y ω i) = ∑ i, (t * (a i * Y ω i) +
          (if i = k then d else 0) * Y ω i) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        unfold b
        rw [add_mul, mul_assoc t]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hδ, hsum]
        unfold d
        ring
  rw [heq] at hv
  exact ⟨m, v, hv⟩

#print axioms Project04.Formal.gaussianRebase_linear

/-- Under the law with density exp A, the projection B is Gaussian.
Normalization follows from the mass of the new law. -/
theorem gaussianRebase_tilt {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A B : Ω → ℝ} (ha : Measurable A)
    (hd : ∀ s, MeasurableSet s → ν.real s = ∫ ω in s, Real.exp (A ω) ∂μ)
    (hb : Measurable B)
    (hB : ∃ (m : ℝ) (v : ℝ≥0), μ.map B = gaussianReal m v)
    (h : ∀ t : ℝ, ∃ (m : ℝ) (v : ℝ≥0),
      μ.map (fun ω => A ω + t * B ω) = gaussianReal m v) :
    ∃ (m : ℝ) (v : ℝ≥0), ν.map B = gaussianReal m v := by
  have h0 := hd Set.univ MeasurableSet.univ
  rw [measureReal_univ_eq_one, setIntegral_univ] at h0
  obtain ⟨m, v, hmg⟩ := gaussianQuadratic ha hb h0.symm hB h
  refine ⟨m, v, gaussianIdentify hb ?_⟩
  intro t
  have he := gaussianTilt ha hd (hb.const_mul t) Set.univ MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at he
  exact he.trans (hmg t)

#print axioms Project04.Formal.gaussianRebase_tilt

/-- Subtracting coordinate k realizes the new log densities simultaneously
and preserves joint Gaussianity under the new reference law Q k. -/
theorem gaussianRebase_at {Q : I → Measure Ω} [∀ i, IsProbabilityMeasure (Q i)] {j : I}
    (hy : GaussianRatios (Q j) Y)
    (hd : ∀ i s, MeasurableSet s → (Q i).real s = ∫ ω in s, Real.exp (Y ω i) ∂(Q j))
    (k : I) :
    GaussianRatios (Q k) (fun ω i => Y ω i - Y ω k) ∧
      ∀ i s, MeasurableSet s →
        (Q i).real s = ∫ ω in s, Real.exp (Y ω i - Y ω k) ∂(Q k) := by
  have hz (i : I) : Measurable (fun ω => Y ω i - Y ω k) := (hy.1 i).sub (hy.1 k)
  refine ⟨⟨hz, ?_⟩, ?_⟩
  · intro a
    have hb : Measurable (fun ω => ∑ i, a i * (Y ω i - Y ω k)) :=
      Finset.measurable_sum Finset.univ (f := fun i ω => a i * (Y ω i - Y ω k))
        (fun i _ => measurable_const.mul (hz i))
    apply gaussianRebase_tilt (hy.1 k) (hd k) hb
    · simpa only [zero_mul, one_mul, zero_add] using gaussianRebase_linear hy k a 0 1
    · intro t
      simpa only [one_mul] using gaussianRebase_linear hy k a 1 t
  · intro i s hs
    have ht := gaussianTilt (hy.1 k) (hd k) (hz i) s hs
    have he (ω : Ω) : Y ω k + (Y ω i - Y ω k) = Y ω i := by ring
    simp only [he] at ht
    exact (hd i s hs).trans ht.symm

#print axioms Project04.Formal.gaussianRebase_at

/-- Any member of the Gaussian experiment can serve as its reference. -/
theorem gaussianRebase {Q : I → Measure Ω} [∀ i, IsProbabilityMeasure (Q i)] {j : I}
    (hy : GaussianRatios (Q j) Y)
    (hd : ∀ i s, MeasurableSet s → (Q i).real s = ∫ ω in s, Real.exp (Y ω i) ∂(Q j))
    (k : I) :
    ∃ Z : Ω → I → ℝ, GaussianRatios (Q k) Z ∧
      ∀ i s, MeasurableSet s → (Q i).real s = ∫ ω in s, Real.exp (Z ω i) ∂(Q k) :=
  ⟨fun ω i => Y ω i - Y ω k, gaussianRebase_at hy hd k⟩

#print axioms Project04.Formal.gaussianRebase

end Project04.Formal

end GaussianRebase

section BayesMerge

/-! Convert a finite prior list, possibly with repeated states, to a prior
on the actual state space and one loss function per state. The construction
is independent of the experiment and of the decision rule. -/

open MeasureTheory

namespace Project04.Formal

variable {I X Ω D A : Type} [Fintype I] [Fintype X] [Fintype D] [Fintype A]
  [MeasurableSpace Ω]

/-- Average the losses within each state fibre. The identity is simultaneous
for all arrays of action masses, including rows with zero prior mass. -/
theorem bayesMerge_rows (θ : D → I) (w : D → ℝ) (f : D → A → ℝ)
    (hw : IsLaw w) (hf : ∀ d, IsTest (f d)) :
    ∃ (p : I → ℝ) (L : I → A → ℝ), IsLaw p ∧ (∀ i, IsTest (L i)) ∧
      ∀ R : I → A → ℝ, (∑ d, w d * risk (R (θ d)) (f d)) =
        ∑ i, p i * risk (R i) (L i) := by
  classical
  let v : I → D → ℝ := fun i d => if θ d = i then w d else 0
  let p : I → ℝ := fun i => ∑ d, v i d
  have hv (i : I) (d : D) : 0 ≤ v i d := by
    unfold v
    split
    · exact hw.1 d
    · exact le_rfl
  have hp : IsLaw p := by
    refine ⟨fun i => Finset.sum_nonneg (fun d _ => hv i d), ?_⟩
    change (∑ i, ∑ d, v i d) = 1
    rw [Finset.sum_comm]
    simpa [v] using hw.2
  have hav (i : I) := bayesAverage (v i) f (hv i) hf
  choose L hL he using hav
  refine ⟨p, L, hp, hL, ?_⟩
  intro R
  calc
    _ = ∑ d, ∑ i, v i d * risk (R i) (f d) := by
      simp [v, ite_mul]
    _ = ∑ i, ∑ d, v i d * risk (R i) (f d) := Finset.sum_comm
    _ = ∑ i, p i * risk (R i) (L i) :=
      Finset.sum_congr rfl fun i _ => (he i (R i)).symm

#print axioms Project04.Formal.bayesMerge_rows

/-- The same prior and losses preserve both attainable risk sets. -/
theorem bayesMerge (P : I → X → ℝ) (Q : I → Measure Ω) [∀ i, IsProbabilityMeasure (Q i)]
    (θ : D → I) (w : D → ℝ) (f : D → A → ℝ)
    (hw : IsLaw w) (hf : ∀ d, IsTest (f d)) :
    ∃ (p : I → ℝ) (L : I → A → ℝ), IsLaw p ∧ (∀ i, IsTest (L i)) ∧
      bayesRiskSource P θ w f = bayesRiskSource P id p L ∧
      bayesRiskTarget Q θ w f = bayesRiskTarget Q id p L := by
  obtain ⟨p, L, hp, hL, he⟩ := bayesMerge_rows θ w f hw hf
  have hs (r : X → A) :
      (∑ d, w d * risk (P (θ d)) (fun x => f d (r x))) =
      ∑ i, p i * risk (P i) (fun x => L i (r x)) := by
    obtain ⟨K, _, hk⟩ := bayesComparison_kernel r
    simpa only [hk] using he (fun i => push K (P i))
  have ht (g : Ω → A) (hg : ∀ a, MeasurableSet {ω | g ω = a}) :
      (∑ d, w d * (∫ ω, f d (g ω) ∂(Q (θ d)))) =
      ∑ i, p i * (∫ ω, L i (g ω) ∂(Q i)) := by
    have hcell (i : I) (u : A → ℝ) := posteriorCells_risk (Q i) hg u
    simp only [hcell]
    exact he (fun i a => (Q i).real {ω | g ω = a})
  refine ⟨p, L, hp, hL, ?_, ?_⟩
  · ext s
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r, (hs r).symm.trans hr⟩
    · rintro ⟨r, hr⟩
      exact ⟨r, (hs r).trans hr⟩
  · ext s
    constructor
    · rintro ⟨g, hg, hr⟩
      exact ⟨g, hg, (ht g hg).symm.trans hr⟩
    · rintro ⟨g, hg, hr⟩
      exact ⟨g, hg, (ht g hg).trans hr⟩

#print axioms Project04.Formal.bayesMerge

end Project04.Formal

end BayesMerge

section BayesGain

/-!
Finite parameter priors in the strong distance of Le Cam (1985), p. 228.
Identical labels in a finite list can be combined before
passing from a loss to the complementary payoff.
-/

open MeasureTheory

namespace Project04.Formal

/-- The same operation converts a unit-range payoff to a loss and back. -/
theorem bayesGain_complement {I A : Type} {f : I → A → ℝ} (hf : ∀ i, IsTest (f i)) :
    ∀ i, IsTest (fun a => 1 - f i a) := by
  intro i a
  exact ⟨sub_nonneg.mpr (hf i a).2, sub_le_self _ (hf i a).1⟩

#print axioms Project04.Formal.bayesGain_complement

theorem bayesGain_gap (u v : ℝ) : |(1 - u) - (1 - v)| = |u - v| := by
  rw [show (1 - u) - (1 - v) = -(u - v) by ring, abs_neg]

#print axioms Project04.Formal.bayesGain_gap

variable {I X Ω : Type} [Fintype I] [Fintype X] [MeasurableSpace Ω]

/-- The prior lives on the parameter set itself. The two optimal gains
are one minus the infima of the complementary losses. -/
def bayesGainValues (P : I → X → ℝ) (Q : I → Measure Ω) : Set ℝ :=
  {r | r = 0 ∨ ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A)
    (p : I → ℝ) (f : I → A → ℝ),
    IsLaw p ∧ (∀ i, IsTest (f i)) ∧
      r = |(1 - sInf (bayesRiskSource P id p (fun i a => 1 - f i a))) -
        (1 - sInf (bayesRiskTarget Q id p (fun i a => 1 - f i a)))|}

#print axioms Project04.Formal.bayesGainValues

noncomputable def bayesGainDistance (P : I → X → ℝ) (Q : I → Measure Ω) : ℝ :=
  sSup (bayesGainValues P Q)

#print axioms Project04.Formal.bayesGainDistance

/-- Equality holds before taking suprema. The backwards inclusion merges
all repeated copies of each parameter in the same way for both experiments. -/
theorem bayesGainValues_eq (P : I → X → ℝ) (Q : I → Measure Ω)
    [∀ i, IsProbabilityMeasure (Q i)] :
    bayesGainValues P Q = bayesDistanceValues P Q := by
  ext r
  constructor
  · rintro (hz | ⟨A, ta, na, p, f, hp, hf, hr⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨I, A, inferInstance, ta, na, id, p, (fun i a => 1 - f i a),
        hp, bayesGain_complement hf, hr.trans (bayesGain_gap _ _)⟩
  · rintro (hz | ⟨D, A, td, ta, na, θ, w, f, data⟩)
    · exact Or.inl hz
    · letI : Fintype D := td
      letI : Fintype A := ta
      rcases data with ⟨hw, hf, hr⟩
      obtain ⟨p, L, hp, hL, hs, ht⟩ := bayesMerge P Q θ w f hw hf
      rw [hs, ht] at hr
      refine Or.inr ⟨A, ta, na, p, (fun i a => 1 - L i a), hp, bayesGain_complement hL, ?_⟩
      simpa only [bayesGain_gap, sub_sub_cancel] using hr

#print axioms Project04.Formal.bayesGainValues_eq

theorem bayesGainDistance_eq (P : I → X → ℝ) (Q : I → Measure Ω)
    [∀ i, IsProbabilityMeasure (Q i)] :
    bayesGainDistance P Q = bayesDistance P Q := by
  unfold bayesGainDistance bayesDistance
  rw [bayesGainValues_eq P Q]

#print axioms Project04.Formal.bayesGainDistance_eq

/-- A strict margin above the payoff distance gives actual decision rules. -/
theorem bayesGainDistance_comparison {P : I → X → ℝ} {Q : I → Measure Ω}
    [∀ i, IsProbabilityMeasure (Q i)] {η : ℝ}
    (hp : ∀ i, IsLaw (P i)) (he : bayesGainDistance P Q < η) :
    BayesComparison P Q η := by
  rw [bayesGainDistance_eq P Q] at he
  exact bayesDistance_comparison hp he

#print axioms Project04.Formal.bayesGainDistance_comparison

end Project04.Formal

end BayesGain

section StrongComparison

open MeasureTheory Filter
open scoped Topology

namespace Project04.Formal

/-- Strong distance counterexample with a free Gaussian reference state.
No score approximation, coupling, exponential moment bound or variance
bound is among the assumptions on the target. -/
theorem leCamStrong :
    ∃ R : ℕ → ℕ, LeCamBCL R ∧
      (∀ n : ℕ, 0 < n → ∀ i j : Fin (2 ^ R n),
        Real.sqrt (walshModelMass (R n) n i j /
          walshModelMass (R n) n (walshFamilyFirst (R n)) j) = walshModelRoot (R n) n i j) ∧
      ∀ (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
        (Q : ∀ n, Fin (2 ^ R n) → Measure (Ω n)) [∀ n i, IsProbabilityMeasure (Q n i)],
        (∀ n, 0 < n → ∃ (j : Fin (2 ^ R n)) (Y : Ω n → Fin (2 ^ R n) → ℝ),
          GaussianRatios (Q n j) Y ∧ ∀ i s, MeasurableSet s →
            (Q n i).real s = ∫ ω in s, Real.exp (Y ω i) ∂(Q n j)) →
        ¬ Tendsto (fun n => bayesGainDistance
          (fun i => productContiguityPath n (walshModelMass (R n) n i)) (Q n)) atTop (𝓝 0) := by
  obtain ⟨R, hbcl, hn⟩ := leCamCounterexample
  refine ⟨R, hbcl, fun n h => walshModel_density (R n) h, ?_⟩
  intro Ω _ Q _ hg
  have hb (n : ℕ) : ∃ Z : Ω n → Fin (2 ^ R n) → ℝ,
      0 < n → GaussianRatios (Q n (walshFamilyFirst (R n))) Z ∧
      ∀ i s, MeasurableSet s →
        (Q n i).real s = ∫ ω in s, Real.exp (Z ω i) ∂(Q n (walshFamilyFirst (R n))) := by
    by_cases h : 0 < n
    · obtain ⟨j, Y, hy, hd⟩ := hg n h
      obtain ⟨Z, hz, he⟩ := gaussianRebase (Q := Q n) (j := j) hy hd (walshFamilyFirst (R n))
      exact ⟨Z, fun _ => ⟨hz, he⟩⟩
    · exact ⟨fun _ _ => 0, fun h' => (h h').elim⟩
  choose Z hz using hb
  simpa only [bayesGainDistance_eq] using
    hn Ω Q Z (fun n h => (hz n h).1) (fun n h => (hz n h).2)

#print axioms Project04.Formal.leCamStrong

end Project04.Formal

end StrongComparison
