import Project04.Formal.ProductContiguity
import Project04.Formal.WalshModel

/-! Conditions on the actual Walsh laws. The row and
dimension sequences need not stabilize, and the event can change with n. -/

namespace Project04.Formal

open Filter
open scoped Topology

variable {n : ℕ}

/-- The all-false row provides a single reference law for the entire cube. -/
theorem walshConditions_near (r : ℕ) (hn : 0 < n) (i : Fin (2 ^ r)) :
    productContiguityNear n (walshModelMass r n (walshFamilyFirst r))
      (walshModelMass r n i) := by
  intro j
  exact walshModel_near r hn i j

#print axioms Project04.Formal.walshConditions_near

/-- All product laws are normalized. Their null events coincide with those
of the product of the uniform reference, even for 1 ≤ n < 4. -/
theorem walshConditions_reference (r : ℕ) (hn : 0 < n) (i : Fin (2 ^ r)) :
    IsLaw (productContiguityPath n (walshModelMass r n i)) ∧
    ∀ E : Finset (Fin n → Fin (2 ^ r)),
      productContiguityEvent (walshModelMass r n i) E = 0 ↔
        productContiguityEvent (walshModelMass r n (walshFamilyFirst r)) E = 0 := by
  refine ⟨productContiguity_law n (walshModel_law r hn i), fun E => ?_⟩
  exact (productContiguity_null (walshModel_positive r hn i) E).trans
    (productContiguity_null (walshModel_positive r hn (walshFamilyFirst r)) E).symm

#print axioms Project04.Formal.walshConditions_reference

/-- A dimension-free comparison, for all ordered-sample events at once. -/
theorem walshConditions_event (r : ℕ) (hn : 4 ≤ n) (i k : Fin (2 ^ r))
    (E : Finset (Fin n → Fin (2 ^ r))) :
    (productContiguityEvent (walshModelMass r n i) E) ^ 2 ≤
      Real.exp 8 * productContiguityEvent (walshModelMass r n k) E := by
  have hp : 0 < n := lt_of_lt_of_le (by decide : 0 < 4) hn
  exact productContiguity_event hn (walshModel_law r hp (walshFamilyFirst r))
    (walshModel_positive r hp (walshFamilyFirst r))
    (walshModel_law r hp i) (walshModel_law r hp k)
    (walshConditions_near r hp i) (walshConditions_near r hp k) E

#print axioms Project04.Formal.walshConditions_event

/-- Condition (C) for an arbitrary pair of parameter sequences on a triangular array. -/
theorem walshConditions_mutual (r : ℕ → ℕ)
    (i k : ∀ n, Fin (2 ^ r n)) (E : ∀ n, Finset (Fin n → Fin (2 ^ r n))) :
    Tendsto (fun n => productContiguityEvent (walshModelMass (r n) n (i n)) (E n))
      atTop (𝓝 0) ↔
    Tendsto (fun n => productContiguityEvent (walshModelMass (r n) n (k n)) (E n))
      atTop (𝓝 0) := by
  refine productContiguity_mutual (α := fun n => Fin (2 ^ r n))
    (fun n => walshModelMass (r n) n (walshFamilyFirst (r n)))
    (fun n => walshModelMass (r n) n (i n))
    (fun n => walshModelMass (r n) n (k n)) ?_ E
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact ⟨walshModel_law (r n) hn (walshFamilyFirst (r n)),
    walshModel_positive (r n) hn (walshFamilyFirst (r n)),
    walshModel_law (r n) hn (i n), walshModel_law (r n) hn (k n),
    walshConditions_near (r n) hn (i n), walshConditions_near (r n) hn (k n)⟩

#print axioms Project04.Formal.walshConditions_mutual

/-- Transfer along any diverging sequence of sample sizes. Multiple trials at
the same size may choose different dimensions, rows and events. -/
theorem walshConditions_transfer {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (r : ℕ → ℕ) (i k : ∀ t, Fin (2 ^ r t))
    (E : ∀ t, Finset (Fin (N t) → Fin (2 ^ r t)))
    (hk : Tendsto (fun t => productContiguityEvent
      (walshModelMass (r t) (N t) (k t)) (E t)) atTop (𝓝 0)) :
    Tendsto (fun t => productContiguityEvent
      (walshModelMass (r t) (N t) (i t)) (E t)) atTop (𝓝 0) := by
  refine productContiguity_transfer ?_ hk
  filter_upwards [hN.eventually (eventually_ge_atTop 4)] with t ht
  have hp : 0 < N t := lt_of_lt_of_le (by decide : 0 < 4) ht
  exact ⟨Finset.sum_nonneg fun x _ => (walshConditions_reference (r t) hp (i t)).1.1 x,
    walshConditions_event (r t) ht (i t) (k t) (E t)⟩

#print axioms Project04.Formal.walshConditions_transfer

theorem walshConditions_subsequence {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (r : ℕ → ℕ) (i k : ∀ t, Fin (2 ^ r t))
    (E : ∀ t, Finset (Fin (N t) → Fin (2 ^ r t))) :
    Tendsto (fun t => productContiguityEvent
      (walshModelMass (r t) (N t) (i t)) (E t)) atTop (𝓝 0) ↔
    Tendsto (fun t => productContiguityEvent
      (walshModelMass (r t) (N t) (k t)) (E t)) atTop (𝓝 0) :=
  ⟨walshConditions_transfer hN r k i E, walshConditions_transfer hN r i k E⟩

#print axioms Project04.Formal.walshConditions_subsequence

/-- Conditions (B), (C) and (L), including the common dominating reference.
For (L) the entire truncated second moment is eventually zero uniformly in the row. -/
theorem walshConditions_bcl (r : ℕ → ℕ) :
    (∀ n : ℕ, 0 < n → ∀ i k : Fin (2 ^ r n),
      (n : ℝ) * (∑ j, (Real.sqrt (walshModelMass (r n) n i j) -
        Real.sqrt (walshModelMass (r n) n k j)) ^ 2) ≤ 4) ∧
    (∀ n : ℕ, 0 < n → ∀ i : Fin (2 ^ r n),
      IsLaw (productContiguityPath n (walshModelMass (r n) n i)) ∧
      ∀ E : Finset (Fin n → Fin (2 ^ r n)),
        productContiguityEvent (walshModelMass (r n) n i) E = 0 ↔
        productContiguityEvent (walshModelMass (r n) n (walshFamilyFirst (r n))) E = 0) ∧
    (∀ (i k : ∀ n, Fin (2 ^ r n)) (E : ∀ n, Finset (Fin n → Fin (2 ^ r n))),
      Tendsto (fun n => productContiguityEvent (walshModelMass (r n) n (i n)) (E n))
        atTop (𝓝 0) ↔
      Tendsto (fun n => productContiguityEvent (walshModelMass (r n) n (k n)) (E n))
        atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ i : Fin (2 ^ r n),
      (∑ j, (if ε * Real.sqrt (n : ℝ) < |walshModelScore (r n) i j|
        then walshModelScore (r n) i j ^ 2 else 0) / ((2 ^ r n : ℕ) : ℝ)) = 0) := by
  refine ⟨fun n hn => walshModel_hellinger (r n) hn,
    fun n hn => walshConditions_reference (r n) hn, walshConditions_mutual r, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := walshModel_lindeberg hε
  exact ⟨N, fun n hn => hN n hn (r n)⟩

#print axioms Project04.Formal.walshConditions_bcl

end Project04.Formal
