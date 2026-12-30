/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Plus
public import TauCeti.RingTheory.IntegralClosure.PRootClosure
import TauCeti.RingTheory.Huber.RingOfDefinition

/-!
# An almost integral model inside a completed rational localization

Let `S = A[1/s]` carry the localization topology for `T/s` and a pair of definition
satisfying the denominator condition. For a subring `A⁺` of `A`, consider the closure in
the completion of the image of the `p`-root closure of `A⁺[T/s]` in `S`.

* `closure_pRootClosure_adjoin_plus_subset_completedPlusSubring`: for `p > 0`, this
  closure lies in the plus ring of the localization.
* `mul_mem_closure_pRootClosure_adjoin_plus`: for `p > 1`, if `A⁺` contains the image of
  the ideal of definition, this closure contains the product of every topologically
  nilpotent element and every power-bounded element of the completion.

When `S` has exponential characteristic `p`, the corresponding bounds for the relative
perfect closure are `closure_perfectClosure_adjoin_plus_subset_completedPlusSubring` and
`mul_mem_closure_perfectClosure_adjoin_plus` under the same hypotheses.

## References

* P. Scholze, *Perfectoid spaces*, proof of Lemma 6.4(i).
* B. Bhatt, *Lecture notes for a class on perfectoid spaces*, Lemma 9.2.3.
-/

public section

open Filter Topology UniformSpace TauCeti.Localization

namespace TauCeti.Huber.PairOfDefinition

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P : PairOfDefinition A) (Aplus : Subring A) (T : Finset A) (s : A) (S : Type*)
  [CommRing S] [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
  (p : ℕ)

/-- For `p > 0`, the closure of the `p`-root closure of `A⁺[T/s]` lies in the plus ring. -/
theorem closure_pRootClosure_adjoin_plus_subset_completedPlusSubring (hp : 0 < p) :
    letI := P.locUniformSpace T s S hden
    letI := P.isUniformAddGroup_locUniformSpace T s S hden
    letI := P.isTopologicalRing_locUniformSpace T s S hden
    closure (((↑) : S → Completion S) '' (pRootClosure p
      ↥(Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S))) S : Set S)) ⊆
      (P.completedPlusSubring Aplus T s S hden : Set (Completion S)) := by
  let _ := P.locUniformSpace T s S hden
  have _ := P.isUniformAddGroup_locUniformSpace T s S hden
  have _ := P.isTopologicalRing_locUniformSpace T s S hden
  rw [P.coe_completedPlusSubring]
  apply closure_mono
  apply Set.image_mono
  exact pRootClosure_le_integralClosure hp

/-- If `p > 1` and `A⁺` contains the image of the ideal of definition, multiplication by
a topologically nilpotent element sends power-bounded elements of the completion into the
closure of the `p`-root closure of `A⁺[T/s]`. -/
theorem mul_mem_closure_pRootClosure_adjoin_plus (hp : 1 < p)
    (hIplus : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ Aplus) :
    letI := P.locUniformSpace T s S hden
    letI := P.isUniformAddGroup_locUniformSpace T s S hden
    letI := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ {a x : Completion S}, IsTopologicallyNilpotent a → IsPowerBounded x →
      a * x ∈ closure (((↑) : S → Completion S) '' (pRootClosure p
        ↥(Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S))) S : Set S)) := by
  let _ := P.locUniformSpace T s S hden
  have _ := P.isUniformAddGroup_locUniformSpace T s S hden
  have _ := P.isTopologicalRing_locUniformSpace T s S hden
  have _ := P.isHuberRing_completion_locTopology T s S hden
  intro a x ha hx
  rw [mul_comm]
  refine closure_mono (Set.image_mono ?_)
    (Completion.denseRange_coe.subset_closure_image_preimage_of_isOpen
      isOpen_setOf_isTopologicallyNilpotent (hx.isTopologicallyNilpotent_mul ha))
  intro y hy
  have hyS := (Topology.IsInducing.isTopologicallyNilpotent_map_iff
    (φ := Completion.coeRingHom) (Completion.isUniformInducing_coe S).isInducing
    (a := y)).mp hy
  have ho := P.isOpen_adjoin_plus_toSubring Aplus hIplus T s S hden
  rw [← P.locUniformSpace_toTopologicalSpace T s S hden] at ho
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hyS (ho.mem_nhds (Subring.zero_mem _)))
  exact mem_pRootClosure_of_pow_pow_mem (n := n) ⟨⟨_, hn _ (Nat.lt_pow_self hp).le⟩, rfl⟩

variable [ExpChar S p]

/-- The closure of the relative perfect closure of `A⁺[T/s]` lies in the plus ring. -/
theorem closure_perfectClosure_adjoin_plus_subset_completedPlusSubring :
    letI := P.locUniformSpace T s S hden
    letI := P.isUniformAddGroup_locUniformSpace T s S hden
    letI := P.isTopologicalRing_locUniformSpace T s S hden
    closure (((↑) : S → Completion S) '' (Subalgebra.perfectClosure
      ↥(Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S))) S p : Set S)) ⊆
      (P.completedPlusSubring Aplus T s S hden : Set (Completion S)) := by
  simpa only [pRootClosure_eq_perfectClosure] using
    P.closure_pRootClosure_adjoin_plus_subset_completedPlusSubring Aplus T s S hden p
      (expChar_pos S p)

/-- If `p > 1` and `A⁺` contains the image of the ideal of definition, multiplication by
a topologically nilpotent element sends power-bounded elements of the completion into the
closure of the relative perfect closure of `A⁺[T/s]`. -/
theorem mul_mem_closure_perfectClosure_adjoin_plus (hp : 1 < p)
    (hIplus : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ Aplus) :
    letI := P.locUniformSpace T s S hden
    letI := P.isUniformAddGroup_locUniformSpace T s S hden
    letI := P.isTopologicalRing_locUniformSpace T s S hden
    ∀ {a x : Completion S}, IsTopologicallyNilpotent a → IsPowerBounded x →
      a * x ∈ closure (((↑) : S → Completion S) '' (Subalgebra.perfectClosure
        ↥(Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S))) S p : Set S)) := by
  intro a x ha hx
  simpa only [pRootClosure_eq_perfectClosure] using
    P.mul_mem_closure_pRootClosure_adjoin_plus Aplus T s S hden p hp hIplus ha hx

end TauCeti.Huber.PairOfDefinition
