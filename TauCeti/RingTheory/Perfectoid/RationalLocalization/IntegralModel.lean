/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import TauCeti.RingTheory.Huber.LocalizationTopology.Plus
import TauCeti.RingTheory.Huber.RingOfDefinition

/-!
# An almost integral model inside a completed rational localization

Let `S = A[1/s]` have exponential characteristic `p > 1` and the localization topology
for `T/s` and a pair of definition satisfying the denominator condition. For a subring
`A⁺` of `A`, take the closure in the completion of the image of the relative perfect
closure of `A⁺[T/s]` in `S`.

* `closure_perfectClosure_adjoin_plus_subset_completedPlusSubring`: this closure lies
  in the plus ring of the localization.
* `mul_mem_closure_perfectClosure_adjoin_plus`: if `A⁺` contains the image of the ideal
  of definition, this closure contains every power-bounded element multiplied by any
  topologically nilpotent element of the completion.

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
  (p : ℕ) [ExpChar S p]

/-- The closure of the relative perfect closure of `A⁺[T/s]` lies in the plus ring. -/
theorem closure_perfectClosure_adjoin_plus_subset_completedPlusSubring :
    letI := P.locUniformSpace T s S hden
    letI := P.isUniformAddGroup_locUniformSpace T s S hden
    letI := P.isTopologicalRing_locUniformSpace T s S hden
    closure (((↑) : S → Completion S) '' (Subalgebra.perfectClosure
      ↥(Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S))) S p : Set S)) ⊆
      (P.completedPlusSubring Aplus T s S hden : Set (Completion S)) := by
  let _ := P.locUniformSpace T s S hden
  have _ := P.isUniformAddGroup_locUniformSpace T s S hden
  have _ := P.isTopologicalRing_locUniformSpace T s S hden
  rw [P.coe_completedPlusSubring]
  apply closure_mono
  apply Set.image_mono
  intro x hx
  obtain ⟨n, a, ha⟩ := Subalgebra.mem_perfectClosure_iff.mp hx
  refine IsIntegral.of_pow (pow_pos (expChar_pos S p) n) ?_
  rw [← ha]
  exact isIntegral_algebraMap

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
  let _ := P.locUniformSpace T s S hden
  have _ := P.isUniformAddGroup_locUniformSpace T s S hden
  have _ := P.isTopologicalRing_locUniformSpace T s S hden
  have _ := P.isHuberRing_completion_locTopology T s S hden
  intro a x ha hx
  rw [mul_comm, mem_closure_iff]
  intro U hU hmem
  obtain ⟨y, hyU, hy⟩ := Completion.denseRange_coe.exists_mem_open
    (hU.inter isOpen_setOf_isTopologicallyNilpotent) ⟨_, hmem, hx.isTopologicallyNilpotent_mul ha⟩
  have hyS : IsTopologicallyNilpotent y := by
    apply (Completion.isUniformInducing_coe S).isInducing.tendsto_nhds_iff.mpr
    simpa only [IsTopologicallyNilpotent, Function.comp_def, ← Completion.coeRingHom_apply,
      map_pow, map_zero, Set.mem_ofPred_eq] using
      (hy : IsTopologicallyNilpotent (y : Completion S))
  have ho := P.isOpen_adjoin_plus_toSubring Aplus hIplus T s S hden
  rw [← P.locUniformSpace_toTopologicalSpace T s S hden] at ho
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hyS (ho.mem_nhds (Subring.zero_mem _)))
  exact ⟨_, hyU, y, Subalgebra.mem_perfectClosure_iff.mpr
    ⟨n, ⟨_, hn _ (Nat.lt_pow_self hp).le⟩, rfl⟩, rfl⟩

end TauCeti.Huber.PairOfDefinition
