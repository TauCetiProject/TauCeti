/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair.Uniform
public import TauCeti.Topology.ContinuousMap.Algebra

/-!
# Huber pairs of continuous functions

For a compact Hausdorff space `X` and a uniform Tate pair `(A, A⁺)`, `Pair.continuousMap` gives the
pair on `C(X, A)` whose integral elements take values in `A⁺`. The compact-open topology
is the topology of uniform convergence on a compact source. In particular this construction
applies to the powers of the profinite group of a completed torsor tower.

* `IsBounded.continuousMap` and `IsUniform.continuousMap` do not require compactness.
* `IsTateRing.continuousMap` uses compactness to get an open bounded subring. It does not
  require uniformity.
* `Pair.mem_continuousMap_plus` tests membership in the plus ring pointwise.

## References

* P. Scholze, *Étale cohomology of diamonds*, proof of Lemma 15.6.
-/

public section

open Set Filter Topology
open scoped Pointwise

namespace TauCeti.Huber

variable {X : Type*} [TopologicalSpace X]

/-- Continuous maps taking values in a bounded set form a bounded set in the compact-open
topology. It suffices to control the values on the compact set in a basic neighbourhood. -/
theorem IsBounded.continuousMap {M : Type*} [MonoidWithZero M] [TopologicalSpace M]
    [ContinuousMul M] {S : Set M} (hS : IsBounded S) :
    IsBounded {f : C(X, M) | ∀ x, f x ∈ S} := by
  have hb := (𝓝 (0 : M)).basis_sets.nhds_continuousMapConst (X := X)
  rw [isBounded_iff] at hS ⊢
  intro U hU
  obtain ⟨⟨K, V⟩, ⟨hK, hV⟩, hsub⟩ := hb.mem_iff.mp hU
  obtain ⟨W, hW, hmul⟩ := hS V hV
  refine ⟨_, hb.mem_of_mem (i := (K, W)) ⟨hK, hW⟩, ?_⟩
  rintro _ ⟨g, hg, f, hf, rfl⟩
  exact hsub fun x hx ↦ hmul (Set.mul_mem_mul (hg hx) (hf x))

/-- The continuous maps into a uniform topological semiring form a uniform semiring.
Evaluation preserves power-boundedness since it has a continuous section by constants. -/
instance IsUniform.continuousMap {R : Type*} [Semiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] [IsUniform R] : IsUniform C(X, R) := by
  refine ⟨(IsUniform.isBounded_setOf_isPowerBounded (A := R)).continuousMap.subset ?_⟩
  intro f hf x
  refine IsPowerBounded.map (ContinuousMap.continuous_evalRingHom x).continuousAt ?_ hf
  intro V hV
  have hc : Continuous (ContinuousMap.constRingHom X R) := ContinuousMap.continuous_constRingHom
  refine mem_of_superset (hc.continuousAt.preimage_mem_nhds (by simpa using hV)) ?_
  exact fun a ha ↦ ⟨ContinuousMap.constRingHom X R a, ha, by simp⟩

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- For a compact source, functions taking values in an open subring form an open subring. -/
theorem isOpen_continuousMap_subring [CompactSpace X] {S : Subring A} (hS : IsOpen (S : Set A)) :
    IsOpen ((⨅ x : X, S.comap (FunLike.evalRingHom C(X, A) x) : Subring C(X, A)) :
      Set C(X, A)) := by
  convert ContinuousMap.isOpen_setOfPred_range_subset (X := X) hS using 1
  ext f
  simp only [SetLike.mem_coe, Subring.mem_iInf, Subring.mem_comap, Set.mem_ofPred_eq,
    Set.range_subset_iff]
  rfl

/-- Continuous maps from a compact Hausdorff space to a Tate ring form a Tate ring. -/
instance IsTateRing.continuousMap [CompactSpace X] [T2Space X] [IsTateRing A] :
    IsTateRing C(X, A) := by
  obtain ⟨⟨S, ho, hb⟩, a, ha⟩ := isTateRing_iff_exists_isOpen_isBounded.mp ‹IsTateRing A›
  refine IsTateRing.of_isOpen_isBounded _ (isOpen_continuousMap_subring ho) ?_
    (IsPseudoUniformizer.map (ContinuousMap.continuous_constRingHom (X := X)) ha)
  exact hb.continuousMap.subset fun _ hf ↦ Subring.mem_iInf.mp hf

/-- The Huber pair of continuous maps from a compact Hausdorff space to a uniform Tate pair. -/
def Pair.continuousMap [IsTateRing A] [IsUniform A] (P : Pair A) (X : Type*)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] : Pair C(X, A) where
  plus := ⨅ x : X, P.plus.comap (FunLike.evalRingHom C(X, A) x)
  isRingOfIntegralElements := by
    refine ⟨isOpen_continuousMap_subring P.isRingOfIntegralElements.isOpen,
      Subring.isIntegrallyClosedIn_iff.mpr ?_, ?_⟩
    · intro f hf
      refine Subring.mem_iInf.mpr fun x ↦ ?_
      let ev := FunLike.evalRingHom C(X, A) x
      exact Subring.isIntegrallyClosedIn_iff.mp P.isRingOfIntegralElements.isIntegrallyClosedIn
        (hf.map_of_comp_eq (ev.restrict _ P.plus fun _ hy ↦ Subring.mem_iInf.mp hy x) ev rfl)
    · let S : Subring C(X, A) := ⨅ x : X, P.plus.comap (FunLike.evalRingHom C(X, A) x)
      have hs : IsBounded (S : Set C(X, A)) :=
        P.isRingOfIntegralElements.isBounded.continuousMap.subset fun _ hf ↦ Subring.mem_iInf.mp hf
      exact fun _ hf ↦ mem_powerBoundedSubring.mpr (hs.isPowerBounded_of_mem hf)

/-- Membership in the ring of integral elements is pointwise. -/
@[simp]
theorem Pair.mem_continuousMap_plus [CompactSpace X] [T2Space X] [IsTateRing A] [IsUniform A]
    (P : Pair A) {f : C(X, A)} : f ∈ (P.continuousMap X).plus ↔ ∀ x, f x ∈ P.plus :=
  Subring.mem_iInf

end TauCeti.Huber
