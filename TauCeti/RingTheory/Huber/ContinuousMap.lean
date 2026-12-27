/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair
public import TauCeti.RingTheory.Huber.Uniform
public import TauCeti.Topology.ContinuousMap.Algebra
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Huber pairs of continuous functions

For a compact Hausdorff space `X` and a Tate pair `(A, A⁺)`, `Pair.continuousMap` gives the
pair on `C(X, A)` whose integral elements take values in `A⁺`. The compact-open topology
is the topology of uniform convergence on a compact source. In particular this construction
applies to the powers of the profinite group of a completed torsor tower.

* `IsBounded.continuousMap` and `IsUniform.continuousMap` do not require compactness.
* `IsTateRing.continuousMap` uses compactness to get an open bounded subring. It does not
  require uniformity.
* `IsPowerBounded.continuousMap_apply` evaluates a power-bounded map on any source.
* `isPowerBounded_continuousMap_iff` gives the converse for compact sources and Huber rings.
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
topology, for any topological space `X`. -/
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

/-- Evaluation preserves power-boundedness on any topological space. -/
theorem IsPowerBounded.continuousMap_apply {R : Type*} [Semiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] {f : C(X, R)} (hf : IsPowerBounded f) (x : X) :
    IsPowerBounded (f x) := by
  -- Evaluation has a continuous section by constants.
  refine IsPowerBounded.map (ContinuousMap.continuous_evalRingHom x).continuousAt ?_ hf
  intro V hV
  have hc : Continuous (ContinuousMap.constRingHom X R) := ContinuousMap.continuous_constRingHom
  refine mem_of_superset (hc.continuousAt.preimage_mem_nhds (by simpa using hV)) ?_
  exact fun a ha ↦ ⟨ContinuousMap.constRingHom X R a, ha, by simp⟩

/-- The continuous maps into a uniform topological semiring form a uniform semiring.
Here uniform means the power-bounded elements form a bounded set. The source is arbitrary. -/
instance IsUniform.continuousMap {R : Type*} [Semiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] [IsUniform R] : IsUniform C(X, R) := by
  refine ⟨(IsUniform.isBounded_setOf_isPowerBounded (A := R)).continuousMap.subset ?_⟩
  exact fun _ hf x ↦ IsPowerBounded.continuousMap_apply hf x

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- Continuous maps from a compact Hausdorff space to a Tate ring form a Tate ring. -/
instance IsTateRing.continuousMap [CompactSpace X] [T2Space X] [IsTateRing A] :
    IsTateRing C(X, A) := by
  obtain ⟨⟨S, ho, hb⟩, a, ha⟩ := isTateRing_iff_exists_isOpen_isBounded.mp ‹IsTateRing A›
  refine IsTateRing.of_isOpen_isBounded _ (ContinuousMap.isOpen_iInf_comap_evalRingHom ho) ?_
    (IsPseudoUniformizer.map (ContinuousMap.continuous_constRingHom (X := X)) ha)
  exact hb.continuousMap.subset fun _ hf ↦ ContinuousMap.mem_iInf_comap_evalRingHom.mp hf

/-- A continuous map from a compact space into a Huber ring is power-bounded if and only
if each value is power-bounded. -/
@[simp]
theorem isPowerBounded_continuousMap_iff [CompactSpace X] [IsHuberRing A]
    {f : C(X, A)} : IsPowerBounded f ↔ ∀ x, IsPowerBounded (f x) := by
  refine ⟨fun hf ↦ hf.continuousMap_apply, fun hf ↦ ?_⟩
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  let S := P.ringOfDefinition
  let U (x : X) := {y : X | f y - f x ∈ S}
  have hU (x : X) : IsOpen (U x) :=
    P.isOpen_ringOfDefinition.preimage (f.continuous.sub continuous_const)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, by simp [U]⟩
  let T := Subring.closure (f '' (t : Set X))
  have hT : IsBounded (T : Set A) :=
    isBounded_subringClosure (t.finite_toSet.image f) (by
      rintro _ ⟨x, _, rfl⟩
      exact hf x)
  let R := S ⊔ T
  have hR : IsBounded (R : Set A) := isBounded_sup S T P.isBounded_ringOfDefinition hT
  let D : Subring C(X, A) := ⨅ x, R.comap (FunLike.evalRingHom C(X, A) x)
  have hD : IsBounded (D : Set C(X, A)) :=
    hR.continuousMap.subset fun _ hg ↦ ContinuousMap.mem_iInf_comap_evalRingHom.mp hg
  apply hD.isPowerBounded_of_mem
  apply ContinuousMap.mem_iInf_comap_evalRingHom.mpr
  intro x
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  have h₁ : f x - f y ∈ R := (le_sup_left : S ≤ R) hxy
  have h₂ : f y ∈ R := (le_sup_right : T ≤ R) (Subring.subset_closure ⟨y, hy, rfl⟩)
  simpa only [sub_add_cancel] using R.add_mem h₁ h₂

/-- The Huber pair on `C(X, A)` for a compact Hausdorff space and a Tate pair `(A, A⁺)`.
Its ring of integral elements consists of the continuous maps valued in `A⁺`. -/
def Pair.continuousMap [IsTateRing A] (P : Pair A) (X : Type*)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] : Pair C(X, A) where
  plus := ⨅ x : X, P.plus.comap (FunLike.evalRingHom C(X, A) x)
  isRingOfIntegralElements := by
    refine ⟨ContinuousMap.isOpen_iInf_comap_evalRingHom P.isRingOfIntegralElements.isOpen,
      Subring.isIntegrallyClosedIn_iff.mpr ?_, ?_⟩
    · have := P.isRingOfIntegralElements.isIntegrallyClosedIn
      exact fun f hf ↦ Subring.mem_iInf.mpr fun x ↦
        Subring.integralClosure_subring_le_iff.mpr (iInf_le _ x) hf
    · exact fun f hf ↦ mem_powerBoundedSubring.mpr
        (isPowerBounded_continuousMap_iff.mpr fun x ↦
          mem_powerBoundedSubring.mp (P.isRingOfIntegralElements.le_powerBoundedSubring
            (ContinuousMap.mem_iInf_comap_evalRingHom.mp hf x)))

/-- Membership in the ring of integral elements is pointwise. -/
@[simp]
theorem Pair.mem_continuousMap_plus [CompactSpace X] [T2Space X] [IsTateRing A]
    (P : Pair A) {f : C(X, A)} : f ∈ (P.continuousMap X).plus ↔ ∀ x, f x ∈ P.plus :=
  ContinuousMap.mem_iInf_comap_evalRingHom

end TauCeti.Huber
