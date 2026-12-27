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

Let `X` be compact and `(A, A⁺)` a Huber pair. If `C(X, A)` is a topological ring and
a Huber ring, `Pair.continuousMap` gives the pair whose integral elements take values in
`A⁺`. In particular, this applies to Tate pairs and the powers of the profinite group of a
completed torsor tower.

* `isBounded_continuousMap_of_forall_isCompact` gives a boundedness criterion for families
  of continuous maps to a monoid with zero and continuous multiplication. On each compact
  subset of the source, all the maps must take values in a common bounded set.
* `IsBounded.continuousMap` treats a single bounded target set on the whole source.
* `IsPowerBounded.continuousMap_apply` and `IsUniform.continuousMap` give preservation of
  power-boundedness by evaluation and of uniformity by continuous maps for the same targets.
* `isPowerBounded_continuousMap_iff` gives the converse for Huber rings on any source.
* `IsTateRing.continuousMap` makes `C(X, A)` a Tate ring when `X` is compact, `A` is a
  Tate ring and `C(X, A)` is a topological ring.
* `Pair.mem_continuousMap_plus` tests membership in the plus ring pointwise.

## References

* P. Scholze, *Étale cohomology of diamonds*, proof of Lemma 15.6.
-/

public section

open Set Filter Topology
open scoped Pointwise

namespace TauCeti.Huber

variable {X : Type*} [TopologicalSpace X]

/-- A family of continuous maps is bounded in the compact-open topology if its values on
each compact subset of the source lie in a common bounded set. -/
theorem isBounded_continuousMap_of_forall_isCompact {M : Type*} [MonoidWithZero M]
    [TopologicalSpace M] [ContinuousMul M] {S : Set C(X, M)}
    (hS : ∀ K : Set X, IsCompact K → ∃ T : Set M, IsBounded T ∧ ∀ f ∈ S, MapsTo f K T) :
    IsBounded S := by
  have hb := (𝓝 (0 : M)).basis_sets.nhds_continuousMapConst (X := X)
  rw [isBounded_iff]
  intro U hU
  obtain ⟨⟨K, V⟩, ⟨hK, hV⟩, hsub⟩ := hb.mem_iff.mp hU
  obtain ⟨T, hT, hST⟩ := hS K hK
  obtain ⟨W, hW, hmul⟩ := isBounded_iff.mp hT V hV
  refine ⟨_, hb.mem_of_mem (i := (K, W)) ⟨hK, hW⟩, ?_⟩
  refine Set.mul_subset_iff.mpr fun g hg f hf ↦ ?_
  apply hsub
  exact (Set.MapsTo.mul hg (hST f hf)).mono_right hmul

/-- Continuous maps taking values in a bounded set form a bounded set in the compact-open
topology, for any topological space `X`. -/
theorem IsBounded.continuousMap {M : Type*} [MonoidWithZero M] [TopologicalSpace M]
    [ContinuousMul M] {S : Set M} (hS : IsBounded S) :
    IsBounded {f : C(X, M) | ∀ x, f x ∈ S} :=
  isBounded_continuousMap_of_forall_isCompact fun _ _ ↦ ⟨S, hS, fun _ hf x _ ↦ hf x⟩

/-- Evaluation preserves power-boundedness on any topological space. -/
theorem IsPowerBounded.continuousMap_apply {R : Type*} [MonoidWithZero R] [TopologicalSpace R]
    [ContinuousMul R] {f : C(X, R)} (hf : IsPowerBounded f) (x : X) :
    IsPowerBounded (f x) := by
  let e : C(X, R) →*₀ R := { FunLike.evalMonoidHom C(X, R) x with map_zero' := by simp }
  have he : Continuous e := continuous_eval_const x
  refine IsPowerBounded.map he.continuousAt ?_ hf
  intro V hV
  have hc : Continuous (ContinuousMap.const X : R → C(X, R)) := ContinuousMap.continuous_const'
  refine mem_of_superset (hc.continuousAt.preimage_mem_nhds (by simpa using hV)) ?_
  exact Set.preimage_subset_image_of_inverse (fun a ↦ by simp [e]) V

/-- Continuous maps into a uniform monoid with zero and continuous multiplication form a
uniform monoid with zero. Here uniform means the power-bounded elements form a bounded set. -/
instance IsUniform.continuousMap {R : Type*} [MonoidWithZero R] [TopologicalSpace R]
    [ContinuousMul R] [IsUniform R] : IsUniform C(X, R) := by
  refine ⟨(IsUniform.isBounded_setOf_isPowerBounded (A := R)).continuousMap.subset ?_⟩
  exact fun _ hf x ↦ IsPowerBounded.continuousMap_apply hf x

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- If `X` is compact, `A` is a Tate ring and `C(X, A)` is a topological ring, then
`C(X, A)` is a Tate ring. -/
instance IsTateRing.continuousMap [CompactSpace X] [IsTopologicalRing C(X, A)] [IsTateRing A] :
    IsTateRing C(X, A) := by
  obtain ⟨⟨S, ho, hb⟩, a, ha⟩ := isTateRing_iff_exists_isOpen_isBounded.mp ‹IsTateRing A›
  refine IsTateRing.of_isOpen_isBounded _ (ContinuousMap.isOpen_iInf_comap_evalRingHom ho) ?_
    (IsPseudoUniformizer.map (ContinuousMap.continuous_constRingHom (X := X)) ha)
  exact hb.continuousMap.subset fun _ hf ↦ Subring.mem_iInf.mp hf

/-- A continuous map into a Huber ring is power-bounded if and only if each value is
power-bounded. The source is arbitrary. -/
@[simp]
theorem isPowerBounded_continuousMap_iff [IsHuberRing A]
    {f : C(X, A)} : IsPowerBounded f ↔ ∀ x, IsPowerBounded (f x) := by
  refine ⟨fun hf ↦ hf.continuousMap_apply, fun hf ↦ ?_⟩
  rw [isPowerBounded_iff]
  apply isBounded_continuousMap_of_forall_isCompact
  intro K hK
  -- One enlarged ring of definition bounds every power on this compact set.
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  let S := P.ringOfDefinition
  let U (x : X) := {y : X | f y - f x ∈ S}
  have hU (x : X) : IsOpen (U x) :=
    P.isOpen_ringOfDefinition.preimage (f.continuous.sub continuous_const)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, by simp [U]⟩
  classical
  have hp : ∀ a ∈ t.image f, IsPowerBounded a :=
    Finset.forall_mem_image.mpr fun x _ ↦ hf x
  let Q := P.adjoin (t.image f) hp
  let R := Q.ringOfDefinition
  refine ⟨R, Q.isBounded_ringOfDefinition, ?_⟩
  rintro _ ⟨n, rfl⟩ x hx
  rw [pow_apply]
  apply R.pow_mem
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht hx)
  have h₁ : f x - f y ∈ R := P.le_adjoin (t.image f) hp hxy
  have h₂ : f y ∈ R :=
    P.mem_adjoin_of_mem (t.image f) hp (Finset.mem_image_of_mem f hy)
  simpa only [sub_add_cancel] using R.add_mem h₁ h₂

/-- For compact `X` and a Huber pair `(A, A⁺)`, assume `C(X, A)` is a topological ring and
a Huber ring. The integral elements of the function pair are the maps valued in `A⁺`. -/
def Pair.continuousMap [IsHuberRing A] (P : Pair A) (X : Type*)
    [TopologicalSpace X] [CompactSpace X] [IsTopologicalRing C(X, A)] [IsHuberRing C(X, A)] :
    Pair C(X, A) where
  plus := ⨅ x : X, P.plus.comap (FunLike.evalRingHom C(X, A) x)
  isRingOfIntegralElements := by
    refine ⟨ContinuousMap.isOpen_iInf_comap_evalRingHom P.isRingOfIntegralElements.isOpen,
      Subring.isIntegrallyClosedIn_iff.mpr ?_, ?_⟩
    · have := P.isRingOfIntegralElements.isIntegrallyClosedIn
      exact fun f hf ↦ Subring.mem_iInf.mpr fun x ↦
        Subring.integralClosure_subring_le_iff.mpr (iInf_le _ x) hf
    · exact fun f hf ↦ mem_powerBoundedSubring.mpr
        (isPowerBounded_continuousMap_iff.mpr fun x ↦
          P.isRingOfIntegralElements.isPowerBounded_of_mem (Subring.mem_iInf.mp hf x))

/-- Membership in the ring of integral elements is pointwise. -/
@[simp]
theorem Pair.mem_continuousMap_plus [CompactSpace X] [IsTopologicalRing C(X, A)]
    [IsHuberRing A] [IsHuberRing C(X, A)]
    (P : Pair A) {f : C(X, A)} : f ∈ (P.continuousMap X).plus ↔ ∀ x, f x ∈ P.plus :=
  Subring.mem_iInf (S := fun x : X ↦ P.plus.comap (FunLike.evalRingHom C(X, A) x))

end TauCeti.Huber
