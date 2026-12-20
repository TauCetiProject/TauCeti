/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Topology on idempotent corners

For an idempotent `e` in a topological semigroup `R`, the corner `he.Corner` inherits the subspace
topology from `R` along `Subtype.val`. This file provides the topology instance and its
characterization (`IsIdempotentElem.Corner.isInducing_val`,
`IsIdempotentElem.Corner.isEmbedding_val`, `IsIdempotentElem.Corner.continuous_val`,
`IsIdempotentElem.Corner.continuous_iff`), together with:

* `IsIdempotentElem.Corner.instT2Space`: the corner of a Hausdorff semigroup is Hausdorff.
* `IsIdempotentElem.continuous_compress` and `IsIdempotentElem.Corner.instCompactSpace`: when
  multiplication is continuous, compression `x ↦ e * x * e` is continuous, so the corner of a
  compact semigroup is compact.
* `IsIdempotentElem.Corner.instIsTopologicalRing`: the corner of a nonunital topological ring is a
  topological ring.
* `IsIdempotentElem.continuous_cornerMap`, `IsIdempotentElem.continuous_cornerEquiv`, and
  `IsIdempotentElem.continuous_cornerEquiv_symm`: continuity of induced maps and equivalences
  between corners.
-/

public section

namespace IsIdempotentElem.Corner

section Semigroup

variable {R : Type*} [Semigroup R] {e : R} (he : IsIdempotentElem e)

instance instTopologicalSpace [TopologicalSpace R] : TopologicalSpace he.Corner :=
  TopologicalSpace.induced (fun y : he.Corner ↦ y.val) inferInstance

/-- The inclusion `he.Corner → R` is a topological inducing map. -/
theorem isInducing_val [TopologicalSpace R] :
    Topology.IsInducing (fun y : he.Corner ↦ y.val) :=
  ⟨rfl⟩

/-- The inclusion `he.Corner → R` is a topological embedding. -/
theorem isEmbedding_val [TopologicalSpace R] :
    Topology.IsEmbedding (fun y : he.Corner ↦ y.val) :=
  ⟨isInducing_val he, Subtype.val_injective⟩

/-- The inclusion `he.Corner → R` is continuous. -/
@[fun_prop, continuity]
theorem continuous_val [TopologicalSpace R] : Continuous (fun y : he.Corner ↦ y.val) :=
  (isInducing_val he).continuous

/-- A map into `he.Corner` is continuous if and only if its composition with `Subtype.val` is
continuous. -/
theorem continuous_iff [TopologicalSpace R] {X : Type*} [TopologicalSpace X]
    {f : X → he.Corner} : Continuous f ↔ Continuous (fun x ↦ (f x).val) :=
  (isInducing_val he).continuous_iff

instance instT2Space [TopologicalSpace R] [T2Space R] : T2Space he.Corner :=
  (isEmbedding_val he).t2Space

end Semigroup

section NonUnitalRing

variable {R : Type*} [NonUnitalRing R] {e : R} (he : IsIdempotentElem e)

instance instIsTopologicalRing [TopologicalSpace R] [IsTopologicalRing R] :
    IsTopologicalRing he.Corner where
  continuous_add := (continuous_iff he).mpr
    ((continuous_val he).fst'.add (continuous_val he).snd')
  continuous_mul := (continuous_iff he).mpr
    ((continuous_val he).fst'.mul (continuous_val he).snd')
  continuous_neg := (continuous_iff he).mpr (continuous_val he).neg

end NonUnitalRing

end IsIdempotentElem.Corner

namespace IsIdempotentElem

/-- Compression `x ↦ e * x * e` onto the corner `he.Corner` is continuous whenever multiplication
is continuous. -/
@[fun_prop, continuity]
theorem continuous_compress {R : Type*} [Semigroup R] [TopologicalSpace R] [ContinuousMul R]
    {e : R} (he : IsIdempotentElem e) : Continuous he.compress :=
  (Corner.continuous_iff he).mpr <| by
    simp only [he.val_compress]
    exact (continuous_const.mul continuous_id).mul continuous_const

instance Corner.instCompactSpace {R : Type*} [Semigroup R] [TopologicalSpace R] [ContinuousMul R]
    [CompactSpace R] {e : R} (he : IsIdempotentElem e) : CompactSpace he.Corner := by
  have hsurj : Function.Surjective (he.compress : R → he.Corner) :=
    fun y ↦ ⟨y.val, he.compress_val y⟩
  exact ⟨hsurj.range_eq ▸ isCompact_range he.continuous_compress⟩

/-- Restricting a continuous nonunital ring homomorphism to corners yields a continuous map. -/
theorem continuous_cornerMap {A B : Type*} [NonUnitalSemiring A] [NonUnitalSemiring B]
    [TopologicalSpace A] [TopologicalSpace B] {e : A} {e' : B}
    (he : IsIdempotentElem e) (he' : IsIdempotentElem e') (f : A →ₙ+* B) (h : f e = e')
    (hf : Continuous f) : Continuous (he.cornerMap he' f h) :=
  (Corner.continuous_iff he').mpr <| by
    simp only [he.val_cornerMap he' f h]
    exact hf.comp (Corner.continuous_val he)

/-- Restricting a continuous ring equivalence to corners yields a continuous map. -/
theorem continuous_cornerEquiv {A B : Type*} [NonUnitalSemiring A] [NonUnitalSemiring B]
    [TopologicalSpace A] [TopologicalSpace B] {e : A} {e' : B}
    (he : IsIdempotentElem e) (he' : IsIdempotentElem e') (f : A ≃+* B) (h : f e = e')
    (hf : Continuous f) : Continuous (he.cornerEquiv he' f h) :=
  (Corner.continuous_iff he').mpr <| by
    simp only [he.val_cornerEquiv_apply he' f h]
    exact hf.comp (Corner.continuous_val he)

/-- The inverse of `IsIdempotentElem.cornerEquiv` is continuous whenever `f.symm` is continuous. -/
theorem continuous_cornerEquiv_symm {A B : Type*} [NonUnitalSemiring A] [NonUnitalSemiring B]
    [TopologicalSpace A] [TopologicalSpace B] {e : A} {e' : B}
    (he : IsIdempotentElem e) (he' : IsIdempotentElem e') (f : A ≃+* B) (h : f e = e')
    (hf : Continuous f.symm) : Continuous (he.cornerEquiv he' f h).symm :=
  (Corner.continuous_iff he).mpr <| by
    simp only [he.val_cornerEquiv_symm_apply he' f h]
    exact hf.comp (Corner.continuous_val he')

end IsIdempotentElem
