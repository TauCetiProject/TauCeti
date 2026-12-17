/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange

/-!
# Generalized inverses of continuous linear maps

A *generalized inverse* of a continuous linear map `T : E →L[R] F` is a continuous linear map
`S : F →L[R] E` with `T ∘ S ∘ T = T`. It is *reflexive* if moreover `S ∘ T ∘ S = S`. The
predicate `ContinuousLinearMap.HasGeneralizedInverse` says that `T` has a generalized inverse, in
the style of Mathlib's `ContinuousLinearMap.HasLeftInverse` and
`ContinuousLinearMap.HasRightInverse`. It is defined for topological modules over a semiring.

Some authors reserve the term for reflexive generalized inverses, or for the Moore–Penrose inverse.
Here it means only `T ∘ S ∘ T = T`, and a map with a generalized inverse also has a reflexive one.
Diez and Rudolph call operators with a generalized inverse *regular*; that name is not used here,
since *regular* means cancellable in Mathlib (`IsRegular`). The algebraic counterpart is Tau Ceti's
`LinearMap.exists_comp_comp_eq_self`: every linear map of semisimple modules has a linear
pseudo-inverse `g` with `f ∘ g ∘ f = f`. For continuous linear maps, the generalized inverse is
required to be continuous.

Maps with a continuous left or right inverse have a generalized inverse, and so do the zero map,
invertible maps and continuous projections. Having a generalized inverse is unchanged by composing
with continuous linear equivalences on either side, and it is preserved by
`ContinuousLinearMap.prodMap`.

## Main definitions

* `ContinuousLinearMap.HasGeneralizedInverse`: `T` has a generalized inverse.

## Main results

* `ContinuousLinearMap.HasGeneralizedInverse.exists_reflexive`: a map with a generalized inverse
  has a reflexive generalized inverse.
* `ContinuousLinearMap.hasGeneralizedInverse_zero`,
  `ContinuousLinearMap.HasLeftInverse.hasGeneralizedInverse`,
  `ContinuousLinearMap.HasRightInverse.hasGeneralizedInverse`,
  `ContinuousLinearMap.IsInvertible.hasGeneralizedInverse`: the zero map, maps with a continuous
  left or right inverse, and invertible maps have a generalized inverse.
* `ContinuousLinearMap.IsIdempotentElem.hasGeneralizedInverse`: a continuous projection is its own
  generalized inverse.
* `ContinuousLinearMap.hasGeneralizedInverse_equiv_comp_iff`,
  `ContinuousLinearMap.hasGeneralizedInverse_comp_equiv_iff`: invariance under composition with
  continuous linear equivalences.
* `ContinuousLinearMap.HasGeneralizedInverse.prodMap`: the product of two maps with a generalized
  inverse has one.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, §2.1 and Remark 2.7.
-/

public section

namespace ContinuousLinearMap

variable {R : Type*} [Semiring R] {E E' F F' G : Type*}
  [TopologicalSpace E] [AddCommMonoid E] [Module R E]
  [TopologicalSpace E'] [AddCommMonoid E'] [Module R E']
  [TopologicalSpace F] [AddCommMonoid F] [Module R F]
  [TopologicalSpace F'] [AddCommMonoid F'] [Module R F']
  [TopologicalSpace G] [AddCommMonoid G] [Module R G]

/-- A continuous linear map `T` has a *generalized inverse* if there is a continuous linear map
`S` in the opposite direction with `T ∘ S ∘ T = T`. Such an `S` is a generalized inverse of `T`;
it is *reflexive* if moreover `S ∘ T ∘ S = S`. -/
@[expose] def HasGeneralizedInverse (T : E →L[R] F) : Prop :=
  ∃ S : F →L[R] E, T ∘L S ∘L T = T

variable {T : E →L[R] F}

/-- A map with a generalized inverse has a reflexive generalized inverse: if `T ∘ S ∘ T = T`, then
`S ∘ T ∘ S` is a generalized inverse of `T` that is reflexive. -/
theorem HasGeneralizedInverse.exists_reflexive (h : T.HasGeneralizedInverse) :
    ∃ S : F →L[R] E, T ∘L S ∘L T = T ∧ S ∘L T ∘L S = S := by
  obtain ⟨S, hS⟩ := h
  have hS' (x : E) : T (S (T x)) = T x := by simpa using congr($hS x)
  exact ⟨S ∘L T ∘L S, ext fun x ↦ by simp [hS'], ext fun y ↦ by simp [hS']⟩

/-- The zero map has a generalized inverse, the zero map. -/
theorem hasGeneralizedInverse_zero : (0 : E →L[R] F).HasGeneralizedInverse :=
  ⟨0, zero_comp _⟩

/-- A map with a continuous left inverse has a generalized inverse, the left inverse. -/
theorem HasLeftInverse.hasGeneralizedInverse (h : T.HasLeftInverse) :
    T.HasGeneralizedInverse := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, ext fun x ↦ by simp [hS x]⟩

/-- A map with a continuous right inverse has a generalized inverse, the right inverse. -/
theorem HasRightInverse.hasGeneralizedInverse (h : T.HasRightInverse) :
    T.HasGeneralizedInverse := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, ext fun x ↦ by simp [hS (T x)]⟩

/-- An invertible continuous linear map has a generalized inverse, its inverse. -/
theorem IsInvertible.hasGeneralizedInverse (h : T.IsInvertible) : T.HasGeneralizedInverse :=
  (HasLeftInverse.of_isInvertible h).hasGeneralizedInverse

/-- A continuous projection `P`, that is `P ∘ P = P`, is its own generalized inverse. -/
theorem IsIdempotentElem.hasGeneralizedInverse {P : E →L[R] E} (hP : IsIdempotentElem P) :
    P.HasGeneralizedInverse :=
  ⟨P, by rw [IsIdempotentElem.comp_self hP, IsIdempotentElem.comp_self hP]⟩

/-- Composing with a continuous linear equivalence on the left does not change whether a map has a
generalized inverse. -/
@[simp]
theorem hasGeneralizedInverse_equiv_comp_iff {e : F ≃L[R] G} :
    ((e : F →L[R] G) ∘L T).HasGeneralizedInverse ↔ T.HasGeneralizedInverse := by
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S ∘L e, ext fun x ↦ ?_⟩, fun ⟨S, hS⟩ ↦ ⟨S ∘L e.symm, ext fun x ↦ ?_⟩⟩
  · simpa using congr($hS x)
  · simpa using congr($hS x)

/-- Composing with a continuous linear equivalence on the right does not change whether a map has
a generalized inverse. -/
@[simp]
theorem hasGeneralizedInverse_comp_equiv_iff {e : G ≃L[R] E} :
    (T ∘L (e : G →L[R] E)).HasGeneralizedInverse ↔ T.HasGeneralizedInverse := by
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨e ∘L S, ext fun x ↦ ?_⟩, fun ⟨S, hS⟩ ↦ ⟨e.symm ∘L S, ext fun x ↦ ?_⟩⟩
  · simpa using congr($hS (e.symm x))
  · simpa using congr($hS (e x))

/-- If `T` and `T'` have generalized inverses `S` and `S'`, then `S × S'` is a generalized inverse
of `T × T'`. -/
theorem HasGeneralizedInverse.prodMap {T' : E' →L[R] F'} (h : T.HasGeneralizedInverse)
    (h' : T'.HasGeneralizedInverse) : (T.prodMap T').HasGeneralizedInverse := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨S', hS'⟩ := h'
  refine ⟨S.prodMap S', ext fun x ↦ Prod.ext ?_ ?_⟩
  · simpa using congr($hS x.1)
  · simpa using congr($hS' x.2)

end ContinuousLinearMap
