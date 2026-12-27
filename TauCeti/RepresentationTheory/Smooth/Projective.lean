/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
public import TauCeti.RepresentationTheory.Smooth.Induction
public import TauCeti.RepresentationTheory.Smooth.Invariants.Representable
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Trivial
import TauCeti.RepresentationTheory.Smooth.Invariants.Exact
import TauCeti.RepresentationTheory.Smooth.Res.Exact

/-!
# Projective and injective smooth representations

Let `G` be a topological group. This file gives the basic projective objects of the category
`SmoothRep A G` of smooth representations, and shows how projective and injective objects move
between `G` and a subgroup `H`: smooth induction `Ind_H^G` preserves injective objects, and if `H`
is open then restriction to `H` preserves injective objects and `c-Ind_H^G` preserves projective
objects. The smooth part of an injective representation is injective among smooth representations.

For an open subgroup `U` of `G` and a commutative ring `A`, the permutation representation
`A[G ⧸ U]` represents the functor of `U`-invariants, so it is projective exactly when taking
`U`-invariants preserves epimorphisms. This holds when `U` is compact of invertible pro-order in
`A` (`TauCeti.HasUnitProOrder A U`), for instance when `U` is pro-`p` and `p` is a unit in `A`.

## Main results

* `TauCeti.SmoothRep.preservesInjectiveObjects_smoothPart`: taking smooth vectors preserves
  injective objects.
* `TauCeti.SmoothRep.preservesInjectiveObjects_indFunctor`: smooth induction preserves injective
  objects.
* `TauCeti.SmoothRep.preservesInjectiveObjects_resFunctor`: restriction to an open subgroup
  preserves injective objects.
* `TauCeti.SmoothRep.preservesProjectiveObjects_cIndFunctor`: compact induction from an open
  subgroup preserves projective objects.
* `TauCeti.SmoothRep.projective_ofMulAction_quotient_iff`: `A[G ⧸ U]` is projective if and only if
  `V ↦ V^U` preserves epimorphisms.
* `TauCeti.SmoothRep.projective_ofMulAction_quotient`,
  `TauCeti.SmoothRep.projective_cIndFunctor_trivial`: `A[G ⧸ U] ≅ c-Ind_U^G A` is projective
  when `U` is compact open of invertible pro-order in `A`.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §3.3, Proposition 10(2), p. 17 (exactness of invariants).
* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.5, Proposition
  (Frobenius reciprocity for compact induction).
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Theorem I.5.1(iii) (compact inductions from open pro-`p` subgroups as
  generators, in the geometric setting).
-/

public section

open CategoryTheory Opposite Representation

universe u v w v'

namespace TauCeti.SmoothRep

variable {G : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

section RightAdjoints

variable (A : Type u)

/-- **The smooth part of an injective representation is injective** in the category of smooth
representations: taking smooth vectors is right adjoint to the inclusion, which preserves
monomorphisms. -/
instance preservesInjectiveObjects_smoothPart [Ring A] :
    (smoothPart.{w} A G).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (smoothPartAdjunction A G)

/-- **Smooth induction from any subgroup preserves injective objects**, being right adjoint to
restriction, which preserves monomorphisms. -/
instance preservesInjectiveObjects_indFunctor [CommRing A] (H : Subgroup G) :
    (indFunctor.{u, v, w} A H).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (resIndAdjunction A H)

end RightAdjoints

section OpenSubgroup

variable {A : Type u} [Ring A] {H : Subgroup G}

/-- **Restriction to an open subgroup preserves injective objects**, being right adjoint to
compact induction, which preserves monomorphisms. -/
theorem preservesInjectiveObjects_resFunctor (hH : IsOpen (H : Set G)) :
    (resFunctor.{max v w} A
      (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (cIndResAdjunction.{u, v, w} hH)

/-- **Compact induction from an open subgroup preserves projective objects**, being left adjoint to
restriction, which preserves epimorphisms. -/
theorem preservesProjectiveObjects_cIndFunctor (hH : IsOpen (H : Set G)) :
    (cIndFunctor.{u, v, w} A H).PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (cIndResAdjunction.{u, v, w} hH)

end OpenSubgroup

section Permutation

variable {A : Type u} [CommRing A] (U : OpenSubgroup G)

/-- For an open subgroup `U`, the permutation representation `A[G ⧸ U]` is a projective smooth
representation **if and only if** the functor `V ↦ V^U` preserves epimorphisms. -/
theorem projective_ofMulAction_quotient_iff :
    Projective (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G)))) ↔
      (invariantsFunctor.{max u v} A (U : Subgroup G)).PreservesEpimorphisms := by
  rw [← Functor.PreservesEpimorphisms.iso_iff (linearCoyonedaObjIsoInvariantsFunctor A U),
    Projective.projective_iff_preservesEpimorphisms_coyoneda_obj]
  -- The type-valued functor of morphisms is `linearCoyoneda` followed by the forgetful functor
  -- (`whiskering_linearCoyoneda`), which preserves and reflects epimorphisms.
  refine ⟨fun h : ((linearCoyoneda A _).obj _ ⋙ forget (ModuleCat A)).PreservesEpimorphisms ↦
    Functor.preservesEpimorphisms_of_preserves_of_reflects _ (forget (ModuleCat A)), fun _ ↦ ?_⟩
  exact inferInstanceAs
    ((linearCoyoneda A _).obj _ ⋙ forget (ModuleCat A)).PreservesEpimorphisms

variable [CompactSpace U]

/-- **Permutation representations at invertible pro-order are projective**: for a compact open
subgroup `U` of invertible pro-order in `A`, the smooth representation `A[G ⧸ U]` is projective. -/
theorem projective_ofMulAction_quotient (hU : HasUnitProOrder A U) :
    Projective (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G)))) :=
  (projective_ofMulAction_quotient_iff U).2 <|
    preservesEpimorphisms_invariantsFunctor (U : Subgroup G) hU

/-- For a compact open subgroup `U` of invertible pro-order in `A`, the compact induction
`c-Ind_U^G A` of the trivial representation of `U` on `A` is a projective smooth representation.
It is isomorphic to `A[G ⧸ U]` by `TauCeti.SmoothRep.cIndTrivialIso`. The copy `ULift A` of `A`
places the module in the universe of the smooth representations of `G`. -/
theorem projective_cIndFunctor_trivial (hU : HasUnitProOrder A U) :
    Projective ((cIndFunctor.{u, v, max u v} A (U : Subgroup G)).obj
      (SmoothRep.of (trivial A (U : Subgroup G) (ULift.{v} A)))) :=
  .of_iso (cIndTrivialIso A U).symm (projective_ofMulAction_quotient U hU)

end Permutation

end TauCeti.SmoothRep
