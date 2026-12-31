/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
public import TauCeti.RepresentationTheory.Smooth.Invariants.Representable
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Trivial
import TauCeti.RepresentationTheory.Smooth.Invariants.Exact

/-!
# Projective and injective smooth representations

Let `G` be a topological group. This file gives the basic projective objects of the category
`SmoothRep A G` of smooth representations, and shows how projective and injective objects move
between `G` and an open subgroup `H`: restriction to `H` preserves injective objects and
`c-Ind_H^G` preserves projective objects.

For an open subgroup `U` of `G` and a commutative ring `A`, the permutation representation
`A[G ⧸ U]` represents the functor of `U`-invariants, so it is projective exactly when taking
`U`-invariants preserves epimorphisms. This holds when `U` is compact of invertible pro-order in
`A` (`TauCeti.HasUnitProOrder A U`), for instance when `U` is pro-`p` and `p` is a unit in `A`.

## Main results

* `TauCeti.SmoothRep.preservesInjectiveObjects_resFunctor`: restriction to an open subgroup
  preserves injective objects.
* `TauCeti.SmoothRep.preservesProjectiveObjects_cIndFunctor`: compact induction from an open
  subgroup preserves projective objects.
* `TauCeti.SmoothRep.projective_ofMulAction_quotient_iff`: `A[G ⧸ U]` is projective if and only if
  `V ↦ V^U` preserves epimorphisms.
* `Representation.exists_comp_eq_of_surjective_ofMulAction_quotient`: intertwining maps out of
  `A[G ⧸ U]` lift along surjections of smooth representations when `U` is compact open of invertible
  pro-order in `A`.
* `TauCeti.SmoothRep.projective_ofMulAction_quotient`,
  `TauCeti.SmoothRep.projective_cIndFunctor_trivial`: `A[G ⧸ U] ≅ c-Ind_U^G A` is projective
  when `U` is compact open of invertible pro-order in `A`.
* `TauCeti.SmoothRep.projective_trivial`: the trivial representation on `A` is projective when `G`
  is compact of invertible pro-order in `A`.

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

/-- **Lifting out of a permutation representation at invertible pro-order**: for a compact open
subgroup `U` of invertible pro-order in `A`, an intertwining map from `A[G ⧸ U]` to a quotient of a
smooth representation lifts. The representations may lie in arbitrary universes. -/
theorem _root_.Representation.exists_comp_eq_of_surjective_ofMulAction_quotient
    (hU : HasUnitProOrder A U) {V W : Type*} [AddCommGroup V] [Module A V] [AddCommGroup W]
    [Module A W] {σ : Representation A G V} {τ : Representation A G W} [IsSmooth σ]
    (p : σ.IntertwiningMap τ) (hp : Function.Surjective p)
    (f : (ofMulAction A G (G ⧸ (U : Subgroup G))).IntertwiningMap τ) :
    ∃ g : (ofMulAction A G (G ⧸ (U : Subgroup G))).IntertwiningMap σ, p.comp g = f := by
  -- Instance search does not find this while elaborating the next line.
  have : IsSmooth (σ.comp (U : Subgroup G).subtype) := inferInstance
  obtain ⟨u, hu⟩ := IntertwiningMap.invariantsMap_surjective hU (p.res (U : Subgroup G).subtype)
    (by rwa [IntertwiningMap.coe_res]) (τ.ofMulActionQuotientMapEquiv (U : Subgroup G) f)
  refine ⟨(σ.ofMulActionQuotientMapEquiv (U : Subgroup G)).symm u,
    (τ.ofMulActionQuotientMapEquiv (U : Subgroup G)).injective (Subtype.ext ?_)⟩
  simpa using congrArg Subtype.val hu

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

/-- For a compact group `G` of invertible pro-order in `A`, the trivial representation of `G` on `A`
is a projective smooth representation. The copy `ULift A` of `A` places the module in the universe
of the smooth representations of `G`. -/
theorem projective_trivial {A : Type u} [CommRing A] [CompactSpace G] (hG : HasUnitProOrder A G) :
    Projective (SmoothRep.of (trivial A G (ULift.{w} A)) : SmoothRep.{max u w} A G) where
  factors {E X} f e he := by
    obtain ⟨m, hm⟩ := e.hom.hom.invariantsMap_surjective hG ((epi_iff_surjective e).1 he)
      ((invariantsEquivTrivialHom X).symm f)
    refine ⟨invariantsEquivTrivialHom E m, ?_⟩
    rw [invariantsEquivTrivialHom_comp m e ((invariantsEquivTrivialHom X).symm f),
      LinearEquiv.apply_symm_apply]
    rw [← hm, IntertwiningMap.coe_invariantsMap_apply]

end TauCeti.SmoothRep
