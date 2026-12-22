/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
public import TauCeti.RepresentationTheory.Smooth.Invariants
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Smooth.CompactInduction.AlgebraicInduction
import TauCeti.RepresentationTheory.Smooth.Invariants.Exact

/-!
# Projective and injective smooth representations

Let `G` be a topological group and `A` a commutative ring. This file gives the basic projective
objects of the category `SmoothRep A G` of smooth representations, and shows how projective and
injective objects move between `G` and an open subgroup `H`.

Compact induction `c-Ind_H^G` is left adjoint to restriction to `H`
(`TauCeti.SmoothRep.cIndResAdjunction`). Compact induction preserves monomorphisms and restriction
preserves epimorphisms, so restriction to `H` preserves injective objects and `c-Ind_H^G` preserves
projective objects.

For an open subgroup `U` of `G`, the permutation representation `A[G ⧸ U]` represents the functor
of `U`-invariants: a morphism `A[G ⧸ U] ⟶ V` is determined by the image of the coset `U`, which
is any vector of `V^U`. Hence `A[G ⧸ U]` is projective exactly when taking `U`-invariants
preserves epimorphisms. This holds when `U` is compact of invertible pro-order in `A`
(`TauCeti.HasUnitProOrder A U`), for instance when `U` is pro-`p` and `p` is a unit in `A`.
Since `A[G ⧸ U]` is the compact induction of the trivial representation of `U` on `A`, the latter
is projective too.

## Main definitions

* `TauCeti.SmoothRep.linearCoyonedaOfMulActionQuotientIso A U`: the natural `A`-linear isomorphism
  `Hom_G(A[G ⧸ U], V) ≅ V^U`, evaluation at the coset `U`.

## Main results

* `TauCeti.SmoothRep.preservesInjectiveObjects_resFunctor`: restriction to an open subgroup
  preserves injective objects.
* `TauCeti.SmoothRep.preservesProjectiveObjects_cIndFunctor`: compact induction from an open
  subgroup preserves projective objects.
* `TauCeti.SmoothRep.projective_ofMulAction_quotient_iff`: `A[G ⧸ U]` is projective if and only if
  `V ↦ V^U` preserves epimorphisms.
* `TauCeti.SmoothRep.projective_ofMulAction_quotient`,
  `TauCeti.SmoothRep.projective_compactInduction_trivial`: `A[G ⧸ U] ≅ c-Ind_U^G A` is projective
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

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

section OpenSubgroup

variable {H : Subgroup G}

/-- **Compact induction preserves monomorphisms**, since it acts by postcomposition. Here `H` is
any subgroup of any topological group; for a locally profinite group compact induction is exact
(`TauCeti.SmoothRep.preservesHomology_cIndFunctor`). -/
instance preservesMonomorphisms_cIndFunctor :
    (cIndFunctor.{u, v, w} A H).PreservesMonomorphisms where
  preserves f _ := (mono_iff_injective _).2 fun x y h ↦ cIndFunctor_obj_ext fun g ↦
    (mono_iff_injective f).1 inferInstance <|
      (cIndFunctor_map_hom_hom_apply_val_val f x g).symm.trans <|
        congr(($h).val.val g).trans (cIndFunctor_map_hom_hom_apply_val_val f y g)

/-- **Restriction preserves epimorphisms**, since it does not change the underlying linear map. -/
instance preservesEpimorphisms_resFunctor {H : Type v'} [Group H] [TopologicalSpace H]
    [SeparatelyContinuousMul H] (φ : H →ₜ* G) :
    (resFunctor.{w} A φ).PreservesEpimorphisms where
  preserves f _ := (epi_iff_surjective _).2 fun y ↦
    let ⟨x, hx⟩ := (epi_iff_surjective f).1 inferInstance y
    ⟨x, (Rep.resMap_hom_apply (φ : H →* G) f.hom x).trans hx⟩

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

variable (U : OpenSubgroup G)

variable (A) in
/-- **The permutation representation `A[G ⧸ U]` represents `U`-invariants**: for an open subgroup
`U`, evaluation at the coset `U` is an `A`-linear isomorphism `Hom_G(A[G ⧸ U], V) ≅ V^U`, natural in
the smooth representation `V`. Its inverse sends `v` to the morphism `g U ↦ ρ g v`. -/
noncomputable def linearCoyonedaOfMulActionQuotientIso :
    (linearCoyoneda A (SmoothRep.{max u v} A G)).obj
      (op (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G))))) ≅
      invariantsFunctor A (U : Subgroup G) :=
  NatIso.ofComponents
    (fun V ↦ LinearEquiv.toModuleIso
      ({ (ObjectProperty.fullyFaithfulι _).homEquiv with
          map_add' _ _ := rfl
          map_smul' _ _ := rfl } ≪≫ₗ
        Rep.homLinearEquiv _ _ ≪≫ₗ V.obj.ρ.ofMulActionQuotientMapEquiv (U : Subgroup G)))
    fun f ↦ ModuleCat.hom_ext <| LinearMap.ext fun g ↦ Subtype.ext <|
      (coe_ofMulActionQuotientMapEquiv_apply _ _ (g ≫ f).hom.hom).trans
        (congrArg f.hom.hom (coe_ofMulActionQuotientMapEquiv_apply _ _ g.hom.hom)).symm

/-- The isomorphism `Hom_G(A[G ⧸ U], V) ≅ V^U` evaluates a morphism at the coset `U`. Not a simp
lemma: `simp` unfolds the abbreviation `invariantsFunctor` in the type of the left side first. -/
theorem coe_linearCoyonedaOfMulActionQuotientIso_hom_app_apply (V : SmoothRep.{max u v} A G)
    (f : SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G))) ⟶ V) :
    Subtype.val (((linearCoyonedaOfMulActionQuotientIso A U).hom.app V).hom f) =
      f.hom.hom (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1) :=
  coe_ofMulActionQuotientMapEquiv_apply _ _ f.hom.hom

/-- The inverse of `Hom_G(A[G ⧸ U], V) ≅ V^U` sends a `U`-invariant vector `v` to the morphism
`g U ↦ ρ g v` given by `Representation.cosetLift`. Not a simp lemma, for the same reason as
`coe_linearCoyonedaOfMulActionQuotientIso_hom_app_apply`. -/
theorem linearCoyonedaOfMulActionQuotientIso_inv_app_apply (V : SmoothRep.{max u v} A G)
    (v : invariants (V.obj.ρ.comp (U : Subgroup G).subtype)) :
    ((linearCoyonedaOfMulActionQuotientIso A U).inv.app V).hom v =
      ObjectProperty.homMk (Rep.ofHom
        (V.obj.ρ.cosetLift (U : Subgroup G) v fun u hu ↦ v.property ⟨u, hu⟩)) := by
  refine ObjectProperty.hom_ext _ (Rep.hom_ext (IntertwiningMap.ofMulAction_quotient_ext ?_))
  exact (V.obj.ρ.ofMulActionQuotientMapEquiv_symm_apply_single (U : Subgroup G) v 1 1).trans
    (cosetLift_single ..).symm

/-- For an open subgroup `U`, the permutation representation `A[G ⧸ U]` is a projective smooth
representation **if and only if** the functor `V ↦ V^U` preserves epimorphisms. -/
theorem projective_ofMulAction_quotient_iff :
    Projective (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G)))) ↔
      (invariantsFunctor.{max u v} A (U : Subgroup G)).PreservesEpimorphisms := by
  rw [← Functor.PreservesEpimorphisms.iso_iff (linearCoyonedaOfMulActionQuotientIso A U),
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
It is isomorphic to `A[G ⧸ U]`. -/
theorem projective_compactInduction_trivial (hU : HasUnitProOrder A U) :
    Projective (SmoothRep.of (V := (trivial A (U : Subgroup G) A).compactInduction.toSubmodule)
      (trivial A (U : Subgroup G) A).compactInduction.toRepresentation) :=
  let e := (compactInductionEquivInd (σ := trivial A (U : Subgroup G) A) U.isOpen).trans
    (indTrivialEquiv A (U : Subgroup G))
  .of_iso (mkIso e.toLinearEquiv e.isIntertwining').symm (projective_ofMulAction_quotient U hU)

end Permutation

end TauCeti.SmoothRep
