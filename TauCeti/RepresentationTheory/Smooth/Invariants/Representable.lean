/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Yoneda
public import TauCeti.CategoryTheory.Preadditive.Compact.Basic
public import TauCeti.RepresentationTheory.Induction.Permutation
public import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
public import TauCeti.RepresentationTheory.Smooth.Invariants
import TauCeti.RepresentationTheory.Smooth.Invariants.Coproducts

/-!
# Representability of the invariants of an open subgroup

Let `U` be an open subgroup of a topological group `G` and `A` a commutative ring. The
permutation representation `A[G ⧸ U]` is smooth, and it represents the functor `V ↦ V^U` on
smooth representations of `G`: a morphism `A[G ⧸ U] ⟶ V` is determined by the image of the
coset `U`, which can be any vector of `V^U`. Since `U`-invariants commute with coproducts,
`A[G ⧸ U]` is a compact object of the category of smooth representations.

## Main definitions

* `TauCeti.SmoothRep.linearCoyonedaObjIsoInvariantsFunctor A U`: the natural `A`-linear isomorphism
  `Hom_G(A[G ⧸ U], V) ≅ V^U`, evaluation at the coset `U`.

## Main results

* `TauCeti.SmoothRep.isCompactForCoproducts_ofMulAction_quotient`: the representation `A[G ⧸ U]` is
  compact for coproducts.

## References

* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.5, Proposition
  (Frobenius reciprocity).
-/

public section

open CategoryTheory Limits Opposite Representation

universe u v

namespace TauCeti.SmoothRep

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] (U : OpenSubgroup G)

variable (A) in
/-- **The permutation representation `A[G ⧸ U]` represents `U`-invariants**: for an open subgroup
`U`, evaluation at the coset `U` is an `A`-linear isomorphism `Hom_G(A[G ⧸ U], V) ≅ V^U`, natural in
the smooth representation `V`. Its inverse sends `v` to the morphism `g U ↦ ρ g v`. -/
noncomputable def linearCoyonedaObjIsoInvariantsFunctor :
    (linearCoyoneda A (SmoothRep.{max u v} A G)).obj
      (op (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G))))) ≅
      invariantsFunctor A (U : Subgroup G) :=
  NatIso.ofComponents
    (fun V ↦ LinearEquiv.toModuleIso
      (InducedCategory.homLinearEquiv ≪≫ₗ quotientHomEquivInvariants A (U : Subgroup G) V.obj))
    fun f ↦ ModuleCat.hom_ext <| LinearMap.ext fun g ↦ Subtype.ext <| by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [coe_invariantsFunctor_map_hom_apply]
      -- On morphisms, `linearCoyoneda` is postcomposition with `f`, by definition.
      exact (coe_quotientHomEquivInvariants_apply A (U : Subgroup G) _ (g ≫ f).hom).trans
        (congrArg f.hom.hom
          (coe_quotientHomEquivInvariants_apply A (U : Subgroup G) _ g.hom).symm)

/-- The isomorphism `Hom_G(A[G ⧸ U], V) ≅ V^U` evaluates a morphism at the coset `U`. Not a simp
lemma: `simp` unfolds the abbreviation `invariantsFunctor` in the type of the left side first. -/
theorem coe_linearCoyonedaObjIsoInvariantsFunctor_hom_app_apply (V : SmoothRep.{max u v} A G)
    (f : SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G))) ⟶ V) :
    Subtype.val (((linearCoyonedaObjIsoInvariantsFunctor A U).hom.app V).hom f) =
      f.hom.hom (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1) := by
  simp only [linearCoyonedaObjIsoInvariantsFunctor, NatIso.ofComponents_hom_app,
    LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
  -- `InducedCategory.homLinearEquiv` sends `f` to `f.hom` by definition. `LinearEquiv.trans_apply`
  -- does not rewrite here: the linear structures on the two sides of the equivalence agree only by
  -- unfolding the full subcategory.
  exact coe_quotientHomEquivInvariants_apply A (U : Subgroup G) V.obj f.hom

/-- The inverse of `Hom_G(A[G ⧸ U], V) ≅ V^U` sends a `U`-invariant vector `v` to the morphism
`g U ↦ ρ g v` given by `Representation.cosetLift`. Not a simp lemma, for the same reason as
`coe_linearCoyonedaObjIsoInvariantsFunctor_hom_app_apply`. -/
theorem linearCoyonedaObjIsoInvariantsFunctor_inv_app_apply (V : SmoothRep.{max u v} A G)
    (v : invariants (V.obj.ρ.comp (U : Subgroup G).subtype)) :
    ((linearCoyonedaObjIsoInvariantsFunctor A U).inv.app V).hom v =
      ObjectProperty.homMk (Rep.ofHom
        (V.obj.ρ.cosetLift (U : Subgroup G) v fun u hu ↦ v.property ⟨u, hu⟩)) := by
  simp only [linearCoyonedaObjIsoInvariantsFunctor, NatIso.ofComponents_inv_app,
    LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
  -- The inverse of `InducedCategory.homLinearEquiv` is `ObjectProperty.homMk` by definition, so
  -- both sides are compared on the underlying morphisms of representations. As above,
  -- `LinearEquiv.trans_symm` does not rewrite the composite.
  refine ObjectProperty.hom_ext _ (Rep.hom_ext (IntertwiningMap.ofMulAction_quotient_ext ?_))
  exact (quotientHomEquivInvariants_symm_apply_single A (U : Subgroup G) V.obj v 1 1).trans
    (cosetLift_single ..).symm

variable (A) in
/-- For an open subgroup `U`, the permutation representation `A[G ⧸ U]` is compact for coproducts in
the category of smooth representations, because `U`-invariants commute with coproducts. -/
theorem isCompactForCoproducts_ofMulAction_quotient :
    IsCompactForCoproducts
      (SmoothRep.of.{max u v} (ofMulAction A G (G ⧸ (U : Subgroup G)))) :=
  (isCompactForCoproducts_iff_preservesColimitsOfShape _).2 fun _ ↦
    -- `preadditiveCoyoneda` is by definition `linearCoyoneda A _` followed by `forget₂` to additive
    -- groups (`whiskering_linearCoyoneda₂`), so this isomorphism has the target that is needed.
    preservesColimitsOfShape_of_natIso
      (Functor.isoWhiskerRight (linearCoyonedaObjIsoInvariantsFunctor A U)
        (forget₂ (ModuleCat.{max u v} A) AddCommGrpCat.{max u v})).symm

end TauCeti.SmoothRep
