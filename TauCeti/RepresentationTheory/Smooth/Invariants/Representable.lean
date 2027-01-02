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
public import TauCeti.RepresentationTheory.OfMulAction.Coset.Transfer
public import TauCeti.RepresentationTheory.Smooth.Invariants.CompactOpen
import TauCeti.CategoryTheory.Adjunction.Linear
import TauCeti.RepresentationTheory.Smooth.Invariants.Coproducts

/-!
# Representability of invariants

Let `U` be an open subgroup of a topological group `G` and `A` a commutative ring. The
permutation representation `A[G ⧸ U]` is smooth, and it represents the functor `V ↦ V^U` on
smooth representations of `G`: a morphism `A[G ⧸ U] ⟶ V` is determined by the image of the
coset `U`, which can be any vector of `V^U`. Since `U`-invariants commute with coproducts,
`A[G ⧸ U]` is a compact object of the category of smooth representations.
For every topological group `G` the trivial representation on `A` represents the functor
`V ↦ V^G`.

## Main definitions

* `TauCeti.SmoothRep.linearCoyonedaObjIsoInvariantsFunctor A U`: the natural `A`-linear isomorphism
  `Hom_G(A[G ⧸ U], V) ≅ V^U`, evaluation at the coset `U`. For `U' ≤ U`, it turns precomposition
  with the projection `A[G ⧸ U'] ⟶ A[G ⧸ U]` into the inclusion `V^U ⟶ V^U'`, by
  `SmoothRep.linearCoyoneda_map_cosetProjection_comp_linearCoyonedaObjIsoInvariantsFunctor_hom`.
* `TauCeti.SmoothRep.invariantsEquivTrivialHom W`: the `A`-linear equivalence
  `W^G ≃ₗ[A] Hom_G(A, W)`, natural in `W` by
  `TauCeti.SmoothRep.invariantsEquivTrivialHom_comp`.

## Main results

* `TauCeti.SmoothRep.isCompactForCoproducts_ofMulAction_quotient`: the representation `A[G ⧸ U]` is
  compact for coproducts.

## References

* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.5, Proposition
  (Frobenius reciprocity).
-/

public section

open CategoryTheory Limits Opposite Representation

universe u v w

namespace TauCeti.SmoothRep

section Trivial

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]

/-- **The trivial representation represents the invariants**: an invariant vector `w` of a smooth
representation `W` corresponds to the morphism `a ↦ a • w` from the trivial representation on `A`.
The copy `ULift A` of `A` places the trivial representation in the universe of `W`. -/
noncomputable def invariantsEquivTrivialHom (W : SmoothRep.{max u w} A G) :
    W.obj.ρ.invariants ≃ₗ[A] (SmoothRep.of (trivial A G (ULift.{w} A)) ⟶ W) :=
  haveI := (Rep.invariantsAdjunction A G).left_adjoint_additive
  let e : (SmoothRep.of (trivial A G (ULift.{w} A)) ⟶ W) ≃ₗ[A]
      ((Rep.trivialFunctor A G).obj (ModuleCat.of A (ULift.{w} A)) ⟶ W.obj) :=
    InducedCategory.homLinearEquiv
  (e ≪≫ₗ
    (Rep.invariantsAdjunction A G).homLinearEquiv A (ModuleCat.of A (ULift.{w} A)) W.obj ≪≫ₗ
    ModuleCat.homLinearEquiv (S := A) ≪≫ₗ
    LinearEquiv.arrowCongr ULift.moduleEquiv (LinearEquiv.refl A W.obj.ρ.invariants) ≪≫ₗ
    LinearMap.ringLmapEquivSelf A A W.obj.ρ.invariants).symm

/-- The morphism of an invariant vector `w` sends `a` to `a • w`. -/
@[simp]
theorem invariantsEquivTrivialHom_hom_hom_apply (W : SmoothRep.{max u w} A G)
    (w : W.obj.ρ.invariants) (a : ULift.{w} A) :
    (dsimp% only ((invariantsEquivTrivialHom W w).hom.hom a)) = a.down • w.val := by
  have := (Rep.invariantsAdjunction A G).left_adjoint_additive
  let f : ModuleCat.of A (ULift.{w} A) ⟶ (Rep.invariantsFunctor A G).obj W.obj :=
    ModuleCat.ofHom ((LinearMap.toSpanSingleton A W.obj.ρ.invariants w).comp
      (ULift.moduleEquiv (R := A) (M := A)).toLinearMap)
  -- `InducedCategory.homLinearEquiv`, `ModuleCat.homLinearEquiv`, `LinearEquiv.arrowCongr` and
  -- `LinearMap.ringLmapEquivSelf` unfold by definition: they only wrap and unwrap `f`. The simp
  -- lemma `LinearEquiv.trans_apply` does not rewrite the composite, because the linear structures
  -- on the morphisms of `SmoothRep` and of `Rep` agree only by unfolding the full subcategory.
  have h : (invariantsEquivTrivialHom W w).hom =
      ((Rep.invariantsAdjunction A G).homEquiv _ _).symm f :=
    (Rep.invariantsAdjunction A G).homLinearEquiv_symm_apply A (ModuleCat.of A (ULift.{w} A))
      W.obj f
  refine (congrArg (fun k ↦ k.hom a) h).trans <| (LinearMap.congr_fun
    (Rep.invariantsAdjunction_homEquiv_symm_apply_hom A G f) a).trans ?_
  simp [f]

/-- The invariant vector of a morphism `f` from the trivial representation is `f 1`. -/
@[simp]
theorem coe_invariantsEquivTrivialHom_symm_apply (W : SmoothRep.{max u w} A G)
    (f : SmoothRep.of (trivial A G (ULift.{w} A)) ⟶ W) :
    ((invariantsEquivTrivialHom W).symm f).val = f.hom.hom (⟨1⟩ : ULift.{w} A) := by
  have := (Rep.invariantsAdjunction A G).left_adjoint_additive
  -- As above, the factors of the composite other than the adjunction unfold by definition; here
  -- `LinearMap.ringLmapEquivSelf` evaluates at `1`.
  have h : (invariantsEquivTrivialHom W).symm f =
      ((Rep.invariantsAdjunction A G).homEquiv (ModuleCat.of A (ULift.{w} A)) W.obj f.hom).hom
        (⟨1⟩ : ULift.{w} A) :=
    congrArg (fun g : ModuleCat.of A (ULift.{w} A) ⟶ (Rep.invariantsFunctor A G).obj W.obj ↦
        g.hom (⟨1⟩ : ULift.{w} A))
      ((Rep.invariantsAdjunction A G).homLinearEquiv_apply A (ModuleCat.of A (ULift.{w} A))
        W.obj f.hom)
  rw [h, Rep.invariantsAdjunction_homEquiv_apply_hom]
  exact LinearMap.codRestrict_apply ..

/-- The equivalence `W^G ≃ Hom_G(A, W)` is natural in `W`: if `f` sends the invariant vector `w` to
`w'`, then the morphism of `w` followed by `f` is the morphism of `w'`. -/
theorem invariantsEquivTrivialHom_comp {W W' : SmoothRep.{max u w} A G}
    (w : W.obj.ρ.invariants) (f : W ⟶ W') (w' : W'.obj.ρ.invariants)
    (h : f.hom.hom w.val = w'.val) :
    invariantsEquivTrivialHom W w ≫ f = invariantsEquivTrivialHom W' w' := by
  ext a
  exact (congrArg f.hom.hom (invariantsEquivTrivialHom_hom_hom_apply W w a)).trans <|
    (map_smul f.hom.hom a.down w.val).trans <| (congrArg (a.down • ·) h).trans
      (invariantsEquivTrivialHom_hom_hom_apply W' w' a).symm

end Trivial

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

variable {U} in
/-- For `U' ≤ U`, precomposition with the projection `A[G ⧸ U'] ⟶ A[G ⧸ U]` corresponds to the
inclusion `V^U ⟶ V^U'` of invariants. -/
@[reassoc]
theorem linearCoyoneda_map_cosetProjection_comp_linearCoyonedaObjIsoInvariantsFunctor_hom
    {U' : OpenSubgroup G} (h : (U' : Subgroup G) ≤ U) :
    (linearCoyoneda A (SmoothRep.{max u v} A G)).map
        (ObjectProperty.homMk (Rep.ofHom (cosetProjection A h)) :
          SmoothRep.of (ofMulAction A G (G ⧸ (U' : Subgroup G))) ⟶
            SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G)))).op ≫
      (linearCoyonedaObjIsoInvariantsFunctor A U').hom =
    (linearCoyonedaObjIsoInvariantsFunctor A U).hom ≫ invariantsInclusion A h := by
  ext V f
  refine Subtype.ext ?_
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [coe_invariantsInclusion_app_apply, coe_linearCoyonedaObjIsoInvariantsFunctor_hom_app_apply,
    coe_linearCoyonedaObjIsoInvariantsFunctor_hom_app_apply]
  -- On the source, `linearCoyoneda` is precomposition with the projection, by definition.
  exact congrArg f.hom.hom (cosetProjection_single h 1 1)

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
