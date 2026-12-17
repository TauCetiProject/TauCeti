/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.RepresentationTheory.Smooth.Averaging.BaseChange
public import TauCeti.RepresentationTheory.Smooth.CoefficientChange
public import TauCeti.RepresentationTheory.Smooth.Invariants

/-!
# Natural scalar extension of subgroup invariants

For a compact subgroup `U` of invertible pro-order in `A`, the comparison
`Representation.invariantsBaseChangeEquivOfHasUnitProOrder` is natural in smooth
representations of the ambient group. Its inverse extends the averaging projection.
-/

public section

open TensorProduct

namespace TauCeti.SmoothRep

open CategoryTheory ModuleCat Representation
open scoped ChangeOfRings

universe u v w t

variable {A : Type u} (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
  {G : Type w} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  (U : Subgroup G) [CompactSpace U] (hU : HasUnitProOrder A U)

omit [CompactSpace U] [SeparatelyContinuousMul G] in
private theorem invariants_baseChange_comp_subtype (V : SmoothRep.{max v t} A G) :
    (Representation.baseChange B (V.obj.ρ.comp U.subtype)).invariants =
      Representation.invariants ((V.obj.ρ.baseChange B).comp U.subtype) :=
  congrArg Representation.invariants (baseChange_comp (A := B) V.obj.ρ U.subtype)

-- Transport along restriction to U before switching tensor presentations.
private noncomputable def invariantsExtendScalarsEquiv (V : SmoothRep.{max v t} A G) :
    B ⊗[A] ((invariantsFunctor A U).obj V) ≃ₗ[B]
      (invariantsFunctor B U).obj ((extendScalars B).obj V) :=
  let e := invariantsBaseChangeEquivOfHasUnitProOrder (B := B) (V.obj.ρ.comp U.subtype) hU
  e.trans (LinearEquiv.ofEq _ _ (invariants_baseChange_comp_subtype B U V))

private theorem coe_invariantsExtendScalarsEquiv_tmul (V : SmoothRep.{max v t} A G) (b : B)
    (v : (invariantsFunctor A U).obj V) :
    Subtype.val (invariantsExtendScalarsEquiv B U hU V (b ⊗ₜ[A] v)) = b ⊗ₜ[A] Subtype.val v := by
  exact (LinearEquiv.coe_ofEq_apply (invariants_baseChange_comp_subtype B U V) _).trans
    (coe_invariantsBaseChangeEquivOfHasUnitProOrder_tmul (V.obj.ρ.comp U.subtype) hU b v)

private theorem invariantsExtendScalarsEquiv_naturality {V W : SmoothRep.{max v t} A G}
    (f : V ⟶ W) :
    ofHom (((invariantsFunctor A U).map f).hom.baseChange B) ≫
        (invariantsExtendScalarsEquiv B U hU W).toModuleIso.hom =
      (invariantsExtendScalarsEquiv B U hU V).toModuleIso.hom ≫
        (invariantsFunctor B U).map ((extendScalars B).map f) := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul b v =>
    apply Subtype.ext
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
      ModuleCat.hom_ofHom, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
      coe_invariantsExtendScalarsEquiv_tmul, coe_invariantsFunctor_map_hom_apply]
    exact (Rep.extendScalars_map_hom_tmul (B := B) f.hom b v.val).symm

/-- For a compact subgroup of invertible pro-order, extension of scalars commutes naturally
with the functor of invariants on smooth representations. -/
noncomputable def invariantsExtendScalarsIso :
    invariantsFunctor A U ⋙ ModuleCat.extendScalars (algebraMap A B) ≅
      extendScalars B ⋙ invariantsFunctor.{max v t} B U := by
  refine NatIso.ofComponents (fun V ↦ ModuleCat.extendScalarsAlgebraMapIso _ ≪≫
    (invariantsExtendScalarsEquiv B U hU V).toModuleIso) fun {V W} f ↦ ?_
  simp only [Functor.comp_map, Iso.trans_hom, Category.assoc,
    ModuleCat.extendScalarsAlgebraMapIso_hom_naturality_assoc]
  exact congrArg
    (fun g ↦ (ModuleCat.extendScalarsAlgebraMapIso ((invariantsFunctor A U).obj V)).hom ≫ g)
    (invariantsExtendScalarsEquiv_naturality B U hU f)

/-- The component of the natural comparison sends a pure tensor of an invariant vector to the
same pure tensor in the ambient scalar extension. Use this lemma with `rw`, since `simp` unfolds
the functor object wrappers first. -/
theorem coe_invariantsExtendScalarsIso_hom_app_tmul (V : SmoothRep.{max v t} A G) (b : B)
    (v : (invariantsFunctor A U).obj V) :
    Subtype.val ((invariantsExtendScalarsIso B U hU).hom.app V (b ⊗ₜ[A, algebraMap A B] v)) =
      b ⊗ₜ[A] Subtype.val v :=
  -- Evaluating NatIso.ofComponents and Iso.trans unfolds ModuleCat composition and
  -- LinearEquiv.toModuleIso.hom. Use congrArg to convert the ring-hom tensor inside the
  -- resulting application, since rw cannot match the two module structures on B.
  (congrArg (fun x ↦ Subtype.val (invariantsExtendScalarsEquiv B U hU V x))
    (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul ((invariantsFunctor A U).obj V) b v)).trans
      (coe_invariantsExtendScalarsEquiv_tmul B U hU V b v)

/-- The inverse component extends the averaging projection into the invariant submodule
and transports its value to the tensor presentation of `ModuleCat.extendScalars`. -/
theorem invariantsExtendScalarsIso_inv_app_apply (V : SmoothRep.{max v t} A G)
    (x : (invariantsFunctor B U).obj ((extendScalars B).obj V)) :
    (invariantsExtendScalarsIso B U hU).inv.app V x =
      (ModuleCat.extendScalarsAlgebraMapIso ((invariantsFunctor A U).obj V)).inv
        ((isProj_smoothAverage (V.obj.ρ.comp U.subtype) hU).codRestrict.baseChange B
          (Subtype.val x)) := by
  -- The inverse of the composite component applies the linear equivalence backwards first.
  change (ModuleCat.extendScalarsAlgebraMapIso ((invariantsFunctor A U).obj V)).inv
    ((invariantsExtendScalarsEquiv B U hU V).symm x) = _
  apply congrArg
  rw [invariantsExtendScalarsEquiv, LinearEquiv.symm_trans_apply,
    invariantsBaseChangeEquivOfHasUnitProOrder_symm_apply, LinearEquiv.ofEq_symm,
    LinearEquiv.coe_ofEq_apply]

end TauCeti.SmoothRep
