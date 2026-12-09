/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj.Dual
public import TauCeti.RingTheory.Morita.FiniteProjective.Basic

/-!
# Duality of finitely generated projective modules over a ring and over `SingleObj Aᵐᵒᵖ`

For a ring `A`, left `A`-modules are modules over the one-object category `SingleObj Aᵐᵒᵖ`
(`TauCeti.moduleCatEquivModCat`), right `A`-modules are modules over its opposite
(`TauCeti.moduleCatMulOppositeEquivModCatOp`), and the finitely generated projectives on both
sides correspond (`TauCeti.finiteProjectiveModulesEquivProj`). This file shows that these
comparisons carry the ring dual `Hom_A(P, A)` of a finitely generated projective left module `P`,
a right `A`-module, to the regular dual `P^∨ = Hom(P, Hom(-, ∗))` of the corresponding module over
`SingleObj Aᵐᵒᵖ` (`TauCeti.ModCat.projDualFunctor`), naturally in `P`
(`TauCeti.finiteProjectiveModulesEquivProjDualIso` and
`TauCeti.finiteProjectiveModulesEquivProjDualIso_hom_naturality`).

The comparison rests on the additive equivalence `TauCeti.dualAddEquivHomYoneda` between linear
forms `P → A` and morphisms from the image of `P` to the representable module `Hom(-, ∗)`, the
image of the regular module `A`. It turns the right action of `Aᵐᵒᵖ` on linear forms into
postcomposition on `Hom(-, ∗)` (`TauCeti.dualAddEquivHomYoneda_smul`) and precomposition of linear
forms into precomposition of morphisms (`TauCeti.dualAddEquivHomYoneda_comp`).

This identifies the Auslander–Bridger transpose of a ring with the transpose over `SingleObj Aᵐᵒᵖ`.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §3, p. 18, for rings as
  one-object preadditive categories.
* M. Auslander and M. Bridger, *Stable module theory*, Mem. Amer. Math. Soc. 94 (1969),
  Chapter 2, §1, p. 48, for the dual `Hom_A(-, A)` of finitely generated projectives.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable (A : Type u) [Ring A]


open Opposite

/-- Linear forms on a left `A`-module `P` are the morphisms from the corresponding module over
`SingleObj Aᵐᵒᵖ` to the representable module `Hom(-, ∗)`: a form `φ : P → A` goes to its image
under `moduleCatEquivModCat A`, followed by the identification `moduleCatEquivModCatSelfIso A` of
the regular module with `Hom(-, ∗)`. -/
noncomputable def dualAddEquivHomYoneda (P : ModuleCat.{u} A) :
    Module.Dual A P ≃+ ((moduleCatEquivModCat A).functor.obj P ⟶
      (ModCat.yoneda (SingleObj Aᵐᵒᵖ)).obj (SingleObj.star Aᵐᵒᵖ)) where
  toFun φ := (moduleCatEquivModCat A).functor.map (ModuleCat.ofHom φ) ≫
    (moduleCatEquivModCatSelfIso A).hom
  invFun g := ((moduleCatEquivModCat A).functor.preimage
    (g ≫ (moduleCatEquivModCatSelfIso A).inv)).hom
  left_inv φ := by simp
  right_inv g := by simp
  map_add' φ ψ := by simp

/-- The image of a linear form `φ` sends `p` to `op (φ p)`. -/
theorem dualAddEquivHomYoneda_apply_hom_app_apply (P : ModuleCat.{u} A) (φ : Module.Dual A P)
    (X : (SingleObj Aᵐᵒᵖ)ᵒᵖ) (p : ((moduleCatEquivModCat A).functor.obj P).obj.obj X) :
    ((dualAddEquivHomYoneda A P φ).hom.app X).hom p = MulOpposite.op (φ p) := by
  simp only [dualAddEquivHomYoneda, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    moduleCatEquivModCat_functor_map_hom_app]
  exact moduleCatEquivModCatSelfIso_hom_hom_app_hom_apply A X (φ p)

/-- The right action of `b : Aᵐᵒᵖ` on linear forms, `(b • φ)(p) = φ(p) b`, corresponds to
postcomposition with `b : ∗ ⟶ ∗` on the representable module `Hom(-, ∗)`. -/
theorem dualAddEquivHomYoneda_smul (P : ModuleCat.{u} A) (b : Aᵐᵒᵖ) (φ : Module.Dual A P) :
    dualAddEquivHomYoneda A P (b • φ) = dualAddEquivHomYoneda A P φ ≫
      (ModCat.yoneda (SingleObj Aᵐᵒᵖ)).map (X := SingleObj.star Aᵐᵒᵖ) (Y := SingleObj.star Aᵐᵒᵖ)
        b := by
  ext X p
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, AddCommGrpCat.hom_comp,
    AddMonoidHom.comp_apply, dualAddEquivHomYoneda_apply_hom_app_apply]
  -- Both sides are `op (φ p * unop b)`: the right action of `Aᵐᵒᵖ` on `A` and composition in
  -- `SingleObj Aᵐᵒᵖ` are both multiplication in `Aᵐᵒᵖ`, definitionally.
  rfl

/-- The image of a composite `φ ∘ u` is the image of `φ` precomposed with the image of `u`. -/
theorem dualAddEquivHomYoneda_comp {P Q : ModuleCat.{u} A} (u : P ⟶ Q) (φ : Module.Dual A Q) :
    dualAddEquivHomYoneda A P (φ ∘ₗ u.hom) =
      (moduleCatEquivModCat A).functor.map u ≫ dualAddEquivHomYoneda A Q φ := by
  simp only [dualAddEquivHomYoneda, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [← Functor.map_comp_assoc]
  rfl

/-- The additive equivalence from linear forms on `P` to the value of the dual `P^∨` intertwines
the right action of `b : Aᵐᵒᵖ` with the action of `b` on `P^∨`. -/
private theorem projDualValueEquiv_symm_dualAddEquivHomYoneda_smul
    (P : (finiteProjectiveModules A).FullSubcategory) (b : Aᵐᵒᵖ) (ψ : Module.Dual A P.obj) :
    (ModCat.projDualValueEquiv ((finiteProjectiveModulesEquivProj A).functor.obj P)
        (SingleObj.star Aᵐᵒᵖ)).symm (dualAddEquivHomYoneda A P.obj (b • ψ)) =
      ((ModCat.projDualFunctor (SingleObj Aᵐᵒᵖ)).obj
        (op ((finiteProjectiveModulesEquivProj A).functor.obj P))).obj.obj.map
          (Quiver.Hom.op (Quiver.Hom.op (X := SingleObj.star Aᵐᵒᵖ) (Y := SingleObj.star Aᵐᵒᵖ) b))
          ((ModCat.projDualValueEquiv ((finiteProjectiveModulesEquivProj A).functor.obj P)
            (SingleObj.star Aᵐᵒᵖ)).symm (dualAddEquivHomYoneda A P.obj ψ)) := by
  have h (x : ((finiteProjectiveModulesEquivProj A).functor.obj P).obj ⟶
      (ModCat.yoneda (SingleObj Aᵐᵒᵖ)).obj (SingleObj.star Aᵐᵒᵖ)) :
      (ModCat.projDualValueEquiv _ _).symm
          (x ≫ (ModCat.yoneda (SingleObj Aᵐᵒᵖ)).map (X := SingleObj.star Aᵐᵒᵖ)
            (Y := SingleObj.star Aᵐᵒᵖ) b) =
        ((ModCat.projDualFunctor (SingleObj Aᵐᵒᵖ)).obj
          (op ((finiteProjectiveModulesEquivProj A).functor.obj P))).obj.obj.map
            (Quiver.Hom.op (Quiver.Hom.op (X := SingleObj.star Aᵐᵒᵖ) (Y := SingleObj.star Aᵐᵒᵖ) b))
            ((ModCat.projDualValueEquiv _ _).symm x) := by
    rw [AddEquiv.symm_apply_eq, ModCat.projDualValueEquiv_obj_map, AddEquiv.apply_symm_apply]
  -- `(finiteProjectiveModulesEquivProj A).functor.obj P` has underlying module the image of `P`
  -- under `moduleCatEquivModCat A` by definition, so `h` applies to the image of `ψ`.
  exact (congrArg _ (dualAddEquivHomYoneda_smul A P.obj b ψ)).trans (h _)

/-- For a finitely generated projective left `A`-module `P`, the right module `Hom_A(P, A)`
corresponds under `moduleCatMulOppositeEquivModCatOp A` to the regular dual `P^∨` of the
corresponding finitely generated projective module over `SingleObj Aᵐᵒᵖ`. -/
noncomputable def finiteProjectiveModulesEquivProjDualIso
    (P : (finiteProjectiveModules A).FullSubcategory) :
    (moduleCatMulOppositeEquivModCatOp A).functor.obj
        (ModuleCat.of Aᵐᵒᵖ (Module.Dual A P.obj)) ≅
      ((ModCat.projDualFunctor (SingleObj Aᵐᵒᵖ)).obj
        (op ((finiteProjectiveModulesEquivProj A).functor.obj P))).obj :=
  let e := (dualAddEquivHomYoneda A P.obj).trans
    (ModCat.projDualValueEquiv ((finiteProjectiveModulesEquivProj A).functor.obj P)
      (SingleObj.star Aᵐᵒᵖ)).symm
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦ e.toAddCommGrpIso) (by
    intro X Y f
    obtain ⟨g, rfl⟩ : ∃ g, Quiver.Hom.op (Quiver.Hom.op g) = f := ⟨f.unop.unop, rfl⟩
    ext φ
    rw [moduleCatMulOppositeEquivModCatOp_functor_obj_obj_map]
    exact projDualValueEquiv_symm_dualAddEquivHomYoneda_smul A P g φ))

/-- The comparison `finiteProjectiveModulesEquivProjDualIso` is natural: precomposition with
`u : P ⟶ Q` on linear forms corresponds to the regular dual of the image of `u`. -/
theorem finiteProjectiveModulesEquivProjDualIso_hom_naturality
    {P Q : (finiteProjectiveModules A).FullSubcategory} (u : P ⟶ Q) :
    (moduleCatMulOppositeEquivModCatOp A).functor.map
        (ModuleCat.ofHom (u.hom.hom.lcomp Aᵐᵒᵖ A)) ≫
        (finiteProjectiveModulesEquivProjDualIso A P).hom =
      (finiteProjectiveModulesEquivProjDualIso A Q).hom ≫
        ((ModCat.projDualFunctor (SingleObj Aᵐᵒᵖ)).map
          ((finiteProjectiveModulesEquivProj A).functor.map u).op).hom := by
  ext X φ
  obtain rfl : X = op (op (SingleObj.star Aᵐᵒᵖ)) := rfl
  have h (x : ((finiteProjectiveModulesEquivProj A).functor.obj Q).obj ⟶
      (ModCat.yoneda (SingleObj Aᵐᵒᵖ)).obj (SingleObj.star Aᵐᵒᵖ)) :
      (ModCat.projDualValueEquiv _ _).symm
          (((finiteProjectiveModulesEquivProj A).functor.map u).hom ≫ x) =
        ((ModCat.projDualFunctor (SingleObj Aᵐᵒᵖ)).map
          ((finiteProjectiveModulesEquivProj A).functor.map u).op).hom.hom.app _
            ((ModCat.projDualValueEquiv _ (SingleObj.star Aᵐᵒᵖ)).symm x) := by
    rw [AddEquiv.symm_apply_eq, ModCat.projDualValueEquiv_map_app, AddEquiv.apply_symm_apply]
  exact (congrArg _ (dualAddEquivHomYoneda_comp A u.hom φ)).trans (h _)


end TauCeti
