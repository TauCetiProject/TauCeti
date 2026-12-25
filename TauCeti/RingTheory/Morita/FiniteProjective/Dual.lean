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

The comparison rests on the additive equivalence `TauCeti.dualAddEquivHomYoneda` (from
`TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj.Basic`) between linear forms `P → A` and
morphisms from the image of `P` to the representable module `Hom(-, ∗)`, the image of the regular
module `A`. It turns the right action of `Aᵐᵒᵖ` on linear forms into
postcomposition on `Hom(-, ∗)` (`TauCeti.dualAddEquivHomYoneda_smul`) and precomposition of linear
forms into precomposition of morphisms (`TauCeti.dualAddEquivHomYoneda_comp`).

This comparison is used in `TauCeti.Algebra.Homology.BalancedTor.Transpose` to identify the
Auslander–Reiten transpose of a ring with `TauCeti.ModCat.transpose`
(`TauCeti.moduleCatMulOppositeEquivModCatOpTransposeIso`).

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

/-- Linear forms on a finitely generated projective left `A`-module `P` are the value at the object
of `SingleObj Aᵐᵒᵖ` of the regular dual of the image of `P`. -/
private noncomputable def dualAddEquivProjDualValue
    (P : (finiteProjectiveModules A).FullSubcategory) :
    Module.Dual A P.obj ≃+ ((ModCat.projDualFunctor (SingleObj Aᵐᵒᵖ)).obj
      (op ((finiteProjectiveModulesEquivProj A).functor.obj P))).obj.obj.obj
        (op (op (SingleObj.star Aᵐᵒᵖ))) :=
  (dualAddEquivHomYoneda A P.obj).trans <|
    (Linear.homCongr ℤ (eqToIso (finiteProjectiveModulesEquivProj_functor_obj_obj A P).symm)
      (Iso.refl _)).toAddEquiv.trans (ModCat.projDualValueEquiv _ _).symm

/-- The comparison `dualAddEquivProjDualValue` precomposes the image of a linear form with the
identification of underlying modules, then passes to the dual. -/
private theorem dualAddEquivProjDualValue_apply
    (P : (finiteProjectiveModules A).FullSubcategory) (φ : Module.Dual A P.obj) :
    dualAddEquivProjDualValue A P φ = (ModCat.projDualValueEquiv _ _).symm
      (eqToHom (finiteProjectiveModulesEquivProj_functor_obj_obj A P) ≫
        dualAddEquivHomYoneda A P.obj φ) := by
  simp only [dualAddEquivProjDualValue, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv,
    LinearEquiv.coe_addEquiv_apply, Linear.homCongr_apply, eqToIso.inv, Iso.refl_hom,
    Category.comp_id]

/-- The comparison `dualAddEquivProjDualValue` intertwines the right action of `b : Aᵐᵒᵖ` on
linear forms with the action of `b` on the dual. -/
private theorem dualAddEquivProjDualValue_smul
    (P : (finiteProjectiveModules A).FullSubcategory) (b : Aᵐᵒᵖ) (φ : Module.Dual A P.obj) :
    dualAddEquivProjDualValue A P (b • φ) =
      ((ModCat.projDualFunctor (SingleObj Aᵐᵒᵖ)).obj
        (op ((finiteProjectiveModulesEquivProj A).functor.obj P))).obj.obj.map
          (Quiver.Hom.op (Quiver.Hom.op (X := SingleObj.star Aᵐᵒᵖ) (Y := SingleObj.star Aᵐᵒᵖ) b))
          (dualAddEquivProjDualValue A P φ) := by
  rw [dualAddEquivProjDualValue_apply, dualAddEquivProjDualValue_apply,
    dualAddEquivHomYoneda_smul, ← Category.assoc, ModCat.projDualValueEquiv_symm_comp_yoneda_map]

/-- The comparison `dualAddEquivProjDualValue` turns precomposition of linear forms with `u` into
the dual of the image of `u`. -/
private theorem dualAddEquivProjDualValue_comp
    {P Q : (finiteProjectiveModules A).FullSubcategory} (u : P ⟶ Q) (φ : Module.Dual A Q.obj) :
    dualAddEquivProjDualValue A P (φ ∘ₗ u.hom.hom) =
      ((ModCat.projDualFunctor (SingleObj Aᵐᵒᵖ)).map
        ((finiteProjectiveModulesEquivProj A).functor.map u).op).hom.hom.app _
          (dualAddEquivProjDualValue A Q φ) := by
  rw [dualAddEquivProjDualValue_apply, dualAddEquivProjDualValue_apply,
    ← ModCat.projDualValueEquiv_symm_comp, finiteProjectiveModulesEquivProj_functor_map_hom,
    dualAddEquivHomYoneda_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- For a finitely generated projective left `A`-module `P`, the right module `Hom_A(P, A)`
corresponds under `moduleCatMulOppositeEquivModCatOp A` to the regular dual `P^∨` of the
corresponding finitely generated projective module over `SingleObj Aᵐᵒᵖ`. -/
noncomputable def finiteProjectiveModulesEquivProjDualIso
    (P : (finiteProjectiveModules A).FullSubcategory) :
    (moduleCatMulOppositeEquivModCatOp A).functor.obj
        (ModuleCat.of Aᵐᵒᵖ (Module.Dual A P.obj)) ≅
      ((ModCat.projDualFunctor (SingleObj Aᵐᵒᵖ)).obj
        (op ((finiteProjectiveModulesEquivProj A).functor.obj P))).obj :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun _ ↦ (dualAddEquivProjDualValue A P).toAddCommGrpIso) (by
      intro X Y f
      -- `SingleObj Aᵐᵒᵖ` has the single object `star`, so `X` and `Y` are `op (op star)`
      -- definitionally.
      obtain rfl : X = op (op (SingleObj.star Aᵐᵒᵖ)) := rfl
      obtain rfl : Y = op (op (SingleObj.star Aᵐᵒᵖ)) := rfl
      obtain ⟨g, rfl⟩ : ∃ g, Quiver.Hom.op (Quiver.Hom.op g) = f := ⟨f.unop.unop, rfl⟩
      ext φ
      rw [moduleCatMulOppositeEquivModCatOp_functor_obj_obj_map]
      -- Both components are `dualAddEquivProjDualValue A P` by construction.
      exact dualAddEquivProjDualValue_smul A P g φ))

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
  -- `SingleObj Aᵐᵒᵖ` has the single object `star`, so `X` is `op (op star)` definitionally.
  obtain rfl : X = op (op (SingleObj.star Aᵐᵒᵖ)) := rfl
  -- The components are `dualAddEquivProjDualValue`, and `lcomp` sends `φ` to `φ ∘ₗ u` by
  -- definition.
  exact dualAddEquivProjDualValue_comp A u φ

end TauCeti
