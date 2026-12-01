/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.Topology.Sheaves.LocallyConstant.Basic

import Mathlib.Algebra.Category.Ring.FilteredColimits
import TauCeti.Topology.Sheaves.Stalks

/-!
# Stalks of the locally constant ring and module sheaves

The native ring stalk of the sheaf of locally constant `R`-valued functions at any point is
canonically `R` (`TopCat.locallyConstantRingCatStalkIso`), and the native `R`-module stalk of the
locally constant module sheaf is likewise `R` (`TopCat.locallyConstantModuleStalkIso`). The forward
map evaluates a representative at the point; its inverse takes the germ of a constant function. In
particular, two locally constant sections have the same germ precisely when their values at that
point agree. No separation or local connectedness assumption on the space is needed, and the
coefficient ring need not be commutative.

Consequently, the locally constant ring sheaf and module sheaf identify with the constant sheaves
of value `R` (`TopCat.constantSheafRingCatIsoLocallyConstant`,
`TopCat.constantSheafModuleCatIsoLocallyConstant`).

The constant-ring adapter preserves module stalks semilinearly over this ring isomorphism
(`TopCat.Sheaf.toLocallyConstantModuleStalkEquiv`). The equivalence sends each module germ
to the same germ, so the ring-stalk action becomes the original `R`-action.

This identification concerns stalks, not global sections: on a disconnected space the ring
of global locally constant functions need not be `R`.

The construction uses Mathlib's native stalk colimit, `LocallyConstant.evalRingHom`, and
`PresheafOfModules.germ_ringCat_smul` for the module structure on stalks.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace TopCat

variable {X : TopCat.{u}} {R : Type u} [Ring R]

private def locallyConstantStalkEval (x : X) :
    (locallyConstantRingCatPresheaf X R).stalk x ⟶ RingCat.of R :=
  colimit.desc ((OpenNhds.inclusion x).op ⋙ locallyConstantRingCatPresheaf X R)
    { pt := RingCat.of R
      ι :=
        { app := fun U ↦ RingCat.ofHom (LocallyConstant.evalRingHom ⟨x, U.unop.property⟩)
          naturality := fun _ _ _ ↦ by ext; rfl } }

private theorem locallyConstantStalkEval_germ (x : X) (U : Opens X) (hx : x ∈ U)
    (f : LocallyConstant U R) :
    locallyConstantStalkEval x ((locallyConstantRingCatPresheaf X R).germ U x hx f) =
      f ⟨x, hx⟩ :=
  ConcreteCategory.congr_hom
    (colimit.ι_desc (F := (OpenNhds.inclusion x).op ⋙ locallyConstantRingCatPresheaf X R)
      _ (op ⟨U, hx⟩)) f

/-- The germ of a locally constant function is the germ of the global constant with its value
at the point. -/
theorem germ_locallyConstant_eq_const (x : X) (U : Opens X) (hx : x ∈ U)
    (f : LocallyConstant U R) :
    (locallyConstantRingCatPresheaf X R).germ U x hx f =
      (locallyConstantRingCatPresheaf X R).germ ⊤ x (by trivial)
        (LocallyConstant.const _ (f ⟨x, hx⟩)) := by
  obtain ⟨V, hV, hxV, hf⟩ := f.isLocallyConstant.exists_open ⟨x, hx⟩
  let W : Opens X := ⟨Subtype.val '' V, U.isOpen.isOpenMap_subtypeVal _ hV⟩
  have hWU : W ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.property
  have hxW : x ∈ W := ⟨⟨x, hx⟩, hxV, rfl⟩
  have he : (locallyConstantRingCatPresheaf X R).map (homOfLE hWU).op f =
      (locallyConstantRingCatPresheaf X R).map (homOfLE (le_top : W ≤ ⊤)).op
        (LocallyConstant.const _ (f ⟨x, hx⟩)) := by
    apply LocallyConstant.ext
    rintro ⟨y, hy⟩
    obtain ⟨z, hz, rfl⟩ := hy
    exact hf z hz
  exact (Presheaf.germ_res_apply (locallyConstantRingCatPresheaf X R)
    (homOfLE hWU) x hxW f).symm.trans
    ((congrArg ((locallyConstantRingCatPresheaf X R).germ W x hxW) he).trans
      (Presheaf.germ_res_apply _ (homOfLE (le_top : W ≤ ⊤)) x hxW _))

/-- Evaluation identifies the stalk of the locally constant ring sheaf with its coefficient
ring. Its inverse takes a scalar to the germ of the global constant function. -/
def locallyConstantRingCatStalkIso (x : X) :
    Presheaf.stalk (X := X) (locallyConstantRingCatSheaf X R).obj x ≅ RingCat.of R where
  hom := locallyConstantStalkEval x
  inv := RingCat.ofHom (LocallyConstant.constRingHom : R →+* LocallyConstant (⊤ : Opens X) R) ≫
    (locallyConstantRingCatPresheaf X R).germ ⊤ x (by trivial)
  hom_inv_id := by
    apply Presheaf.stalk_hom_ext
    intro U hx
    ext f
    exact (congrArg (fun r : R ↦ (locallyConstantRingCatPresheaf X R).germ ⊤ x
      (by trivial) (LocallyConstant.const _ r)) (locallyConstantStalkEval_germ x U hx f)).trans
        (germ_locallyConstant_eq_const x U hx f).symm
  inv_hom_id := by
    ext r
    exact locallyConstantStalkEval_germ x ⊤ (by trivial) (LocallyConstant.const _ r)

/-- The stalk isomorphism evaluates any representative at its base point. -/
@[simp]
theorem locallyConstantRingCatStalkIso_hom_germ (x : X) (U : Opens X) (hx : x ∈ U)
    (f : LocallyConstant U R) :
    dsimp% ((locallyConstantRingCatStalkIso (R := R) x).hom
      ((locallyConstantRingCatPresheaf X R).germ U x hx f) = f ⟨x, hx⟩) :=
  locallyConstantStalkEval_germ x U hx f

/-- The inverse stalk isomorphism sends a scalar to the germ of the global constant function. -/
@[simp]
theorem locallyConstantRingCatStalkIso_inv_apply (x : X) (r : R) :
    (locallyConstantRingCatStalkIso (R := R) x).inv r =
      (locallyConstantRingCatPresheaf X R).germ ⊤ x (by trivial) (LocallyConstant.const _ r) :=
  (rfl)

/-- Equality of germs of locally constant sections is detected by evaluation, even when the
sections are defined on different open neighborhoods. -/
@[simp]
theorem germ_locallyConstant_eq_iff (x : X) {U V : Opens X} (hxU : x ∈ U) (hxV : x ∈ V)
    (f : LocallyConstant U R) (g : LocallyConstant V R) :
    (locallyConstantRingCatPresheaf X R).germ U x hxU f =
      (locallyConstantRingCatPresheaf X R).germ V x hxV g ↔ f ⟨x, hxU⟩ = g ⟨x, hxV⟩ := by
  constructor
  · intro h
    exact (locallyConstantRingCatStalkIso_hom_germ x U hxU f).symm.trans
      ((congrArg (locallyConstantRingCatStalkIso (R := R) x).hom h).trans
        (locallyConstantRingCatStalkIso_hom_germ x V hxV g))
  · intro h
    exact (germ_locallyConstant_eq_const x U hxU f).trans
      ((congrArg (fun r : R ↦ (locallyConstantRingCatPresheaf X R).germ ⊤ x
        (by trivial) (LocallyConstant.const _ r)) h).trans
          (germ_locallyConstant_eq_const x V hxV g).symm)

private def locallyConstantModuleToRingStalkAddEquiv (x : X) :
    ↑(Presheaf.stalk (locallyConstantModulePresheaf X R) x) ≃+
      ↑(Presheaf.stalk (X := X) (locallyConstantRingCatSheaf X R).obj x) :=
  (preservesColimitIso (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
      ((OpenNhds.inclusion x).op ⋙ locallyConstantModulePresheaf X R) ≪≫
    (preservesColimitIso (forget₂ RingCat.{u} AddCommGrpCat.{u})
      ((OpenNhds.inclusion x).op ⋙
        (locallyConstantRingCatSheaf X R).obj)).symm).addCommGroupIsoToAddEquiv

private theorem locallyConstantModuleToRingStalkAddEquiv_germ (x : X) (U : Opens X) (hx : x ∈ U)
    (f : LocallyConstant U R) :
    locallyConstantModuleToRingStalkAddEquiv x
        ((locallyConstantModulePresheaf X R).germ U x hx f) =
      (locallyConstantRingCatPresheaf X R).germ U x hx f := by
  dsimp only [locallyConstantModuleToRingStalkAddEquiv]
  have h1 := ConcreteCategory.congr_hom (ι_preservesColimitIso_hom
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
    ((OpenNhds.inclusion x).op ⋙ locallyConstantModulePresheaf X R) (op ⟨U, hx⟩)) f
  have h2 := ConcreteCategory.congr_hom (ι_preservesColimitIso_inv
    (forget₂ RingCat.{u} AddCommGrpCat.{u})
    ((OpenNhds.inclusion x).op ⋙ (locallyConstantRingCatSheaf X R).obj) (op ⟨U, hx⟩)) f
  exact (congrArg _ h1).trans h2

private def locallyConstantModuleStalkAddEquiv (x : X) :
    ↑(Presheaf.stalk (locallyConstantModulePresheaf X R) x) ≃+ R :=
  (locallyConstantModuleToRingStalkAddEquiv x).trans
    (locallyConstantRingCatStalkIso (X := X) (R := R) x).ringCatIsoToRingEquiv.toAddEquiv

private theorem locallyConstantModuleStalkAddEquiv_germ (x : X) (U : Opens X) (hx : x ∈ U)
    (f : LocallyConstant U R) :
    locallyConstantModuleStalkAddEquiv x ((locallyConstantModulePresheaf X R).germ U x hx f) =
      f ⟨x, hx⟩ := by
  rw [locallyConstantModuleStalkAddEquiv, AddEquiv.trans_apply,
    locallyConstantModuleToRingStalkAddEquiv_germ]
  exact locallyConstantRingCatStalkIso_hom_germ x U hx f

private def locallyConstantModuleStalkEquiv (x : X) :
    ↑(Presheaf.stalk (locallyConstantModulePresheaf X R) x) ≃ₗ[R] R where
  toFun := locallyConstantModuleStalkAddEquiv x
  map_add' := map_add (locallyConstantModuleStalkAddEquiv x)
  map_smul' r m := by
    obtain ⟨U, hx, f, rfl⟩ :=
      Presheaf.exists_germ_eq (locallyConstantModulePresheaf X R) m
    have hsmul : (locallyConstantModulePresheaf X R).germ U x hx (r • f) =
        r • (locallyConstantModulePresheaf X R).germ U x hx f :=
      map_smul ((locallyConstantModulePresheaf X R).germ U x hx).hom r f
    have h1 := locallyConstantModuleStalkAddEquiv_germ x U hx (r • f)
    have h2 := locallyConstantModuleStalkAddEquiv_germ x U hx f
    rw [← hsmul, h1, h2]
    rfl
  invFun := (locallyConstantModuleStalkAddEquiv x).symm
  left_inv := (locallyConstantModuleStalkAddEquiv x).left_inv
  right_inv := (locallyConstantModuleStalkAddEquiv x).right_inv

/-- Evaluation identifies the stalk of the locally constant `R`-module sheaf with `R`. Its
inverse takes a scalar to the germ of the global constant function. -/
def locallyConstantModuleStalkIso (x : X) :
    Presheaf.stalk (locallyConstantModulePresheaf X R) x ≅ ModuleCat.of R R :=
  LinearEquiv.toModuleIso (R := R) (locallyConstantModuleStalkEquiv x)

/-- The module stalk isomorphism evaluates any representative at its base point. -/
@[simp]
theorem locallyConstantModuleStalkIso_hom_germ (x : X) (U : Opens X) (hx : x ∈ U)
    (f : LocallyConstant U R) :
    (locallyConstantModuleStalkIso (R := R) x).hom
      ((locallyConstantModulePresheaf X R).germ U x hx f) = f ⟨x, hx⟩ :=
  locallyConstantModuleStalkAddEquiv_germ x U hx f

/-- The inverse module stalk isomorphism sends a scalar to the germ of the global constant
function. -/
@[simp]
theorem locallyConstantModuleStalkIso_inv_apply (x : X) (r : R) :
    (locallyConstantModuleStalkIso (R := R) x).inv r =
      (locallyConstantModulePresheaf X R).germ ⊤ x (Opens.mem_top x)
        (LocallyConstant.const _ r) :=
  (locallyConstantModuleStalkEquiv (R := R) x).symm_apply_eq.mpr
    (locallyConstantModuleStalkAddEquiv_germ x ⊤ (Opens.mem_top x) (LocallyConstant.const _ r)).symm

section ConstantSheaf

variable (X R)

/-- The canonical morphism from the constant presheaf of rings `R` to
`locallyConstantRingCatPresheaf X R`. -/
def constToLocallyConstantRingCatPresheaf :
    (Functor.const (Opens X)ᵒᵖ).obj (RingCat.of R) ⟶
      locallyConstantRingCatPresheaf X R where
  app U := RingCat.ofHom (LocallyConstant.constRingHom : R →+* LocallyConstant U.unop R)
  naturality _ _ _ := by
    ext
    rfl

/-- Evaluating `constToLocallyConstantRingCatPresheaf` at an open set sends `r` to the constant
function `r`. -/
@[simp]
theorem constToLocallyConstantRingCatPresheaf_app_apply (U : (Opens X)ᵒᵖ) (r : R) :
    dsimp% ((constToLocallyConstantRingCatPresheaf X R).app U r =
      LocallyConstant.const U.unop r) :=
  (rfl)

/-- The constant sheaf of rings `R_X` is isomorphic to `locallyConstantRingCatSheaf X R`. -/
def constantSheafRingCatIsoLocallyConstant
    [HasWeakSheafify (Opens.grothendieckTopology X) RingCat.{u}] :
    (constantSheaf (Opens.grothendieckTopology X) RingCat.{u}).obj (RingCat.of R) ≅
      locallyConstantRingCatSheaf X R :=
  have : IsIso (ObjectProperty.homMk (sheafifyLift (Opens.grothendieckTopology X)
      (constToLocallyConstantRingCatPresheaf X R) (locallyConstantRingCatSheaf X R).property) :
      (presheafToSheaf (Opens.grothendieckTopology X) RingCat.{u}).obj
        ((Functor.const (Opens X)ᵒᵖ).obj (RingCat.of R)) ⟶
        locallyConstantRingCatSheaf X R) :=
    Presheaf.isIso_sheafifyLift_of_isIso_germ_comp_stalkFunctor_map
      (G := locallyConstantRingCatSheaf X R) (constToLocallyConstantRingCatPresheaf X R)
      fun x ↦ by
        have hcomp : Presheaf.germ ((Functor.const (Opens X)ᵒᵖ).obj (RingCat.of R) :
              X.Presheaf RingCat.{u}) ⊤ x (Opens.mem_top x) ≫
            (Presheaf.stalkFunctor RingCat.{u} x).map
              (constToLocallyConstantRingCatPresheaf X R) =
            (locallyConstantRingCatStalkIso (X := X) (R := R) x).inv := by
          rw [Presheaf.stalkFunctor_map_germ]
          ext r
          exact (locallyConstantRingCatStalkIso_inv_apply (X := X) (R := R) x r).symm
        exact (congrArg IsIso hcomp).mpr (Iso.isIso_inv _)
  asIso (ObjectProperty.homMk (sheafifyLift (Opens.grothendieckTopology X)
      (constToLocallyConstantRingCatPresheaf X R) (locallyConstantRingCatSheaf X R).property) :
    (constantSheaf (Opens.grothendieckTopology X) RingCat.{u}).obj (RingCat.of R) ⟶
      locallyConstantRingCatSheaf X R)

@[reassoc (attr := simp)]
theorem toSheafify_comp_constantSheafRingCatIsoLocallyConstant_hom
    [HasWeakSheafify (Opens.grothendieckTopology X) RingCat.{u}] :
    toSheafify (Opens.grothendieckTopology X)
        ((Functor.const (Opens X)ᵒᵖ).obj (RingCat.of R)) ≫
      (constantSheafRingCatIsoLocallyConstant X R).hom.hom =
      constToLocallyConstantRingCatPresheaf X R := by
  dsimp only [constantSheafRingCatIsoLocallyConstant]
  exact toSheafify_sheafifyLift (Opens.grothendieckTopology X)
    (constToLocallyConstantRingCatPresheaf X R) (locallyConstantRingCatSheaf X R).property

/-- The canonical morphism from the constant presheaf of `R`-modules `R` to
`locallyConstantModulePresheaf X R`. -/
def constToLocallyConstantModulePresheaf :
    (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of R R) ⟶
      locallyConstantModulePresheaf X R where
  app U := ModuleCat.ofHom
    { toFun := fun r ↦ LocallyConstant.const U.unop r
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  naturality _ _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

/-- Evaluating `constToLocallyConstantModulePresheaf` at an open set sends `r` to the constant
function `r`. -/
@[simp]
theorem constToLocallyConstantModulePresheaf_app_apply (U : (Opens X)ᵒᵖ) (r : R) :
    dsimp% ((constToLocallyConstantModulePresheaf X R).app U r =
      LocallyConstant.const U.unop r) :=
  (rfl)

/-- The constant sheaf `(constantSheaf _ (ModuleCat R)).obj (ModuleCat.of R R)` identifies with
`locallyConstantModuleSheaf X R`. -/
def constantSheafModuleCatIsoLocallyConstant :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj (ModuleCat.of R R) ≅
      locallyConstantModuleSheaf X R :=
  have : IsIso (ObjectProperty.homMk (sheafifyLift (Opens.grothendieckTopology X)
      (constToLocallyConstantModulePresheaf X R) (locallyConstantModuleSheaf X R).property) :
      (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj
        ((Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of R R)) ⟶
        locallyConstantModuleSheaf X R) :=
    Presheaf.isIso_sheafifyLift_of_isIso_germ_comp_stalkFunctor_map
      (G := locallyConstantModuleSheaf X R) (constToLocallyConstantModulePresheaf X R)
      fun x ↦ by
        have hcomp : Presheaf.germ ((Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of R R) :
              X.Presheaf (ModuleCat.{u} R)) ⊤ x (Opens.mem_top x) ≫
            (Presheaf.stalkFunctor (ModuleCat.{u} R) x).map
              (constToLocallyConstantModulePresheaf X R) =
            (locallyConstantModuleStalkIso (X := X) (R := R) x).inv := by
          rw [Presheaf.stalkFunctor_map_germ]
          refine ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
          exact (locallyConstantModuleStalkIso_inv_apply (X := X) (R := R) x r).symm
        exact (congrArg IsIso hcomp).mpr (Iso.isIso_inv _)
  asIso (ObjectProperty.homMk (sheafifyLift (Opens.grothendieckTopology X)
      (constToLocallyConstantModulePresheaf X R) (locallyConstantModuleSheaf X R).property) :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj (ModuleCat.of R R) ⟶
      locallyConstantModuleSheaf X R)

@[reassoc (attr := simp)]
theorem toSheafify_comp_constantSheafModuleCatIsoLocallyConstant_hom :
    toSheafify (Opens.grothendieckTopology X)
        ((Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of R R)) ≫
      (constantSheafModuleCatIsoLocallyConstant X R).hom.hom =
      constToLocallyConstantModulePresheaf X R := by
  dsimp only [constantSheafModuleCatIsoLocallyConstant]
  exact toSheafify_sheafifyLift (Opens.grothendieckTopology X)
    (constToLocallyConstantModulePresheaf X R) (locallyConstantModuleSheaf X R).property

end ConstantSheaf

namespace Sheaf

variable (F : X.Sheaf (ModuleCat.{u} R)) (x : X)

private def toLocallyConstantModuleStalkAddEquiv :
    ↑(Presheaf.stalk (X := X) F.toLocallyConstantModule.val.presheaf x) ≃+
      ↑(F.presheaf.stalk x) :=
  (preservesColimitIso (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
    ((OpenNhds.inclusion x).op ⋙ F.presheaf)).symm.addCommGroupIsoToAddEquiv

private theorem toLocallyConstantModuleStalkAddEquiv_germ
    (U : Opens X) (hx : x ∈ U) (m : F.presheaf.obj (op U)) :
    toLocallyConstantModuleStalkAddEquiv F x
      (Presheaf.germ F.toLocallyConstantModule.val.presheaf U x hx m) =
        F.presheaf.germ U x hx m :=
  ConcreteCategory.congr_hom
    (ι_preservesColimitIso_inv (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
      ((OpenNhds.inclusion x).op ⋙ F.presheaf) (op ⟨U, hx⟩)) m

private theorem toLocallyConstantModuleStalkAddEquiv_germ_smul
    (U : Opens X) (hx : x ∈ U) (r : LocallyConstant U R) (m : F.presheaf.obj (op U)) :
    toLocallyConstantModuleStalkAddEquiv F x
      (Presheaf.germ (X := X) (locallyConstantRingCatSheaf X R).obj U x hx r •
        Presheaf.germ F.toLocallyConstantModule.val.presheaf U x hx m) =
      r ⟨x, hx⟩ • F.presheaf.germ U x hx m :=
  (congrArg (toLocallyConstantModuleStalkAddEquiv F x)
    (F.toLocallyConstantModule.val.germ_ringCat_smul x U hx r m).symm).trans
      ((toLocallyConstantModuleStalkAddEquiv_germ F x U hx (r • m)).trans
        (germ_smul F r m x hx))

-- Specialize the inverse-pair witnesses locally, without adding global instance rules.
local instance : RingHomInvPair
    (locallyConstantRingCatStalkIso (R := R) x).ringCatIsoToRingEquiv.toRingHom
    (locallyConstantRingCatStalkIso (R := R) x).ringCatIsoToRingEquiv.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (locallyConstantRingCatStalkIso (R := R) x).ringCatIsoToRingEquiv

local instance : RingHomInvPair
    (locallyConstantRingCatStalkIso (R := R) x).ringCatIsoToRingEquiv.symm.toRingHom
    (locallyConstantRingCatStalkIso (R := R) x).ringCatIsoToRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm
    (locallyConstantRingCatStalkIso (R := R) x).ringCatIsoToRingEquiv

/-- Passing from a sheaf of `R`-modules to a module over the locally constant ring sheaf
preserves stalks, semilinearly along evaluation of the ring stalk. -/
def toLocallyConstantModuleStalkEquiv :
    LinearEquiv (σ' :=
      (locallyConstantRingCatStalkIso (R := R) x).ringCatIsoToRingEquiv.symm.toRingHom)
      (locallyConstantRingCatStalkIso (R := R) x).ringCatIsoToRingEquiv.toRingHom
      ↑(Presheaf.stalk (X := X) F.toLocallyConstantModule.val.presheaf x)
      ↑(F.presheaf.stalk x) := by
  refine { toLocallyConstantModuleStalkAddEquiv F x with map_smul' := ?_ }
  intro r m
  obtain ⟨U, hxU, r, rfl⟩ :=
    Presheaf.exists_germ_eq (X := X) (locallyConstantRingCatSheaf X R).obj r
  obtain ⟨V, hVU, hxV, m, rfl⟩ :=
    Presheaf.exists_le_germ_eq F.toLocallyConstantModule.val.presheaf m hxU
  rw [← Presheaf.germ_res_apply (X := X) (locallyConstantRingCatSheaf X R).obj
    (homOfLE hVU) x hxV r]
  -- The ring and module adapters retain their section carriers only definitionally.
  -- Explicit section arguments let the characteristic lemmas pass through these wrappers.
  exact (toLocallyConstantModuleStalkAddEquiv_germ_smul F x V hxV
    ((locallyConstantRingCatSheaf X R).obj.map (homOfLE hVU).op r) m).trans
      (congrArg₂ (fun a b ↦ a • b)
        (locallyConstantRingCatStalkIso_hom_germ x V hxV _).symm
        (toLocallyConstantModuleStalkAddEquiv_germ F x V hxV m).symm)

/-- The adapter's semilinear stalk equivalence preserves every module germ. -/
@[simp]
theorem toLocallyConstantModuleStalkEquiv_germ
    (U : Opens X) (hx : x ∈ U) (m : F.presheaf.obj (op U)) :
    dsimp% only [PresheafOfModules.presheaf_obj_coe, RingEquiv.toRingHom_eq_coe]
    (F.toLocallyConstantModuleStalkEquiv x
      (Presheaf.germ F.toLocallyConstantModule.val.presheaf U x hx m) =
        F.presheaf.germ U x hx m) :=
  toLocallyConstantModuleStalkAddEquiv_germ F x U hx m

/-- The inverse stalk equivalence also preserves the representative of a germ. -/
@[simp]
theorem toLocallyConstantModuleStalkEquiv_symm_germ
    (U : Opens X) (hx : x ∈ U) (m : F.presheaf.obj (op U)) :
    dsimp% only [PresheafOfModules.presheaf_obj_coe, RingEquiv.toRingHom_eq_coe]
    ((F.toLocallyConstantModuleStalkEquiv x).symm (F.presheaf.germ U x hx m) =
      Presheaf.germ F.toLocallyConstantModule.val.presheaf U x hx m) :=
  (F.toLocallyConstantModuleStalkEquiv x).symm_apply_eq.mpr
    (F.toLocallyConstantModuleStalkEquiv_germ x U hx m).symm

variable {F} {G : X.Sheaf (ModuleCat.{u} R)}

/-- The module-stalk equivalence is natural in the coefficient sheaf. -/
theorem toLocallyConstantModuleStalkEquiv_naturality (α : F ⟶ G)
    (m : ↑(Presheaf.stalk (X := X) F.toLocallyConstantModule.val.presheaf x)) :
    G.toLocallyConstantModuleStalkEquiv x
        ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          (Functor.whiskerRight α.hom (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})) m) =
      (Presheaf.stalkFunctor (ModuleCat.{u} R) x).map α.hom
        (F.toLocallyConstantModuleStalkEquiv x m) := by
  obtain ⟨U, hx, m, rfl⟩ := Presheaf.exists_germ_eq F.toLocallyConstantModule.val.presheaf m
  exact (congrArg (G.toLocallyConstantModuleStalkEquiv x)
    (Presheaf.stalkFunctor_map_germ_apply U x hx
      (Functor.whiskerRight α.hom (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})) m)).trans
        ((G.toLocallyConstantModuleStalkEquiv_germ x U hx (α.hom.app (op U) m)).trans
          ((Presheaf.stalkFunctor_map_germ_apply U x hx α.hom m).symm.trans
            (congrArg ((Presheaf.stalkFunctor (ModuleCat.{u} R) x).map α.hom)
              (F.toLocallyConstantModuleStalkEquiv_germ x U hx m).symm)))

end Sheaf

end TopCat
