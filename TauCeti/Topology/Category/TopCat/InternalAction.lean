/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Category.TopCat.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic

/-!
# Continuous actions as internal actions on topological spaces

A continuous action of a topological monoid may be viewed either as a monoid action
by endomorphisms with jointly continuous evaluation or as a module object in the
cartesian monoidal category of topological spaces. These presentations are equivalent
over the underlying spaces.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace TauCeti

/-- The identity forgetful functor on topological spaces. Enable this instance locally
when using the continuous action category with `TopCat` as its ambient category. -/
@[instance_reducible, expose]
def topCatIdentityForget : HasForget₂ TopCat.{u} TopCat.{u} where
  forget₂ := 𝟭 _
  forget_comp := rfl

/-- A topological monoid as an internal monoid in spaces. -/
@[instance_reducible, expose]
def topCatMonObj (T : Type u) [Monoid T] [TopologicalSpace T] [ContinuousMul T] :
    MonObj (TopCat.of T) where
  one := TopCat.ofHom (ContinuousMap.const _ 1)
  mul := TopCat.ofHom ⟨fun z : T × T ↦ z.1 * z.2, continuous_mul⟩
  one_mul := by
    ext z
    exact one_mul z.2
  mul_one := by
    ext z
    exact mul_one z.1
  mul_assoc := by
    ext z
    exact mul_assoc z.1.1 z.1.2 z.2

/-- A topological group as an internal group in spaces. -/
@[instance_reducible, expose]
def topCatGrpObj (T : Type u) [Group T] [TopologicalSpace T] [IsTopologicalGroup T] :
    GrpObj (TopCat.of T) where
  toMonObj := topCatMonObj T
  inv := TopCat.ofHom ⟨fun t : T ↦ t⁻¹, continuous_inv⟩
  left_inv := by
    ext t
    exact inv_mul_cancel t
  right_inv := by
    ext t
    exact mul_inv_cancel t

end TauCeti

attribute [local instance] TauCeti.topCatIdentityForget TauCeti.topCatMonObj

namespace ContAction

variable (T : Type u) [Monoid T] [TopologicalSpace T] [ContinuousMul T]

/-- Joint evaluation is the internal action attached to a continuous action. -/
@[instance_reducible, expose]
def internalAction (X : ContAction TopCat.{u} T) :
    ModObj (TopCat.of T) X.obj.V where
  smul := TopCat.ofHom ⟨fun z : T × X.obj.V ↦ (X.obj.ρ z.1).asHom z.2,
    (Action.isContinuous_def X.obj).mp X.property⟩
  one_smul := by
    ext z
    change (X.obj.ρ 1).asHom z.2 = z.2
    rw [map_one]
    rfl
  mul_smul := by
    ext z
    change (X.obj.ρ (z.1.1 * z.1.2)).asHom z.2 =
      (X.obj.ρ z.1.1).asHom ((X.obj.ρ z.1.2).asHom z.2)
    rw [map_mul]
    rfl

/-- Regard a continuous monoid action as a module object in spaces. -/
abbrev toMod : ContAction TopCat.{u} T ⥤ Mod TopCat (TopCat.of T) where
  obj X := { X := X.obj.V, mod := internalAction T X }
  map f := Mod.Hom.mk' f.hom.hom (by
    ext z
    exact ConcreteCategory.congr_hom (f.hom.comm z.1) z.2)
  map_id _ := Mod.hom_ext _ _ rfl
  map_comp _ _ := Mod.hom_ext _ _ rfl

/-- Forgetting the internal action gives the native underlying topological space. -/
theorem toMod_comp_forget :
    toMod T ⋙ Mod.forget _ = forget₂ (ContAction TopCat.{u} T) TopCat := rfl

/-- The internal action agrees with evaluation of the original action. -/
lemma toMod_smul_apply (X : ContAction TopCat.{u} T) (t : T) (x : X.obj.V) :
    ((toMod T).obj X).mod.smul (t, x) = (X.obj.ρ t).asHom x := rfl

/-- On underlying spaces the functor sends an equivariant map to itself. -/
@[simp]
lemma toMod_map_hom {X Y : ContAction TopCat.{u} T} (f : X ⟶ Y) :
    ((toMod T).map f).hom = f.hom.hom := rfl

/-- Evaluating the action morphism at each element produces a jointly continuous action. -/
abbrev ofModObj (X : Mod TopCat (TopCat.of T)) : ContAction TopCat.{u} T where
  obj :=
    { V := X.X
      ρ :=
        { toFun := fun t ↦ End.of <| TopCat.ofHom
            ⟨fun x : X.X ↦ X.mod.smul (t, x),
            X.mod.smul.hom.continuous.comp (continuous_const.prodMk continuous_id)⟩
          map_one' := by
            apply End.ext
            apply TopCat.hom_ext
            ext x
            have he := ConcreteCategory.congr_hom (ModObj.one_smul_self (TopCat.of T) X.X)
            exact he (PUnit.unit, x)
          map_mul' := by
            intro t s
            apply End.ext
            apply TopCat.hom_ext
            ext x
            have he := ConcreteCategory.congr_hom (ModObj.mul_smul_self (TopCat.of T) X.X)
            exact he ((t, s), x) } }
  property := (Action.isContinuous_def _).mpr X.mod.smul.hom.continuous

/-- Recover a continuous action from its internal action morphism. -/
abbrev ofMod : Mod TopCat (TopCat.of T) ⥤ ContAction TopCat.{u} T where
  obj := ofModObj T
  map f := ⟨⟨f.hom, fun t ↦ by
    ext x
    have he := ConcreteCategory.congr_hom f.isModHom.smul_hom
    exact he (t, x)⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Internal monoid actions in topological spaces are equivalent to continuous actions,
with identity maps on the underlying spaces in both directions. -/
def modEquivalence : ContAction TopCat.{u} T ≌ Mod TopCat (TopCat.of T) where
  functor := toMod T
  inverse := ofMod T
  unitIso := NatIso.ofComponents (fun X ↦
    ObjectProperty.isoMk _ (Action.mkIso (Iso.refl X.obj.V) (by intro t; rfl))) (by
      intro X Y f
      rfl)
  counitIso := NatIso.ofComponents (fun X ↦ Mod.mkIso (Iso.refl X.X) (by
    ext x
    rfl)) (by
      intro X Y f
      apply Mod.hom_ext
      rw [Mod.comp_hom', Mod.comp_hom', Mod.mkIso_hom_hom, Mod.mkIso_hom_hom]
      rfl)
  functor_unitIso_comp X := by
    apply Mod.hom_ext
    rw [Mod.comp_hom']
    simp only [NatIso.ofComponents_hom_app, Mod.mkIso_hom_hom]
    rfl

instance : (toMod T).IsEquivalence :=
  (modEquivalence T).isEquivalence_functor

/-- Turn an ordinary jointly continuous action into an object of the continuous action category. -/
abbrev ofSpace (X : Type u) [TopologicalSpace X] [MulAction T X] [ContinuousSMul T X] :
    ContAction TopCat.{u} T where
  obj :=
    { V := TopCat.of X
      ρ :=
        { toFun := fun t ↦ End.of <| TopCat.ofHom
            ⟨fun x : X ↦ t • x, continuous_const_smul _⟩
          map_one' := by
            apply End.ext
            ext x
            exact one_smul T x
          map_mul' := by
            intro t s
            apply End.ext
            ext x
            exact mul_smul t s x } }
  property := (Action.isContinuous_def _).mpr (continuous_smul (M := T) (X := X))

/-- Package a continuous equivariant map as a morphism between the corresponding actions. -/
abbrev ofMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction T X] [ContinuousSMul T X] [MulAction T Y] [ContinuousSMul T Y]
    (f : C(X, Y)) (hf : ∀ t : T, ∀ x : X, f (t • x) = t • f x) :
    ofSpace T X ⟶ ofSpace T Y :=
  ⟨⟨TopCat.ofHom f, fun t ↦ by
    ext x
    exact hf t x⟩⟩

variable {T} {U : Type u} [Monoid U] [TopologicalSpace U] [ContinuousMul U] (f : T →ₜ* U)

/-- A continuous monoid homomorphism gives a morphism of internal monoids. -/
instance isMonHom_ofHom : IsMonHom (TopCat.ofHom f.toContinuousMap) where
  one_hom := by
    ext _
    exact map_one f
  mul_hom := by
    ext z
    exact map_mul f z.1 z.2

/-- Restricting the acting monoid commutes with the internal action presentation. -/
def resToModIso :
    res TopCat f ⋙ toMod T ≅ toMod U ⋙ Mod.comap (TopCat.ofHom f.toContinuousMap) :=
  NatIso.ofComponents (fun X ↦
    Mod.isoOfSmulEq ((toMod T).obj ((res TopCat f).obj X)).mod
      ((Mod.comap (TopCat.ofHom f.toContinuousMap)).obj ((toMod U).obj X)).mod (by
        erw [Mod.comap_obj_smul]
        ext z
        rfl)) (by
      intro X Y g
      apply Mod.hom_ext
      erw [Mod.comp_hom', Mod.comp_hom', Mod.isoOfSmulEq_hom_hom, Mod.isoOfSmulEq_hom_hom]
      rfl)

/-- The comparison on underlying spaces is the identity. -/
@[simp]
lemma resToModIso_hom_app_hom (X : ContAction TopCat.{u} U) :
    ((resToModIso f).hom.app X).hom = 𝟙 X.obj.V := by
  unfold resToModIso
  erw [@NatIso.ofComponents_hom_app, Mod.isoOfSmulEq_hom_hom]
  rfl

end ContAction
