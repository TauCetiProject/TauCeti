/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import TauCeti.Topology.Category.TopCat.Action
public import TauCeti.Topology.Category.TopCat.MonObj

/-!
# Continuous actions as internal actions on topological spaces

A continuous action of a topological monoid may be viewed either as a monoid action
by endomorphisms with jointly continuous evaluation or as a module object in the
cartesian monoidal category of topological spaces. These presentations are equivalent
over the underlying spaces. Restriction of scalars corresponds to precomposition
of the action with the continuous monoid homomorphism.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe u

attribute [local instance] TauCeti.topCatIdentityForget

namespace ContAction

variable (T : Type u) [Monoid T] [TopologicalSpace T] [ContinuousMul T]

/-- Regard a continuous monoid action as a module object in spaces. -/
@[expose, simps obj_X]
def toMod : ContAction TopCat.{u} T ⥤ Mod TopCat (TopCat.of T) where
  obj X :=
    { X := X.obj.V
      mod :=
        { smul := TopCat.ofHom ⟨fun z : T × X.obj.V ↦ (X.obj.ρ z.1).asHom z.2,
            (Action.isContinuous_def X.obj).mp X.property⟩
          one_smul := by
            ext z
            -- In TopCat the left unitor projects to the second coordinate and
            -- the identity endomorphism acts by the identity function.
            change (X.obj.ρ 1).asHom z.2 = z.2
            rw [map_one]
            rfl
          mul_smul := by
            ext z
            -- The associator rebrackets the triple, and multiplication of
            -- endomorphisms acts by composition in this order.
            change (X.obj.ρ (z.1.1 * z.1.2)).asHom z.2 =
              (X.obj.ρ z.1.1).asHom ((X.obj.ρ z.1.2).asHom z.2)
            rw [map_mul]
            rfl } }
  map f := Mod.Hom.mk' f.hom.hom (by
    ext z
    exact ConcreteCategory.congr_hom (f.hom.comm z.1) z.2)
  map_id _ := Mod.hom_ext _ _ rfl
  map_comp _ _ := Mod.hom_ext _ _ rfl

/-- Forgetting the internal action gives the native underlying topological space. -/
theorem toMod_comp_forget :
    toMod T ⋙ Mod.forget _ = forget₂ (ContAction TopCat.{u} T) TopCat := rfl

/-- The internal action agrees with evaluation of the original action. -/
@[simp]
lemma toMod_smul_apply (X : ContAction TopCat.{u} T) (t : T) (x : X.obj.V) :
    dsimp% ((toMod T).obj X).mod.smul (t, x) = (X.obj.ρ t).asHom x := rfl

/-- On underlying spaces the functor sends an equivariant map to itself. -/
@[simp]
lemma toMod_map_hom {X Y : ContAction TopCat.{u} T} (f : X ⟶ Y) :
    ((toMod T).map f).hom = f.hom.hom := rfl

/-- Recover a continuous action from its internal action morphism. -/
@[expose]
def ofMod : Mod TopCat (TopCat.of T) ⥤ ContAction TopCat.{u} T where
  obj X :=
    { obj :=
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
      property := (Action.isContinuous_def _).mpr X.mod.smul.hom.continuous }
  map f := ⟨⟨f.hom, fun t ↦ by
    ext x
    have he := ConcreteCategory.congr_hom f.isModHom.smul_hom
    exact he (t, x)⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The recovered endomorphism evaluates the internal action at its scalar. -/
@[simp↓]
lemma ofMod_ρ_apply (X : Mod TopCat (TopCat.of T)) (t : T) (x : X.X) :
    (((ofMod T).obj X).obj.ρ t).asHom x = X.mod.smul (t, x) := rfl

/-- Recovering an action leaves the underlying map unchanged. -/
@[simp]
lemma ofMod_map_hom_hom {X Y : Mod TopCat (TopCat.of T)} (f : X ⟶ Y) :
    ((ofMod T).map f).hom.hom = f.hom := rfl

@[simp]
lemma ofMod_obj_V (X : Mod TopCat (TopCat.of T)) :
    ((ofMod T).obj X).obj.V = X.X := rfl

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
      erw [Mod.comp_hom', Mod.comp_hom', Mod.mkIso_hom_hom, Mod.mkIso_hom_hom]
      exact (Category.comp_id f.hom).trans (Category.id_comp _).symm)
  functor_unitIso_comp X := by
    apply Mod.hom_ext
    rw [Mod.comp_hom']
    erw [@NatIso.ofComponents_hom_app, @NatIso.ofComponents_hom_app, Mod.mkIso_hom_hom]
    rfl

instance : (toMod T).IsEquivalence :=
  (modEquivalence T).isEquivalence_functor

variable {T} {U : Type u} [Monoid U] [TopologicalSpace U] [ContinuousMul U] (f : T →ₜ* U)

/-- Restricting the acting monoid commutes with the internal action presentation. -/
def resToModIso :
    res TopCat f ⋙ toMod T ≅ toMod U ⋙ Mod.comap (TopCat.ofHom f.toContinuousMap) :=
  let e (X : ContAction TopCat.{u} U) :
      (res TopCat f ⋙ toMod T).obj X ≅
        (toMod U ⋙ Mod.comap (TopCat.ofHom f.toContinuousMap)).obj X :=
    Mod.isoOfSmulEq ((toMod T).obj ((res TopCat f).obj X)).mod
      ((Mod.comap (TopCat.ofHom f.toContinuousMap)).obj ((toMod U).obj X)).mod (by
        ext z
        rfl)
  have he (X : ContAction TopCat.{u} U) : (e X).hom.hom = 𝟙 X.obj.V :=
    Mod.isoOfSmulEq_hom_hom _ _ _
  Mod.natIsoOfComponents e (by
    intro X Y g
    rw [he, he]
    exact (Category.comp_id g.hom.hom).trans (Category.id_comp _).symm)

/-- The comparison on underlying spaces is the identity. -/
@[simp]
lemma resToModIso_hom_app_hom (X : ContAction TopCat.{u} U) :
    ((resToModIso f).hom.app X).hom = 𝟙 X.obj.V := by
  unfold resToModIso
  -- The composite functors have definitionally equal underlying objects.
  erw [Mod.natIsoOfComponents_hom_app_hom]
  exact Mod.isoOfSmulEq_hom_hom _ _ _

end ContAction
