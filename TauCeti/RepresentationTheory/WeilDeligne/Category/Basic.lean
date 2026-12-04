/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.Basic

/-!
# The category of raw Weil–Deligne parameters

`TauCeti.WeilDeligneCat E W deg q` bundles an `E`-vector space `V` with a raw Weil–Deligne
parameter `(V, r, N)` (`TauCeti.WeilDeligneParameter`). Its morphisms are the morphisms of
parameters, `TauCeti.WeilDeligneParameter.Hom`: linear maps intertwining the Weil actions and the
monodromy operators. The category is concrete, `E`-linear, and forgets to `ModuleCat E`.
Isomorphisms of parameters (`TauCeti.WeilDeligneParameter.Iso`) and categorical isomorphisms
determine each other.

## Main definitions and results

* `TauCeti.WeilDeligneCat`: the bundled category, with object constructor `of`.
* `TauCeti.WeilDeligneCat.Hom.hom` and `TauCeti.WeilDeligneCat.ofHom`: conversions between
  categorical morphisms and morphisms of parameters, with `hom_id`, `hom_comp`, `hom_ofHom`,
  `ofHom_hom`, `hom_ext` and the pointwise `hom_ext_apply`.
* `TauCeti.WeilDeligneCat.isoMk`: an isomorphism from a linear equivalence intertwining the Weil
  actions and the monodromy operators.
* `TauCeti.WeilDeligneParameter.Iso.toWeilDeligneCatIso` and
  `CategoryTheory.Iso.toWeilDeligneParameterIso`: conversion between isomorphisms of parameters
  and categorical isomorphisms, with round-trip laws.
* The `Preadditive` and `Linear E` instances, with pointwise operations on morphisms.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.1, p. 568.
-/

public section

noncomputable section

open CategoryTheory

universe u uE uW

namespace TauCeti

/-- The category of raw Weil–Deligne parameters for a topological group `W` with arithmetic degree
`deg` and Frobenius scaling `q`: an `E`-vector space carrying a raw Weil–Deligne parameter. -/
structure WeilDeligneCat (E : Type uE) (W : Type uW) [Field E] [Group W] [TopologicalSpace W]
    (deg : W →* Multiplicative ℤ) (q : ℕ) where
  /-- The underlying vector space. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module E carrier]
  /-- The Weil–Deligne parameter on the underlying space. -/
  param : WeilDeligneParameter E W carrier deg q

attribute [instance] WeilDeligneCat.addCommGroup WeilDeligneCat.module

namespace WeilDeligneCat

variable {E : Type uE} {W : Type uW} [Field E] [Group W] [TopologicalSpace W]
  {deg : W →* Multiplicative ℤ} {q : ℕ}

instance : CoeSort (WeilDeligneCat.{u} E W deg q) (Type u) :=
  ⟨carrier⟩

/-- Bundle a raw Weil–Deligne parameter as an object of `WeilDeligneCat`. -/
abbrev of {V : Type u} [AddCommGroup V] [Module E V] (D : WeilDeligneParameter E W V deg q) :
    WeilDeligneCat.{u} E W deg q :=
  ⟨V, D⟩

/-- A morphism of bundled Weil–Deligne parameters. -/
@[ext]
structure Hom (X Y : WeilDeligneCat.{u} E W deg q) where
  /-- The underlying morphism of parameters. Use `Hom.hom` to access it. -/
  hom' : WeilDeligneParameter.Hom X.param Y.param

instance : Category (WeilDeligneCat.{u} E W deg q) where
  Hom X Y := Hom X Y
  id X := ⟨.id X.param⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩
  id_comp f := Hom.ext (WeilDeligneParameter.Hom.comp_id f.hom')
  comp_id f := Hom.ext (WeilDeligneParameter.Hom.id_comp f.hom')
  assoc f g h := Hom.ext (WeilDeligneParameter.Hom.comp_assoc h.hom' g.hom' f.hom').symm

instance : ConcreteCategory (WeilDeligneCat.{u} E W deg q)
    (fun X Y ↦ WeilDeligneParameter.Hom X.param Y.param) where
  hom := Hom.hom'
  ofHom := Hom.mk
  id_apply _ := WeilDeligneParameter.Hom.id_apply _
  comp_apply _ _ _ := WeilDeligneParameter.Hom.comp_apply _ _ _

variable {X Y Z : WeilDeligneCat.{u} E W deg q}

/-- The morphism of parameters underlying a categorical morphism. -/
abbrev Hom.hom (f : X ⟶ Y) : WeilDeligneParameter.Hom X.param Y.param :=
  ConcreteCategory.hom f

/-- Regard a morphism of parameters as a categorical morphism. -/
abbrev ofHom (f : WeilDeligneParameter.Hom X.param Y.param) : X ⟶ Y :=
  ConcreteCategory.ofHom f

@[simp]
theorem hom_id : (𝟙 X : X ⟶ X).hom = .id X.param :=
  (rfl)

@[simp]
theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom.comp f.hom :=
  (rfl)

@[simp]
theorem hom_ofHom (f : WeilDeligneParameter.Hom X.param Y.param) : (ofHom f).hom = f :=
  rfl

@[simp]
theorem ofHom_hom (f : X ⟶ Y) : ofHom f.hom = f :=
  rfl

@[simp]
theorem ofHom_id : ofHom (.id X.param) = 𝟙 X :=
  (rfl)

@[simp]
theorem ofHom_comp (f : WeilDeligneParameter.Hom X.param Y.param)
    (g : WeilDeligneParameter.Hom Y.param Z.param) : ofHom (g.comp f) = ofHom f ≫ ofHom g :=
  (rfl)

/-- Categorical morphisms are equal if their underlying morphisms of parameters agree. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  ConcreteCategory.ext h

/-- Categorical morphisms are equal if their underlying maps agree pointwise. -/
theorem hom_ext_apply {f g : X ⟶ Y} (h : ∀ x, f.hom x = g.hom x) : f = g :=
  hom_ext (DFunLike.ext _ _ h)

/-- Build an isomorphism of bundled parameters from a linear equivalence of the underlying
spaces intertwining the Weil actions and the monodromy operators. -/
def isoMk (e : X ≃ₗ[E] Y) (hr : ∀ w x, e (X.param.r w x) = Y.param.r w (e x))
    (hN : ∀ x, e (X.param.N x) = Y.param.N (e x)) : X ≅ Y where
  hom := ofHom
    { toLinearMap := e.toLinearMap
      isIntertwining' w := LinearMap.ext (hr w)
      comp_N := LinearMap.ext hN }
  inv := ofHom
    { toLinearMap := e.symm.toLinearMap
      isIntertwining' w := LinearMap.ext fun y ↦ e.injective (by simp [hr])
      comp_N := LinearMap.ext fun y ↦ e.injective (by simp [hN]) }
  hom_inv_id := hom_ext_apply fun x ↦ by simp
  inv_hom_id := hom_ext_apply fun y ↦ by simp

@[simp]
theorem isoMk_hom_hom_apply (e : X ≃ₗ[E] Y) (hr : ∀ w x, e (X.param.r w x) = Y.param.r w (e x))
    (hN : ∀ x, e (X.param.N x) = Y.param.N (e x)) (x : X) : (isoMk e hr hN).hom.hom x = e x :=
  (rfl)

@[simp]
theorem isoMk_inv_hom_apply (e : X ≃ₗ[E] Y) (hr : ∀ w x, e (X.param.r w x) = Y.param.r w (e x))
    (hN : ∀ x, e (X.param.N x) = Y.param.N (e x)) (y : Y) :
    (isoMk e hr hN).inv.hom y = e.symm y :=
  (rfl)

/-! ### The forgetful functor to vector spaces -/

instance hasForgetToModuleCat :
    HasForget₂ (WeilDeligneCat.{u} E W deg q) (ModuleCat.{u} E) where
  forget₂ :=
    { obj X := ModuleCat.of E X
      map f := ModuleCat.ofHom f.hom.toLinearMap }

@[simp]
theorem forget₂_obj (X : WeilDeligneCat.{u} E W deg q) :
    (forget₂ (WeilDeligneCat.{u} E W deg q) (ModuleCat.{u} E)).obj X = ModuleCat.of E X :=
  (rfl)

@[simp]
theorem forget₂_map (f : X ⟶ Y) :
    (forget₂ (WeilDeligneCat.{u} E W deg q) (ModuleCat.{u} E)).map f =
      ModuleCat.ofHom f.hom.toLinearMap :=
  (rfl)

/-! ### Additive structure -/

instance : AddCommGroup (X ⟶ Y) :=
  (ConcreteCategory.homEquiv (C := WeilDeligneCat.{u} E W deg q)).addCommGroup

@[simp]
theorem hom_zero : (0 : X ⟶ Y).hom = 0 :=
  (rfl)

@[simp]
theorem hom_add (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom :=
  (rfl)

@[simp]
theorem hom_neg (f : X ⟶ Y) : (-f).hom = -f.hom :=
  (rfl)

@[simp]
theorem hom_sub (f g : X ⟶ Y) : (f - g).hom = f.hom - g.hom :=
  (rfl)

@[simp]
theorem hom_nsmul (n : ℕ) (f : X ⟶ Y) : (n • f).hom = n • f.hom :=
  (rfl)

@[simp]
theorem hom_zsmul (n : ℤ) (f : X ⟶ Y) : (n • f).hom = n • f.hom :=
  (rfl)

instance : Preadditive (WeilDeligneCat.{u} E W deg q) where
  add_comp _ _ _ f f' g := hom_ext (WeilDeligneParameter.Hom.comp_add g.hom f.hom f'.hom)
  comp_add _ _ _ f g g' := hom_ext (WeilDeligneParameter.Hom.add_comp g.hom g'.hom f.hom)

instance : SMul E (X ⟶ Y) :=
  ⟨fun c f ↦ ofHom (c • f.hom)⟩

@[simp]
theorem hom_smul (c : E) (f : X ⟶ Y) : (c • f).hom = c • f.hom :=
  (rfl)

instance : Module E (X ⟶ Y) :=
  Function.Injective.module E
    { toFun := Hom.hom, map_zero' := rfl, map_add' := fun _ _ ↦ rfl :
      (X ⟶ Y) →+ WeilDeligneParameter.Hom X.param Y.param }
    (fun _ _ h ↦ hom_ext h) hom_smul

instance : Linear E (WeilDeligneCat.{u} E W deg q) where
  smul_comp _ _ _ c f g := hom_ext (WeilDeligneParameter.Hom.comp_smul c g.hom f.hom)
  comp_smul _ _ _ f c g := hom_ext (WeilDeligneParameter.Hom.smul_comp c g.hom f.hom)

end WeilDeligneCat

/-! ### Isomorphisms -/

variable {E : Type uE} {W : Type uW} [Field E] [Group W] [TopologicalSpace W]
  {deg : W →* Multiplicative ℤ} {q : ℕ} {V V' : Type u} [AddCommGroup V] [Module E V]
  [AddCommGroup V'] [Module E V'] {D : WeilDeligneParameter E W V deg q}
  {D' : WeilDeligneParameter E W V' deg q}

/-- An isomorphism of parameters gives an isomorphism of the bundled parameters. -/
def WeilDeligneParameter.Iso.toWeilDeligneCatIso (f : WeilDeligneParameter.Iso D D') :
    WeilDeligneCat.of D ≅ WeilDeligneCat.of D' where
  hom := WeilDeligneCat.ofHom f.toHom
  inv := WeilDeligneCat.ofHom f.symm.toHom
  hom_inv_id := WeilDeligneCat.hom_ext_apply fun x ↦ by simp
  inv_hom_id := WeilDeligneCat.hom_ext_apply fun y ↦ by simp

@[simp]
theorem WeilDeligneParameter.Iso.toWeilDeligneCatIso_hom_hom (f : WeilDeligneParameter.Iso D D') :
    f.toWeilDeligneCatIso.hom.hom = f.toHom :=
  (rfl)

@[simp]
theorem WeilDeligneParameter.Iso.toWeilDeligneCatIso_inv_hom (f : WeilDeligneParameter.Iso D D') :
    f.toWeilDeligneCatIso.inv.hom = f.symm.toHom :=
  (rfl)

end TauCeti

variable {E : Type uE} {W : Type uW} [Field E] [Group W] [TopologicalSpace W]
  {deg : W →* Multiplicative ℤ} {q : ℕ}

/-- A categorical isomorphism of bundled parameters gives an isomorphism of parameters. -/
def CategoryTheory.Iso.toWeilDeligneParameterIso {X Y : TauCeti.WeilDeligneCat.{u} E W deg q}
    (e : X ≅ Y) : TauCeti.WeilDeligneParameter.Iso X.param Y.param where
  toLinearEquiv :=
    { e.hom.hom.toLinearMap with
      invFun := e.inv.hom
      left_inv := Iso.hom_inv_id_apply e
      right_inv := Iso.inv_hom_id_apply e }
  isIntertwining' := e.hom.hom.isIntertwining'
  comp_N := e.hom.hom.comp_N

@[simp]
theorem CategoryTheory.Iso.toWeilDeligneParameterIso_apply
    {X Y : TauCeti.WeilDeligneCat.{u} E W deg q} (e : X ≅ Y) (x : X) :
    e.toWeilDeligneParameterIso x = e.hom.hom x :=
  (rfl)

@[simp]
theorem CategoryTheory.Iso.toWeilDeligneParameterIso_symm_apply
    {X Y : TauCeti.WeilDeligneCat.{u} E W deg q} (e : X ≅ Y) (y : Y) :
    e.toWeilDeligneParameterIso.symm y = e.inv.hom y := by
  -- `Iso.symm` is not exposed, so rewrite with its public lemma before unfolding this file's
  -- definitions by `rfl`.
  rw [TauCeti.WeilDeligneParameter.Iso.symm_apply]
  (rfl)

@[simp]
theorem CategoryTheory.Iso.toWeilDeligneParameterIso_toWeilDeligneCatIso
    {X Y : TauCeti.WeilDeligneCat.{u} E W deg q} (e : X ≅ Y) :
    e.toWeilDeligneParameterIso.toWeilDeligneCatIso = e := by
  ext x
  simp

@[simp]
theorem TauCeti.WeilDeligneParameter.Iso.toWeilDeligneCatIso_toWeilDeligneParameterIso
    {V V' : Type u} [AddCommGroup V] [Module E V] [AddCommGroup V'] [Module E V']
    {D : WeilDeligneParameter E W V deg q} {D' : WeilDeligneParameter E W V' deg q}
    (f : WeilDeligneParameter.Iso D D') :
    f.toWeilDeligneCatIso.toWeilDeligneParameterIso = f := by
  ext x
  -- `Iso.toHom` is not exposed, so rewrite with its public lemma before unfolding this file's
  -- definitions by `rfl`.
  rw [WeilDeligneParameter.Iso.coe_toLinearEquiv f, ← WeilDeligneParameter.Iso.coe_toHom f]
  (rfl)
