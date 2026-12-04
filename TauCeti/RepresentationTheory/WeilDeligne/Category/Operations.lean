/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.RepresentationTheory.WeilDeligne.Category.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.Operations

/-!
# Direct sums and twists in the category of Weil–Deligne parameters

The direct sum `(V × V', r ⊕ r', N ⊕ N')` of raw Weil–Deligne parameters
(`TauCeti.WeilDeligneParameter.prod`), with its inclusions and projections, is a binary
biproduct in `TauCeti.WeilDeligneCat`: the two projections followed by the two inclusions sum to
the identity. Twisting by a character `χ : W →* Eˣ` with open kernel
(`TauCeti.WeilDeligneParameter.twist`) keeps the underlying linear maps of morphisms, so it is an
endofunctor of `TauCeti.WeilDeligneCat`; twisting back by `χ⁻¹` inverts it, so it is an
auto-equivalence.

## Main definitions and results

* `TauCeti.WeilDeligneCat.prodBicone`, `TauCeti.WeilDeligneCat.isBilimitProdBicone`: the direct
  sum is a binary biproduct, so `WeilDeligneCat` has binary biproducts.
* `TauCeti.WeilDeligneCat.twist`: the twist by a character, as an endofunctor.
* `TauCeti.WeilDeligneCat.twistEquivalence`: the twist by a character is an auto-equivalence,
  with inverse the twist by the inverse character.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.1, p. 568.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u uE uW

namespace TauCeti.WeilDeligneCat

variable {E : Type uE} {W : Type uW} [Field E] [Group W] [TopologicalSpace W]
  {deg : W →* Multiplicative ℤ} {q : ℕ}

/-! ### Direct sums -/

section Prod

variable (X Y : WeilDeligneCat.{u} E W deg q)

/-- The direct sum of two parameters, with its projections and inclusions, as a binary bicone. -/
def prodBicone : BinaryBicone X Y where
  pt := of (X.param.prod Y.param)
  fst := ofHom (WeilDeligneParameter.Hom.fst X.param Y.param)
  snd := ofHom (WeilDeligneParameter.Hom.snd X.param Y.param)
  inl := ofHom (WeilDeligneParameter.Hom.inl X.param Y.param)
  inr := ofHom (WeilDeligneParameter.Hom.inr X.param Y.param)
  inl_fst := by ext; simp
  inl_snd := by ext; simp
  inr_fst := by ext; simp
  inr_snd := by ext; simp

theorem prodBicone_pt : (prodBicone X Y).pt = of (X.param.prod Y.param) :=
  rfl

@[simp]
theorem prodBicone_fst_hom_apply (x : X × Y) : (prodBicone X Y).fst.hom x = x.1 :=
  WeilDeligneParameter.Hom.fst_apply X.param Y.param x

@[simp]
theorem prodBicone_snd_hom_apply (x : X × Y) : (prodBicone X Y).snd.hom x = x.2 :=
  WeilDeligneParameter.Hom.snd_apply X.param Y.param x

@[simp]
theorem prodBicone_inl_hom_apply (x : X) : (prodBicone X Y).inl.hom x = (x, 0) :=
  WeilDeligneParameter.Hom.inl_apply X.param Y.param x

@[simp]
theorem prodBicone_inr_hom_apply (y : Y) : (prodBicone X Y).inr.hom y = (0, y) :=
  WeilDeligneParameter.Hom.inr_apply X.param Y.param y

/-- **The direct sum is a biproduct**: the projections followed by the inclusions sum to the
identity of the direct sum. -/
def isBilimitProdBicone : (prodBicone X Y).IsBilimit :=
  isBinaryBilimitOfTotal _ (hom_ext (WeilDeligneParameter.Hom.inl_comp_fst_add_inr_comp_snd ..))

instance : HasBinaryBiproducts (WeilDeligneCat.{u} E W deg q) where
  has_binary_biproduct X Y := .mk ⟨prodBicone X Y, isBilimitProdBicone X Y⟩

variable {X Y}

/-- The morphism into the direct sum given by a pair of morphisms is their pairing
`WeilDeligneParameter.Hom.prod`. -/
@[simp]
theorem isBilimitProdBicone_lift {Z : WeilDeligneCat.{u} E W deg q} (f : Z ⟶ X) (g : Z ⟶ Y) :
    (isBilimitProdBicone X Y).isLimit.lift (BinaryFan.mk f g) = ofHom (f.hom.prod g.hom) :=
  ((isBilimitProdBicone X Y).isLimit.uniq (BinaryFan.mk f g) _ fun
    | ⟨.left⟩ => hom_ext (WeilDeligneParameter.Hom.fst_comp_prod f.hom g.hom)
    | ⟨.right⟩ => hom_ext (WeilDeligneParameter.Hom.snd_comp_prod f.hom g.hom)).symm

/-- The morphism out of the direct sum given by a pair of morphisms is their copairing
`WeilDeligneParameter.Hom.coprod`. -/
@[simp]
theorem isBilimitProdBicone_desc {Z : WeilDeligneCat.{u} E W deg q} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (isBilimitProdBicone X Y).isColimit.desc (BinaryCofan.mk f g) = ofHom (f.hom.coprod g.hom) :=
  ((isBilimitProdBicone X Y).isColimit.uniq (BinaryCofan.mk f g) _ fun
    | ⟨.left⟩ => hom_ext (WeilDeligneParameter.Hom.coprod_comp_inl f.hom g.hom)
    | ⟨.right⟩ => hom_ext (WeilDeligneParameter.Hom.coprod_comp_inr f.hom g.hom)).symm

variable (X Y)

/-- The chosen biproduct is isomorphic to the direct sum of parameters, the point
`of (X.param.prod Y.param)` of `prodBicone X Y` (`prodBicone_pt`). -/
def biprodIsoProd : X ⊞ Y ≅ (prodBicone X Y).pt :=
  (biprod.uniqueUpToIso X Y (isBilimitProdBicone X Y)).symm

@[reassoc (attr := simp)]
theorem biprodIsoProd_inv_fst : (biprodIsoProd X Y).inv ≫ biprod.fst = (prodBicone X Y).fst :=
  biprod.lift_fst _ _

@[reassoc (attr := simp)]
theorem biprodIsoProd_inv_snd : (biprodIsoProd X Y).inv ≫ biprod.snd = (prodBicone X Y).snd :=
  biprod.lift_snd _ _

@[reassoc (attr := simp)]
theorem inl_biprodIsoProd_hom : biprod.inl ≫ (biprodIsoProd X Y).hom = (prodBicone X Y).inl :=
  biprod.inl_desc _ _

@[reassoc (attr := simp)]
theorem inr_biprodIsoProd_hom : biprod.inr ≫ (biprodIsoProd X Y).hom = (prodBicone X Y).inr :=
  biprod.inr_desc _ _

@[reassoc (attr := simp)]
theorem biprodIsoProd_hom_fst : (biprodIsoProd X Y).hom ≫ (prodBicone X Y).fst = biprod.fst :=
  biprod.hom_ext' _ _ (by simp) (by simp)

@[reassoc (attr := simp)]
theorem biprodIsoProd_hom_snd : (biprodIsoProd X Y).hom ≫ (prodBicone X Y).snd = biprod.snd :=
  biprod.hom_ext' _ _ (by simp) (by simp)

@[reassoc (attr := simp)]
theorem inl_biprodIsoProd_inv : (prodBicone X Y).inl ≫ (biprodIsoProd X Y).inv = biprod.inl :=
  biprod.hom_ext _ _ (by simp) (by simp)

@[reassoc (attr := simp)]
theorem inr_biprodIsoProd_inv : (prodBicone X Y).inr ≫ (biprodIsoProd X Y).inv = biprod.inr :=
  biprod.hom_ext _ _ (by simp) (by simp)

end Prod

/-! ### Twists -/

section Twist

variable [SeparatelyContinuousMul W] (χ : W →* Eˣ) (hχ : IsOpen (χ.ker : Set W))

/-- The **twist** by a character `χ : W →* Eˣ` with open kernel, as an endofunctor: it twists the
Weil action of each parameter by `χ` and keeps the underlying linear maps of morphisms. -/
def twist : WeilDeligneCat.{u} E W deg q ⥤ WeilDeligneCat.{u} E W deg q where
  obj X := of (X.param.twist χ hχ)
  map f := ofHom (f.hom.twist χ hχ)
  map_id _ := hom_ext (WeilDeligneParameter.Hom.twist_id χ hχ)
  map_comp f g := hom_ext (WeilDeligneParameter.Hom.twist_comp χ hχ g.hom f.hom)

@[simp]
theorem twist_obj_param (X : WeilDeligneCat.{u} E W deg q) :
    ((twist χ hχ).obj X).param = X.param.twist χ hχ :=
  rfl

@[simp]
theorem twist_map {X Y : WeilDeligneCat.{u} E W deg q} (f : X ⟶ Y) :
    (twist χ hχ).map f = ofHom (f.hom.twist χ hχ) :=
  rfl

-- The naturality and triangle proofs below close by `rfl`: the evaluation lemmas
-- `isoMk_hom_hom_apply` and `WeilDeligneParameter.Hom.twist_apply` are stated on `X.carrier`,
-- which is not reducibly the carrier of the objects `(𝟭 _).obj X` and `(twist _ ⋙ twist _).obj X`
-- occurring here, so they do not fire. The `rfl` unfolds only `isoMk`, `twist`, `Hom.twist` and
-- `LinearEquiv.refl`.
/-- **Twisting is an auto-equivalence**: the twist by `χ` has inverse the twist by `χ⁻¹`, and
the unit and counit act as the identity on underlying spaces. -/
def twistEquivalence : WeilDeligneCat.{u} E W deg q ≌ WeilDeligneCat.{u} E W deg q where
  functor := twist χ hχ
  inverse := twist χ⁻¹ (by rwa [MonoidHom.ker_inv])
  unitIso := NatIso.ofComponents
    (fun X ↦ isoMk (.refl E X)
      (fun w v ↦ (congrArg (fun D ↦ D.r w v) (X.param.twist_twist_inv χ hχ _)).symm)
      (fun v ↦ (congrArg (fun D ↦ D.N v) (X.param.twist_twist_inv χ hχ _)).symm))
    (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
      simp only [CategoryTheory.comp_apply]; rfl)
  counitIso := NatIso.ofComponents
    (fun X ↦ isoMk (.refl E X)
      (fun w v ↦ congrArg (fun D ↦ D.r w v) (X.param.twist_inv_twist χ hχ _))
      (fun v ↦ congrArg (fun D ↦ D.N v) (X.param.twist_inv_twist χ hχ _)))
    (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
      simp only [CategoryTheory.comp_apply]; rfl)
  functor_unitIso_comp _ := ConcreteCategory.hom_ext _ _ fun _ ↦ by
    simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply]; rfl

@[simp]
theorem twistEquivalence_functor :
    (twistEquivalence χ hχ : WeilDeligneCat.{u} E W deg q ≌ _).functor = twist χ hχ :=
  rfl

@[simp]
theorem twistEquivalence_inverse :
    (twistEquivalence χ hχ : WeilDeligneCat.{u} E W deg q ≌ _).inverse =
      twist χ⁻¹ (by rwa [MonoidHom.ker_inv]) :=
  rfl

/-- The unit of the twist equivalence is the identity on underlying vectors. -/
@[simp]
theorem twistEquivalence_unitIso_hom_app_hom_apply (X : WeilDeligneCat.{u} E W deg q) (x : X) :
    Hom.hom (X := X) (Y := (twist χ⁻¹ (by rwa [MonoidHom.ker_inv])).obj ((twist χ hχ).obj X))
      ((twistEquivalence χ hχ).unitIso.hom.app X) x = x :=
  rfl

/-- The inverse of the unit of the twist equivalence is the identity on underlying vectors. -/
@[simp]
theorem twistEquivalence_unitIso_inv_app_hom_apply (X : WeilDeligneCat.{u} E W deg q) (x : X) :
    Hom.hom (X := (twist χ⁻¹ (by rwa [MonoidHom.ker_inv])).obj ((twist χ hχ).obj X)) (Y := X)
      ((twistEquivalence χ hχ).unitIso.inv.app X) x = x :=
  rfl

/-- The counit of the twist equivalence is the identity on underlying vectors. -/
@[simp]
theorem twistEquivalence_counitIso_hom_app_hom_apply (X : WeilDeligneCat.{u} E W deg q) (x : X) :
    Hom.hom (X := (twist χ hχ).obj ((twist χ⁻¹ (by rwa [MonoidHom.ker_inv])).obj X)) (Y := X)
      ((twistEquivalence χ hχ).counitIso.hom.app X) x = x :=
  rfl

/-- The inverse of the counit of the twist equivalence is the identity on underlying vectors. -/
@[simp]
theorem twistEquivalence_counitIso_inv_app_hom_apply (X : WeilDeligneCat.{u} E W deg q) (x : X) :
    Hom.hom (X := X) (Y := (twist χ hχ).obj ((twist χ⁻¹ (by rwa [MonoidHom.ker_inv])).obj X))
      ((twistEquivalence χ hχ).counitIso.inv.app X) x = x :=
  rfl

end Twist

end TauCeti.WeilDeligneCat
