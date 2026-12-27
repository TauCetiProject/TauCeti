/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Localization.Linear
public import Mathlib.CategoryTheory.Sites.Abelian
public import TauCeti.CategoryTheory.Abelian.SerreClass.Linear
import TauCeti.CategoryTheory.Localization.Predicate
public import TauCeti.CategoryTheory.Sites.Linear
public import TauCeti.RingTheory.Almost.BasicSetup

/-!
# Sheaves of almost modules

Let `S = (V, m)` be a basic setup. A sheaf of `V`-modules on a site is *almost zero* if the module
of sections over every object is almost zero, that is, killed by the ideal `m`. The almost zero
sheaves form a Serre class of the abelian category of sheaves of `V`-modules; the Serre quotient by
this class is the category of sheaves of almost `V`-modules. It is abelian and `V`-linear, and the
localization functor `F ↦ F^a` is exact.

A quotient of a sheaf need not be surjective on sections, so the statement does not follow
sectionwise from the one for modules. It is deduced from a statement in any `R`-linear abelian
category, `IsIdempotentElem.isSerreClass_smul_id_eq_zero`.

For the classical setup `(V, V)` only the zero sheaves are almost zero, so nothing is inverted
beyond the isomorphisms and `F ↦ F^a` is an equivalence.

## Main definitions

* `TauCeti.Almost.BasicSetup.sheafAlmostZero`: the property of a sheaf of being almost zero.
* `TauCeti.Almost.Sheaf`: the category of sheaves of almost `V`-modules.
* `TauCeti.Almost.Sheaf.toAlmost`: the localization functor `F ↦ F^a`.
* `TauCeti.Almost.Sheaf.classicalEquiv`: for the classical setup, sheaves of `V`-modules are
  equivalent to sheaves of almost `V`-modules.

## Main results

* `TauCeti.Almost.BasicSetup.sheafAlmostZero_iff_smul_id_eq_zero`: a sheaf is almost zero iff every
  element of `m` acts on it by zero.
* `TauCeti.Almost.BasicSetup.sheafAlmostZero_isSerreClass`: almost zero sheaves form a Serre class.
* `TauCeti.Almost.Sheaf.isZero_toAlmost_obj_iff`: `F^a` is zero iff `F` is almost zero.
* `TauCeti.Almost.Sheaf.mono_toAlmost_map_iff`: `f^a` is a monomorphism iff the kernel of `f` is
  almost zero on every object.
* `TauCeti.Almost.Sheaf.isEquivalence_toAlmost_classical`: for the classical setup, `toAlmost` is an
  equivalence.
* `TauCeti.Almost.Sheaf.isZero_of_ideal_eq_bot`: for the zero setup `(V, 0)` every sheaf of almost
  modules is zero.

## References

* O. Gabber, L. Ramero, *Almost ring theory*, §3.3.

The localization, its instances, the criteria for morphisms and the classical and zero setups are
modelled on the category of almost modules `TauCeti.Almost.Module` in
`TauCeti/RingTheory/Almost/Module/Basic.lean`, adapted here from modules to sheaves of modules.
-/

public section

universe v u

open CategoryTheory Limits

namespace TauCeti

namespace Almost.BasicSetup

variable {V : Type u} [CommRing V] (S : BasicSetup V) {C : Type*} [Category* C]
  (J : GrothendieckTopology C)

/-- A sheaf of `V`-modules is almost zero if its sections over every object form an almost zero
module. -/
def sheafAlmostZero : ObjectProperty (Sheaf J (ModuleCat.{v} V)) :=
  fun F ↦ ∀ U, S.IsAlmostZero (F.obj.obj U)

variable {J}

@[simp]
theorem sheafAlmostZero_iff {F : Sheaf J (ModuleCat.{v} V)} :
    S.sheafAlmostZero J F ↔ ∀ U, S.IsAlmostZero (F.obj.obj U) :=
  Iff.rfl

/-- A sheaf of `V`-modules is almost zero iff every element of the ideal of the setup acts on it by
zero. -/
theorem sheafAlmostZero_iff_smul_id_eq_zero {F : Sheaf J (ModuleCat.{v} V)} :
    S.sheafAlmostZero J F ↔ ∀ r ∈ S.ideal, r • 𝟙 F = 0 := by
  simp only [sheafAlmostZero_iff, isAlmostZero_iff]
  constructor
  · intro h r hr
    ext U x
    simpa [Sheaf.Hom.smul_hom, NatTrans.app_smul, ModuleCat.hom_smul] using h U r hr x
  · intro h U r hr x
    simpa [Sheaf.Hom.smul_hom, NatTrans.app_smul, ModuleCat.hom_smul] using
      ConcreteCategory.congr_hom (congrArg (fun f : F ⟶ F ↦ f.hom.app U) (h r hr)) x

variable (J)

/-- **Almost zero sheaves form a Serre class** of the abelian category of sheaves of
`V`-modules. -/
instance sheafAlmostZero_isSerreClass [HasSheafify J (ModuleCat.{v} V)] :
    (S.sheafAlmostZero J).IsSerreClass := by
  have : S.sheafAlmostZero J =
      fun F : Sheaf J (ModuleCat.{v} V) ↦ ∀ r ∈ S.ideal, r • 𝟙 F = 0 :=
    funext fun _ ↦ propext S.sheafAlmostZero_iff_smul_id_eq_zero
  rw [this]
  exact S.isIdempotentElem.isSerreClass_smul_id_eq_zero

variable {J}

/-- For the classical setup, a sheaf of `V`-modules is almost zero iff it is zero. -/
theorem sheafAlmostZero_classical_iff {F : Sheaf J (ModuleCat.{v} V)} :
    (classical V).sheafAlmostZero J F ↔ IsZero F := by
  rw [sheafAlmostZero_iff_smul_id_eq_zero, IsZero.iff_id_eq_zero, classical_ideal]
  exact ⟨fun h ↦ by simpa using h 1 trivial, fun h r _ ↦ by rw [h, smul_zero]⟩

variable (J)

/-- For the classical setup, the isomorphisms modulo almost zero sheaves are exactly the
isomorphisms of sheaves of `V`-modules. -/
@[simp]
theorem isoModSerre_sheafAlmostZero_classical [HasSheafify J (ModuleCat.{v} V)] :
    ((classical V).sheafAlmostZero J).isoModSerre =
      MorphismProperty.isomorphisms (Sheaf J (ModuleCat.{v} V)) := by
  refine le_antisymm (fun F G f hf ↦ ?_) (fun F G f (hf : IsIso f) ↦ ?_)
  · rw [ObjectProperty.isoModSerre_iff, ObjectProperty.monoModSerre_iff,
      ObjectProperty.epiModSerre_iff, sheafAlmostZero_classical_iff,
      sheafAlmostZero_classical_iff] at hf
    have := Preadditive.mono_of_isZero_kernel f hf.1
    have := Preadditive.epi_of_isZero_cokernel f hf.2
    exact isIso_of_mono_of_epi f
  · exact ObjectProperty.isoModSerre_of_isIso _ f

end Almost.BasicSetup

namespace Almost

variable {V : Type u} [CommRing V] (S : BasicSetup V) {C : Type*} [Category* C]
  (J : GrothendieckTopology C) [HasSheafify J (ModuleCat.{v} V)]

/-- The category of **sheaves of almost `V`-modules** on a site, for a basic setup `S = (V, m)`
(Gabber–Ramero §3.3): the Serre quotient of the sheaves of `V`-modules by the almost zero
sheaves. -/
def Sheaf : Type _ :=
  (S.sheafAlmostZero J : ObjectProperty
    (CategoryTheory.Sheaf J (ModuleCat.{v} V))).isoModSerre.Localization

namespace Sheaf

noncomputable instance : Category (Sheaf.{v} S J) :=
  inferInstanceAs (Category (S.sheafAlmostZero J).isoModSerre.Localization)

/-- The **almostification** functor `F ↦ F^a`, the localization functor from sheaves of
`V`-modules to sheaves of almost `V`-modules. -/
noncomputable def toAlmost : CategoryTheory.Sheaf J (ModuleCat.{v} V) ⥤ Sheaf.{v} S J :=
  (S.sheafAlmostZero J).isoModSerre.Q

instance isLocalization_toAlmost :
    (toAlmost.{v} S J).IsLocalization (S.sheafAlmostZero J).isoModSerre :=
  inferInstanceAs ((S.sheafAlmostZero J).isoModSerre.Q.IsLocalization _)

/-- The preadditive structure on sheaves of almost modules, for which `toAlmost` is additive. -/
noncomputable instance : Preadditive (Sheaf.{v} S J) :=
  Localization.preadditive (toAlmost S J) (S.sheafAlmostZero J).isoModSerre

instance : (toAlmost.{v} S J).Additive :=
  Localization.functor_additive (toAlmost S J) (S.sheafAlmostZero J).isoModSerre

/-- **Sheaves of almost modules form an abelian category.** -/
noncomputable instance instAbelian : Abelian (Sheaf.{v} S J) :=
  ObjectProperty.SerreClassLocalization.abelian (toAlmost S J) (S.sheafAlmostZero J)

/-- The `V`-linear structure on sheaves of almost modules, for which `toAlmost` is `V`-linear. -/
noncomputable instance : Linear V (Sheaf.{v} S J) :=
  Localization.linear V (toAlmost S J) (S.sheafAlmostZero J).isoModSerre

instance : (toAlmost.{v} S J).Linear V :=
  Localization.functor_linear V (toAlmost S J) (S.sheafAlmostZero J).isoModSerre

instance : PreservesFiniteLimits (toAlmost.{v} S J) :=
  ObjectProperty.SerreClassLocalization.preservesFiniteLimits (toAlmost S J) (S.sheafAlmostZero J)

instance : PreservesFiniteColimits (toAlmost.{v} S J) :=
  ObjectProperty.SerreClassLocalization.preservesFiniteColimits (toAlmost S J)
    (S.sheafAlmostZero J)

instance : (toAlmost.{v} S J).EssSurj :=
  Localization.essSurj (toAlmost S J) (S.sheafAlmostZero J).isoModSerre

variable {J} {F G : CategoryTheory.Sheaf J (ModuleCat.{v} V)}

/-- `F^a` is zero iff `F` is almost zero. -/
@[simp]
theorem isZero_toAlmost_obj_iff (F : CategoryTheory.Sheaf J (ModuleCat.{v} V)) :
    IsZero ((toAlmost S J).obj F) ↔ S.sheafAlmostZero J F :=
  ObjectProperty.SerreClassLocalization.isZero_obj_iff (toAlmost S J) (S.sheafAlmostZero J) F

/-- `f^a` is an isomorphism iff `f` is an isomorphism modulo almost zero sheaves. -/
@[simp]
theorem isIso_toAlmost_map_iff (f : F ⟶ G) :
    IsIso ((toAlmost S J).map f) ↔ (S.sheafAlmostZero J).isoModSerre f :=
  ObjectProperty.SerreClassLocalization.isIso_map_iff (toAlmost S J) (S.sheafAlmostZero J) f

/-- `f^a` is a monomorphism iff the kernel of `f` is almost zero on every object. -/
@[simp]
theorem mono_toAlmost_map_iff (f : F ⟶ G) :
    Mono ((toAlmost S J).map f) ↔ ∀ U, S.IsAlmostZero (LinearMap.ker (f.hom.app U).hom) := by
  rw [ObjectProperty.SerreClassLocalization.mono_map_iff (toAlmost S J) (S.sheafAlmostZero J),
    ObjectProperty.monoModSerre_iff, S.sheafAlmostZero_iff]
  refine forall_congr' fun U ↦ ?_
  let E := sheafToPresheaf J (ModuleCat.{v} V) ⋙ (evaluation _ _).obj U
  exact (S.almostZero_iff _).symm.trans <|
    (S.almostZero.prop_iff_of_iso
      (PreservesKernel.iso E f ≪≫ ModuleCat.kernelIsoKer (f.hom.app U))).trans
      (S.almostZero_iff _)

/-- `f^a` is an epimorphism iff the cokernel sheaf of `f` is almost zero. -/
@[simp]
theorem epi_toAlmost_map_iff (f : F ⟶ G) :
    Epi ((toAlmost S J).map f) ↔ S.sheafAlmostZero J (cokernel f) :=
  (ObjectProperty.SerreClassLocalization.epi_map_iff (toAlmost S J) (S.sheafAlmostZero J) f).trans
    (ObjectProperty.epiModSerre_iff _ f)

/-- `f^a` is zero iff the image sheaf of `f` is almost zero. -/
@[simp]
theorem toAlmost_map_eq_zero_iff (f : F ⟶ G) :
    (toAlmost S J).map f = 0 ↔ S.sheafAlmostZero J (Abelian.image f) :=
  ObjectProperty.SerreClassLocalization.map_eq_zero_iff (toAlmost S J) (S.sheafAlmostZero J) f

/-- For the zero setup `(V, 0)`, every sheaf of almost modules is zero. -/
theorem isZero_of_ideal_eq_bot (hS : S.ideal = ⊥) (X : Sheaf.{v} S J) : IsZero X := by
  refine ((isZero_toAlmost_obj_iff S _).mpr ?_).of_iso ((toAlmost S J).objObjPreimageIso X).symm
  simp [BasicSetup.isAlmostZero_iff, hS]

/-! ### The classical setup -/

variable (J)

/-- For the classical setup `(V, V)`, almostification of sheaves is an equivalence. -/
instance isEquivalence_toAlmost_classical :
    (toAlmost.{v} (BasicSetup.classical V) J).IsEquivalence :=
  Functor.IsLocalization.isEquivalence_of_le_isomorphisms _
    ((BasicSetup.classical V).sheafAlmostZero J).isoModSerre
    (BasicSetup.isoModSerre_sheafAlmostZero_classical J).le

/-- For the classical setup `(V, V)`, almostification is an equivalence between sheaves of
`V`-modules and sheaves of almost `V`-modules. -/
noncomputable def classicalEquiv :
    CategoryTheory.Sheaf J (ModuleCat.{v} V) ≌ Sheaf.{v} (BasicSetup.classical V) J :=
  (toAlmost (BasicSetup.classical V) J).asEquivalence

@[simp]
theorem classicalEquiv_functor :
    (classicalEquiv.{v} (V := V) J).functor = toAlmost (BasicSetup.classical V) J :=
  (rfl)

end Sheaf

end Almost

end TauCeti
