/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian
public import TauCeti.CategoryTheory.Abelian.SerreClass.Linear
public import TauCeti.CategoryTheory.Sites.Linear
public import TauCeti.RingTheory.Almost.BasicSetup

/-!
# The Serre class of almost zero sheaves

Let `S = (V, m)` be a basic setup. A sheaf of `V`-modules on a site is *almost zero* if the module
of sections over every object is almost zero, that is, killed by the ideal `m`. The almost zero
sheaves form a Serre class of the abelian category of sheaves of `V`-modules; the Serre quotient by
this class is the category of sheaves of almost `V`-modules.

A quotient of a sheaf need not be surjective on sections, so the statement does not follow
sectionwise from the one for modules. It is deduced from a statement in any `R`-linear abelian
category, `IsIdempotentElem.isSerreClass_smul_id_eq_zero`.

## Main definitions

* `TauCeti.Almost.BasicSetup.sheafAlmostZero`: the property of a sheaf of being almost zero.

## Main results

* `TauCeti.Almost.BasicSetup.sheafAlmostZero_iff_smul_id_eq_zero`: a sheaf is almost zero iff every
  element of `m` acts on it by zero.
* `TauCeti.Almost.BasicSetup.sheafAlmostZero_isSerreClass`: almost zero sheaves form a Serre class.

## References

* O. Gabber, L. Ramero, *Almost ring theory*, §3.3.
-/

public section

universe v u

open CategoryTheory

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

end Almost.BasicSetup

end TauCeti
