/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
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
category: the objects on which an idempotent ideal of `R` acts by zero form a Serre class.

## Main definitions

* `TauCeti.Almost.BasicSetup.sheafAlmostZero`: the property of a sheaf of being almost zero.

## Main results

* `TauCeti.Linear.isSerreClass_smul_id_eq_zero`: the objects killed by an idempotent ideal form a
  Serre class.
* `TauCeti.Almost.BasicSetup.sheafAlmostZero_iff_smul_id`: a sheaf is almost zero iff every
  element of `m` acts on it by zero.
* `TauCeti.Almost.BasicSetup.sheafAlmostZero_isSerreClass`: almost zero sheaves form a Serre class.

## References

* O. Gabber, L. Ramero, *Almost ring theory*, §3.3.
-/

public section

universe w v u

open CategoryTheory Limits
open scoped ZeroObject

namespace TauCeti

namespace Linear

variable {R A : Type*} [CommSemiring R] [Category* A] [Abelian A] [Linear R A]

/-- In an `R`-linear abelian category, the objects on which every element of an idempotent ideal
`I` of `R` acts by zero form a Serre class. -/
theorem isSerreClass_smul_id_eq_zero {I : Ideal R} (hI : IsIdempotentElem I) :
    ObjectProperty.IsSerreClass (fun X : A ↦ ∀ r ∈ I, r • 𝟙 X = 0) where
  exists_zero := ⟨0, isZero_zero A, fun _ _ ↦ (isZero_zero A).eq_of_src _ _⟩
  prop_of_mono {X Y} f _ hY r hr := by
    rw [← cancel_mono f, Linear.smul_comp, Category.id_comp, zero_comp, ← Category.comp_id f,
      ← Linear.comp_smul, hY r hr, comp_zero]
  prop_of_epi {X Y} f _ hX r hr := by
    rw [← cancel_epi f, Linear.comp_smul, Category.comp_id, comp_zero, ← Category.id_comp f,
      ← Linear.smul_comp, hX r hr, zero_comp]
  prop_X₂_of_shortExact {S} hS h₁ h₃ r hr := by
    rw [← hI.eq] at hr
    refine Submodule.mul_induction_on hr (fun a ha b hb ↦ ?_) fun x y hx hy ↦ by
      rw [add_smul, hx, hy, add_zero]
    have := hS.mono_f
    have hg : (b • 𝟙 S.X₂) ≫ S.g = 0 := by
      rw [Linear.smul_comp, Category.id_comp, ← Category.comp_id S.g, ← Linear.comp_smul,
        h₃ b hb, comp_zero]
    have hf : a • S.f = 0 := by
      rw [← Category.id_comp S.f, ← Linear.smul_comp, h₁ a ha, zero_comp]
    rw [mul_smul, ← hS.exact.lift_f _ hg, ← Linear.comp_smul, hf, comp_zero]

end Linear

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
theorem sheafAlmostZero_iff_smul_id {F : Sheaf J (ModuleCat.{v} V)} :
    S.sheafAlmostZero J F ↔ ∀ r ∈ S.ideal, r • 𝟙 F = 0 := by
  simp only [sheafAlmostZero_iff, isAlmostZero_iff]
  constructor
  · intro h r hr
    ext U x
    exact h U r hr x
  · intro h U r hr x
    exact ConcreteCategory.congr_hom (congrArg (fun f : F ⟶ F ↦ f.hom.app U) (h r hr)) x

variable (J)

/-- **Almost zero sheaves form a Serre class** of the abelian category of sheaves of
`V`-modules. -/
instance sheafAlmostZero_isSerreClass [HasSheafify J (ModuleCat.{v} V)] :
    (S.sheafAlmostZero J).IsSerreClass := by
  have : S.sheafAlmostZero J =
      fun F : Sheaf J (ModuleCat.{v} V) ↦ ∀ r ∈ S.ideal, r • 𝟙 F = 0 :=
    funext fun _ ↦ propext S.sheafAlmostZero_iff_smul_id
  rw [this]
  exact Linear.isSerreClass_smul_id_eq_zero S.isIdempotentElem

end Almost.BasicSetup

end TauCeti
