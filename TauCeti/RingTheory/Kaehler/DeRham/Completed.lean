/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import TauCeti.RingTheory.AdicCompletion.AdditiveMap
public import TauCeti.RingTheory.AdicCompletion.Bilinear
public import TauCeti.RingTheory.Kaehler.DeRham.Basic

/-!
# Termwise completion of differential forms

We complete the exterior powers of Kähler differentials at a natural number in the
coefficient algebra. The differential is additive and linear over the base ring. Completing
it as an additive map allows the same modules to carry the completed wedge products.
-/

public noncomputable section

open scoped KaehlerDifferential

namespace TauCeti.KaehlerDeRham

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (p n : ℕ)

/-- The ordinary de Rham differential on successive exterior powers. -/
@[expose] def degreeDifferential :
    (⋀[S]^n Ω[S⁄R]) →ₗ[R] (⋀[S]^(n + 1) Ω[S⁄R]) where
  toFun x := ⟨extDeriv R S x, extDeriv_mem_exteriorPower x.property⟩
  map_add' x y := Subtype.ext (_root_.map_add (extDeriv R S) x.val y.val)
  map_smul' r x := Subtype.ext (_root_.map_smul (extDeriv R S) r x.val)

theorem coe_degreeDifferential (x : ⋀[S]^n Ω[S⁄R]) :
    (degreeDifferential R S n x : ExteriorAlgebra S Ω[S⁄R]) = extDeriv R S x := rfl

theorem degreeDifferential_sq (x : ⋀[S]^n Ω[S⁄R]) :
    degreeDifferential R S (n + 1) (degreeDifferential R S n x) = 0 :=
  Subtype.ext (extDeriv_extDeriv _)

/-- The `p`-adic completion of the module of `n`-forms. -/
abbrev completedForms := AdicCompletion (Ideal.span {(p : S)}) (⋀[S]^n Ω[S⁄R])

/-- The canonical map from ordinary forms to their completion. -/
abbrev completeForm : (⋀[S]^n Ω[S⁄R]) →ₗ[S] completedForms R S p n :=
  AdicCompletion.of _ _

/-- The exterior differential on completed forms. -/
@[expose] def completedDifferential :
    completedForms R S p n →+ completedForms R S p (n + 1) :=
  AdicCompletion.mapAdditive S S p (degreeDifferential R S n).toAddMonoidHom

@[simp] theorem completedDifferential_of (x : ⋀[S]^n Ω[S⁄R]) :
    completedDifferential R S p n (completeForm R S p n x) =
      completeForm R S p (n + 1) (degreeDifferential R S n x) :=
  AdicCompletion.mapAdditive_of S S p _ x

theorem completedDifferential_sq (x : completedForms R S p n) :
    completedDifferential R S p (n + 1) (completedDifferential R S p n x) = 0 := by
  let := AdicCompletion.isAdicComplete (M := ↥(⋀[S]^(n + 1 + 1) Ω[S⁄R]))
    (Submodule.fg_span_singleton (p : S))
  have he : (completedDifferential R S p (n + 1)).comp (completedDifferential R S p n) = 0 := by
    apply AdicCompletion.addMonoidHom_ext_of_isDerivedComplete (S := S) .of_isAdicComplete
    intro m
    change completedDifferential R S p (n + 1)
      (completedDifferential R S p n (completeForm R S p n m)) = 0
    rw [completedDifferential_of, completedDifferential_of, degreeDifferential_sq, map_zero]
  exact DFunLike.congr_fun he x

variable (i j : ℕ)

/-- Exterior multiplication on completed forms. -/
@[expose] def completedWedge :
    completedForms R S p i →ₗ[S] completedForms R S p j →ₗ[S] completedForms R S p (i + j) :=
  AdicCompletion.mapBilinear (Submodule.fg_span_singleton (p : S))
    (exteriorPower.wedge S Ω[S⁄R] i j)

@[simp] theorem completedWedge_of (x : ⋀[S]^i Ω[S⁄R]) (y : ⋀[S]^j Ω[S⁄R]) :
    completedWedge R S p i j (completeForm R S p i x) (completeForm R S p j y) =
      completeForm R S p (i + j) (exteriorPower.wedge S Ω[S⁄R] i j x y) :=
  AdicCompletion.mapBilinear_of _ _ _ _

/-- Additive operations on completed forms may be compared on ordinary forms. -/
theorem completedForms_ext {f g : completedForms R S p i → completedForms R S p j}
    (hf : ∀ x y, f (x + y) = f x + f y) (hg : ∀ x y, g (x + y) = g x + g y)
    (h : ∀ m, f (completeForm R S p i m) = g (completeForm R S p i m)) :
    ∀ x, f x = g x := by
  let := AdicCompletion.isAdicComplete (M := ↥(⋀[S]^j Ω[S⁄R]))
    (Submodule.fg_span_singleton (p : S))
  have he : AddMonoidHom.mk' f hf = AddMonoidHom.mk' g hg :=
    AdicCompletion.addMonoidHom_ext_of_isDerivedComplete (S := S) .of_isAdicComplete h
  exact DFunLike.congr_fun he

/-- The completed differential remains linear over the base ring. -/
theorem completedDifferential_smul (r : R) (x : completedForms R S p n) :
    completedDifferential R S p n (algebraMap R S r • x) =
      algebraMap R S r • completedDifferential R S p n x := by
  refine completedForms_ext R S p n (n + 1)
    (f := fun m ↦ completedDifferential R S p n (algebraMap R S r • m))
    (g := fun m ↦ algebraMap R S r • completedDifferential R S p n m)
    (by intros; rw [smul_add, map_add]) (by intros; rw [map_add, smul_add]) ?_ x
  intro m
  rw [← _root_.map_smul, completedDifferential_of, completedDifferential_of,
    ← _root_.map_smul, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul,
    _root_.map_smul]

end TauCeti.KaehlerDeRham
