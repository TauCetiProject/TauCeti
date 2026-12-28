/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.Completed

/-!
# The graded product rule on completed differential forms

Products are indexed by an equality of degrees, so both terms in the Leibniz rule
land in the same module of completed forms.
-/

public noncomputable section

open scoped KaehlerDifferential

namespace TauCeti.KaehlerDeRham

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (p : ℕ)
  {i j n : ℕ} (h : i + j = n)

/-- Wedge product with a specified output degree. -/
@[expose] def wedgeAt :
    (⋀[S]^i Ω[S⁄R]) →ₗ[S] (⋀[S]^j Ω[S⁄R]) →ₗ[S] (⋀[S]^n Ω[S⁄R]) := by
  subst n
  exact exteriorPower.wedge S Ω[S⁄R] i j

theorem coe_wedgeAt (x : ⋀[S]^i Ω[S⁄R]) (y : ⋀[S]^j Ω[S⁄R]) :
    (wedgeAt R S h x y : ExteriorAlgebra S Ω[S⁄R]) = (x : ExteriorAlgebra S Ω[S⁄R]) * y := by
  subst n
  rfl

/-- Wedge product on completed forms with a specified output degree. -/
@[expose] def completedWedgeAt :
    completedForms R S p i →ₗ[S] completedForms R S p j →ₗ[S] completedForms R S p n :=
  AdicCompletion.mapBilinear (Submodule.fg_span_singleton (p : S)) (wedgeAt R S h)

@[simp] theorem completedWedgeAt_rfl :
    completedWedgeAt R S p (i := i) (j := j) rfl = completedWedge R S p i j := rfl

@[simp] theorem completedWedgeAt_of (x : ⋀[S]^i Ω[S⁄R]) (y : ⋀[S]^j Ω[S⁄R]) :
    completedWedgeAt R S p h (completeForm R S p i x) (completeForm R S p j y) =
      completeForm R S p n (wedgeAt R S h x y) :=
  AdicCompletion.mapBilinear_of _ _ _ _

/-- The Leibniz formula in individual exterior powers. -/
theorem degreeDifferential_wedgeAt (x : ⋀[S]^i Ω[S⁄R]) (y : ⋀[S]^j Ω[S⁄R]) :
    degreeDifferential R S n (wedgeAt R S h x y) =
      wedgeAt R S ((Nat.succ_add i j).trans (congrArg Nat.succ h))
        (degreeDifferential R S i x) y +
      (-1 : S) ^ i • wedgeAt R S ((Nat.add_succ i j).trans (congrArg Nat.succ h))
        x (degreeDifferential R S j y) := by
  apply Subtype.ext
  rw [coe_degreeDifferential, coe_wedgeAt, Submodule.coe_add, Submodule.coe_smul,
    coe_wedgeAt, coe_wedgeAt, coe_degreeDifferential, coe_degreeDifferential]
  exact extDeriv_mul_of_mem_exteriorPower x.property y

/-- Two separately additive operations into completed forms agree once they agree
on pairs of ordinary forms. -/
theorem completedForms_ext₂ {f g : completedForms R S p i → completedForms R S p j →
      completedForms R S p n}
    (hf : ∀ a b c, f (a + b) c = f a c + f b c)
    (hf' : ∀ a b c, f a (b + c) = f a b + f a c)
    (hg : ∀ a b c, g (a + b) c = g a c + g b c)
    (hg' : ∀ a b c, g a (b + c) = g a b + g a c)
    (he : ∀ x y, f (completeForm R S p i x) (completeForm R S p j y) =
      g (completeForm R S p i x) (completeForm R S p j y)) :
    ∀ x y, f x y = g x y := by
  intro x y
  refine completedForms_ext R S p i n (f := fun a ↦ f a y) (g := fun a ↦ g a y)
    (fun a b ↦ hf a b y) (fun a b ↦ hg a b y) (fun m ↦ ?_) x
  exact completedForms_ext R S p j n (hf' _) (hg' _) (he m) y

/-- The completed differential is a graded derivation. -/
theorem completedDifferential_wedgeAt
    (x : completedForms R S p i) (y : completedForms R S p j) :
    completedDifferential R S p n (completedWedgeAt R S p h x y) =
      completedWedgeAt R S p ((Nat.succ_add i j).trans (congrArg Nat.succ h))
        (completedDifferential R S p i x) y +
      (-1 : S) ^ i • completedWedgeAt R S p ((Nat.add_succ i j).trans (congrArg Nat.succ h))
        x (completedDifferential R S p j y) := by
  revert x y
  apply completedForms_ext₂ R S p
  · intros
    rw [map_add, LinearMap.add_apply, map_add]
  · intros
    rw [map_add, map_add]
  · intros
    simp only [map_add, LinearMap.add_apply, smul_add]
    rw [add_add_add_comm]
  · intros
    simp only [map_add, smul_add]
    rw [add_add_add_comm]
  · intros
    rw [completedWedgeAt_of, completedDifferential_of, completedDifferential_of,
      completedDifferential_of, completedWedgeAt_of, completedWedgeAt_of,
      degreeDifferential_wedgeAt, map_add, _root_.map_smul]

end TauCeti.KaehlerDeRham
