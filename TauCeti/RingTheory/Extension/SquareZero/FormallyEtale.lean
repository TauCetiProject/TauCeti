/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.RingTheory.Extension.SquareZero.Basic
public import TauCeti.RingTheory.Ideal.Cotangent.Basic

import Mathlib.RingTheory.Etale.Field

/-!
# Unique natural lifts of formally étale algebras along square-zero extensions

Unique natural lifts of `A`-algebra maps `K →ₐ[A] B` from a formally étale `A`-algebra `K` along
square-zero extensions (`TauCeti.SquareZeroExtension`) and squared-kernel thickenings
`R ⧸ (ker θ)² →ₐ[A] B` (`AlgHom.kerSquareLift`).

## Main definitions and results

* `TauCeti.existsUnique_lift_of_sq_ker_eq_bot`: unique lift along surjections with `(ker π)² = ⊥`.
* `TauCeti.SquareZeroExtension.existsUnique_lift_of_formallyEtale`, `liftOfFormallyEtale`,
  `π_comp_liftOfFormallyEtale`, `liftOfFormallyEtale_unique`, `comp_liftOfFormallyEtale`,
  `existsUnique_lift_of_isSeparable`: unique natural lifts along a `SquareZeroExtension`.
* `TauCeti.sq_ker_kerSquareLift`, `TauCeti.existsUnique_lift_kerSquareLift`: square-zero kernel and
  unique lifts along `θ.kerSquareLift : R ⧸ (ker θ)² →ₐ[A] B`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file
  `src/Lib/PadicComparison/HodgeTate/GenericFibre.lean`
  (`New.Variety.PadicTest.existsUnique_lift_thickening`, `New.Variety.PadicTest.uniqueLift`,
  `New.Variety.PadicTest.mapThickening_uniqueLift`); Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

noncomputable section

namespace TauCeti

section General

variable {A B K : Type*} [CommRing A] [CommRing B] [Algebra A B] [CommRing K] [Algebra A K]

/-- Every `A`-algebra map from a formally étale `A`-algebra `K` into `B` lifts uniquely along any
surjective `A`-algebra map `π : E →ₐ[A] B` whose kernel has square zero. -/
theorem existsUnique_lift_of_sq_ker_eq_bot [Algebra.FormallyEtale A K] {E : Type*} [CommRing E]
    [Algebra A E] (π : E →ₐ[A] B) (hπ : Function.Surjective π)
    (hsq : RingHom.ker π ^ 2 = ⊥) (s : K →ₐ[A] B) :
    ∃! ρ : K →ₐ[A] E, π.comp ρ = s := by
  let e := Ideal.quotientKerAlgEquivOfSurjective hπ
  have he_mk (y : E) : e (Ideal.Quotient.mk (RingHom.ker π) y) = π y := rfl
  have hiff (ρ : K →ₐ[A] E) : π.comp ρ = s ↔
      (Ideal.Quotient.mkₐ A (RingHom.ker π)).comp ρ = e.symm.toAlgHom.comp s := by
    refine ⟨fun h ↦ AlgHom.ext fun x ↦ e.injective ?_, fun h ↦ AlgHom.ext fun x ↦ ?_⟩
    · rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, he_mk, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, e.apply_symm_apply]
      exact DFunLike.congr_fun h x
    · have hx := congrArg e (DFunLike.congr_fun h x)
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, he_mk, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, e.apply_symm_apply] at hx
      exact hx
  simp_rw [hiff]
  exact (Algebra.FormallyEtale.comp_bijective (R := A) (A := K)
    (RingHom.ker π) hsq).existsUnique (e.symm.toAlgHom.comp s)

end General

section SquareZero

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module B M]

section CommRing

variable {K : Type*} [CommRing K] [Algebra A K] [Algebra.FormallyEtale A K]

/-- Unique lift of `s : K →ₐ[A] B` along `E.π : E.Ring →ₐ[A] B` for formally étale `K`. -/
theorem SquareZeroExtension.existsUnique_lift_of_formallyEtale
    (E : SquareZeroExtension A B M) (s : K →ₐ[A] B) :
    ∃! ρ : K →ₐ[A] E.Ring, E.π.comp ρ = s :=
  existsUnique_lift_of_sq_ker_eq_bot E.π E.π_surjective E.sq_ker_π s

/-- The unique lift `K →ₐ[A] E.Ring` of `s : K →ₐ[A] B` along a square-zero extension `E`. -/
def SquareZeroExtension.liftOfFormallyEtale (E : SquareZeroExtension A B M) (s : K →ₐ[A] B) :
    K →ₐ[A] E.Ring := (E.existsUnique_lift_of_formallyEtale s).choose

/-- Composing `E.liftOfFormallyEtale s` with `E.π` recovers `s`. -/
@[simp] theorem SquareZeroExtension.π_comp_liftOfFormallyEtale (E : SquareZeroExtension A B M)
    (s : K →ₐ[A] B) : E.π.comp (E.liftOfFormallyEtale s) = s :=
  (E.existsUnique_lift_of_formallyEtale s).choose_spec.left

/-- Evaluation of `E.π` on `E.liftOfFormallyEtale s x`. -/
@[simp] theorem SquareZeroExtension.π_liftOfFormallyEtale (E : SquareZeroExtension A B M)
    (s : K →ₐ[A] B) (x : K) : E.π (E.liftOfFormallyEtale s x) = s x :=
  DFunLike.congr_fun (E.π_comp_liftOfFormallyEtale s) x

/-- Any `A`-algebra map `ρ : K →ₐ[A] E.Ring` lifting `s` equals `E.liftOfFormallyEtale s`. -/
theorem SquareZeroExtension.liftOfFormallyEtale_unique (E : SquareZeroExtension A B M)
    {s : K →ₐ[A] B} {ρ : K →ₐ[A] E.Ring} (hρ : E.π.comp ρ = s) :
    ρ = E.liftOfFormallyEtale s := (E.existsUnique_lift_of_formallyEtale s).choose_spec.right ρ hρ

/-- **Naturality of formally étale lifts.** A commutative square `(fE, fB)` between square-zero
extensions carries `E₁.liftOfFormallyEtale s` to `E₂.liftOfFormallyEtale (fB.comp s)`. -/
theorem SquareZeroExtension.comp_liftOfFormallyEtale {B₂ M₂ : Type*} [CommRing B₂] [Algebra A B₂]
    [AddCommGroup M₂] [Module B₂ M₂] (E₁ : SquareZeroExtension A B M)
    (E₂ : SquareZeroExtension A B₂ M₂) (fE : E₁.Ring →ₐ[A] E₂.Ring) (fB : B →ₐ[A] B₂)
    (hsq : E₂.π.comp fE = fB.comp E₁.π) (s : K →ₐ[A] B) :
    fE.comp (E₁.liftOfFormallyEtale s) = E₂.liftOfFormallyEtale (fB.comp s) :=
  E₂.liftOfFormallyEtale_unique <| by
    rw [← AlgHom.comp_assoc, hsq, AlgHom.comp_assoc, E₁.π_comp_liftOfFormallyEtale]

end CommRing

/-- Specialization to a separable field extension `K / F` where `F` is a localization of `A`
(for example `ℤ_p → ℚ_p → ℚ̄_p`): every `s : K →ₐ[A] B` lifts uniquely along `E.π`. -/
theorem SquareZeroExtension.existsUnique_lift_of_isSeparable {F K : Type*} [Field F] [Field K]
    [Algebra A F] [Algebra A K] [Algebra F K] [IsScalarTower A F K] {S : Submonoid A}
    [IsLocalization S F] [Algebra.IsSeparable F K] (E : SquareZeroExtension A B M)
    (s : K →ₐ[A] B) : ∃! ρ : K →ₐ[A] E.Ring, E.π.comp ρ = s := by
  have : Algebra.FormallyEtale A F := .of_isLocalization S
  have : Algebra.FormallyEtale F K := .of_isSeparable F K
  have : Algebra.FormallyEtale A K := .comp A F K
  exact E.existsUnique_lift_of_formallyEtale s

end SquareZero

section KerSquare

variable {A R B K : Type*} [CommRing A] [CommRing R] [CommRing B] [CommRing K]
  [Algebra A R] [Algebra A B] [Algebra A K]

/-- The kernel of `θ.kerSquareLift : R ⧸ (ker θ)² →ₐ[A] B` has square zero. -/
theorem sq_ker_kerSquareLift (θ : R →ₐ[A] B) :
    RingHom.ker θ.kerSquareLift ^ 2 = ⊥ := by
  set J := RingHom.ker θ.kerSquareLift
  rw [eq_bot_iff, pow_two J]
  refine Ideal.mul_le.mpr fun x hx y hy ↦ ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, sq]
  exact Ideal.mul_mem_mul ((AlgHom.kerSquareLift_mk θ r).symm.trans hx)
    ((AlgHom.kerSquareLift_mk θ s).symm.trans hy)

/-- Every `A`-algebra map from a formally étale `A`-algebra `K` into `B` lifts uniquely along
`θ.kerSquareLift : R ⧸ (ker θ)² →ₐ[A] B` for any surjective `θ : R →ₐ[A] B`. -/
theorem existsUnique_lift_kerSquareLift [Algebra.FormallyEtale A K] (θ : R →ₐ[A] B)
    (hθ : Function.Surjective θ) (s : K →ₐ[A] B) :
    ∃! ρ : K →ₐ[A] R ⧸ RingHom.ker (θ : R →+* B) ^ 2, θ.kerSquareLift.comp ρ = s :=
  existsUnique_lift_of_sq_ker_eq_bot θ.kerSquareLift
    (fun b ↦ let ⟨r, hr⟩ := hθ b; ⟨Ideal.Quotient.mk _ r, (AlgHom.kerSquareLift_mk θ r).trans hr⟩)
    (sq_ker_kerSquareLift θ) s

end KerSquare

end TauCeti
