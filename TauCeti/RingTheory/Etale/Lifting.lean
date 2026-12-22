/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Extension.Basic
import Mathlib.RingTheory.Etale.Field

/-!
# Unique lifting for formally étale algebras

Combines `Algebra.FormallySmooth.liftOfSurjective` and `Algebra.FormallyUnramified.ext'` into a
single unique-lifting statement for formally étale algebras along surjective algebra homomorphisms
with nilpotent kernel, together with specializations to separable field extensions over a
localization and to squared-kernel thickenings `R ⧸ (ker θ)² →ₐ[A] B` (`AlgHom.kerSquareLift`).

## Main results

* `Algebra.FormallyEtale.existsUnique_lift_of_surjective`: every `A`-algebra map from a formally
  étale `A`-algebra `K` lifts uniquely along any surjective `A`-algebra map `π : B →ₐ[A] C` with
  nilpotent kernel.
* `Algebra.FormallyEtale.existsUnique_lift_of_isSeparable`: specialization to a separable field
  extension `K / F` over a localization `F` of `A` (such as `ℤ_p → ℚ_p → ℚ_p^alg`).
* `AlgHom.existsUnique_lift_kerSquareLift`: unique lifting along `θ.kerSquareLift` for any
  surjective `θ : R →ₐ[A] B`.
-/

public section

namespace Algebra.FormallyEtale

/-- Every `A`-algebra homomorphism from a formally étale `A`-algebra `K` lifts uniquely along any
surjective `A`-algebra homomorphism `π : B →ₐ[A] C` with nilpotent kernel. -/
theorem existsUnique_lift_of_surjective
    {A K B C : Type*} [CommRing A] [CommRing K] [Algebra A K] [Algebra.FormallyEtale A K]
    [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]
    (π : B →ₐ[A] C) (hπ : Function.Surjective π)
    (hI : IsNilpotent (RingHom.ker (π : B →+* C))) (s : K →ₐ[A] C) :
    ∃! ρ : K →ₐ[A] B, π.comp ρ = s := by
  let ρ := Algebra.FormallySmooth.liftOfSurjective s π hπ hI
  have hρ : π.comp ρ = s :=
    AlgHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply s π hπ hI)
  refine ⟨ρ, hρ, fun ρ' hρ' ↦
    Algebra.FormallyUnramified.ext' (π : B →+* C) hI ρ' ρ fun z ↦
      (AlgHom.congr_fun hρ' z).trans (AlgHom.congr_fun hρ z).symm⟩

/-- Specialization of `existsUnique_lift_of_surjective` to a separable field extension `K / F`
where `F` is a localization of `A` (for example `ℤ_p → ℚ_p → ℚ_p^alg`). -/
theorem existsUnique_lift_of_isSeparable
    {A F K B C : Type*} [CommRing A] [Field F] [Field K]
    [Algebra A F] [Algebra A K] [Algebra F K] [IsScalarTower A F K]
    {S : Submonoid A} [IsLocalization S F] [Algebra.IsSeparable F K]
    [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]
    (π : B →ₐ[A] C) (hπ : Function.Surjective π)
    (hI : IsNilpotent (RingHom.ker (π : B →+* C))) (s : K →ₐ[A] C) :
    ∃! ρ : K →ₐ[A] B, π.comp ρ = s := by
  have : Algebra.FormallyEtale A F := .of_isLocalization S
  have : Algebra.FormallyEtale F K := .of_isSeparable F K
  have : Algebra.FormallyEtale A K := .comp A F K
  exact existsUnique_lift_of_surjective π hπ hI s

end Algebra.FormallyEtale

namespace AlgHom

/-- Every `A`-algebra map from a formally étale `A`-algebra `K` into `B` lifts uniquely along
`θ.kerSquareLift : R ⧸ (ker θ)² →ₐ[A] B` for any surjective `θ : R →ₐ[A] B`. -/
theorem existsUnique_lift_kerSquareLift
    {A R B K : Type*} [CommRing A] [CommRing R] [CommRing B] [CommRing K]
    [Algebra A R] [Algebra A B] [Algebra A K] [Algebra.FormallyEtale A K]
    (θ : R →ₐ[A] B) (hθ : Function.Surjective θ) (s : K →ₐ[A] B) :
    ∃! ρ : K →ₐ[A] R ⧸ RingHom.ker (θ : R →+* B) ^ 2, θ.kerSquareLift.comp ρ = s :=
  Algebra.FormallyEtale.existsUnique_lift_of_surjective θ.kerSquareLift
    (fun b ↦ let ⟨r, hr⟩ := hθ b; ⟨Ideal.Quotient.mk _ r, (θ.kerSquareLift_mk r).trans hr⟩)
    ⟨2, by rw [← AlgHom.toRingHom_eq_coe, θ.ker_kerSquareLift, Ideal.cotangentIdeal_square,
      Ideal.zero_eq_bot]⟩ s

end AlgHom
