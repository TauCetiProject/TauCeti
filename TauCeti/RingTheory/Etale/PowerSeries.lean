/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Smooth.AdicCompletion
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.Unramified.AdicCompletion

/-!
# Power series deformations along formally étale algebras

Let `R → S → T` be a tower of commutative rings. An `R`-algebra map `θ : T → B⟦X⟧` whose constant
term is a given map `T → B` is a formal one-parameter deformation of that map; its coefficients
form a Hasse–Schmidt derivation of infinite order. When `B = T` and the constant term is the
identity, `θ` is the Taylor expansion of a family of higher derivations of `T`.

If `T` is formally unramified over `S`, such a deformation is determined by its restriction to `S`
(`Algebra.FormallyUnramified.powerSeries_algHom_ext`): two deformations agreeing on `S` agree
modulo `X`, and `B⟦X⟧` is separated for the `X`-adic topology. If `T` is formally étale over `S`,
then for every `T`-algebra `B`, a deformation `φ : S → B⟦X⟧` of the composite `S → T → B` extends
to a deformation of `T → B` (`Algebra.FormallyEtale.extendPowerSeries`), by formal smoothness and
the `X`-adic completeness of `B⟦X⟧`.

The motivating case is a coordinate: if `T` is formally étale over `R[X]` through `X ↦ x`, the
substitution `p ↦ p (x + X)` extends to an integral Taylor map `T → T⟦X⟧`. Its coefficients are
integral versions of the divided derivatives `(d / dx)ⁿ / n!`, which are therefore defined without
dividing by factorials; this is how the divided derivatives of an étale coordinate are seen to be
integral.

## Main declarations

* `Algebra.FormallyUnramified.powerSeries_algHom_ext`: two `R`-algebra maps `T → B⟦X⟧` from a
  formally unramified `S`-algebra that agree on `S` and have the same constant terms are equal.
* `Algebra.FormallyEtale.extendPowerSeries`: the extension of a deformation `S → B⟦X⟧` of the
  composite `S → T → B` to a deformation `T → B⟦X⟧` of `T → B`, for `T` formally étale over `S`,
  with `Algebra.FormallyEtale.extendPowerSeries_algebraMap` and
  `Algebra.FormallyEtale.constantCoeff_extendPowerSeries`.
* `Algebra.FormallyEtale.apply_eq_map_extendPowerSeries`: for a ring homomorphism `h : B → B'`,
  every deformation `T → B'⟦X⟧` of the composite `T → B → B'` which agrees on `S` with the image
  of the deformation of `S` is the image of the extension.

## References

* P. Vojta, *Jets via Hasse–Schmidt derivations*, in *Diophantine geometry*, CRM Series 4,
  Ed. Norm., Pisa (2007), 335–361, for Hasse–Schmidt derivations and their behaviour under étale
  maps.
-/

public section

open PowerSeries

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R T] [Algebra S T]

namespace Algebra.FormallyUnramified

/-- **Deformations of a formally unramified algebra are determined on the base.** If `T` is
formally unramified over `S`, two `R`-algebra maps `T → B⟦X⟧` that agree on the image of `S` and
have the same constant terms are equal. -/
theorem powerSeries_algHom_ext [FormallyUnramified S T] {B : Type*} [CommRing B] [Algebra R B]
    {g₁ g₂ : T →ₐ[R] B⟦X⟧} (hS : ∀ s, g₁ (algebraMap S T s) = g₂ (algebraMap S T s))
    (h₀ : ∀ t, constantCoeff (g₁ t) = constantCoeff (g₂ t)) : g₁ = g₂ :=
  AlgHom.toRingHom_injective <|
    ringHom_ext (K := Ideal.span {X}) (RingHom.ext hS) fun t ↦ mk_span_X_eq_iff.mpr (h₀ t)

end Algebra.FormallyUnramified

namespace Algebra.FormallyEtale

variable [Algebra R S] [IsScalarTower R S T] [FormallyEtale S T]
  {B : Type*} [CommRing B] [Algebra R B] [Algebra T B] (φ : S →ₐ[R] B⟦X⟧)
  (hφ : ∀ s, constantCoeff (φ s) = algebraMap T B (algebraMap S T s))

include hφ in
private theorem exists_extendPowerSeries :
    ∃ θ : T →ₐ[R] B⟦X⟧, (∀ s, θ (algebraMap S T s) = φ s) ∧
      ∀ t, constantCoeff (θ t) = algebraMap T B t := by
  -- View `B⟦X⟧` as an `S`-algebra through `φ`; modulo `X` it is `B` with the `S`-structure
  -- coming from `S → T → B`.
  let : Algebra S B⟦X⟧ := φ.toRingHom.toAlgebra
  have : IsScalarTower R S B⟦X⟧ := .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  let f : T →ₐ[S] B⟦X⟧ ⧸ Ideal.span {X} :=
    { (Ideal.Quotient.mk (Ideal.span {X})).comp (C.comp (algebraMap T B)) with
      commutes' := fun s ↦ by
        have hs : algebraMap S (B⟦X⟧ ⧸ Ideal.span {X}) s = Ideal.Quotient.mk _ (φ s) := by
          rw [IsScalarTower.algebraMap_apply S B⟦X⟧, Ideal.Quotient.algebraMap_eq,
            RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp [hs, mk_span_X_eq_iff, hφ] }
  obtain ⟨θ, hθ⟩ := FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  refine ⟨θ.restrictScalars R, θ.commutes, fun t ↦ ?_⟩
  have h := mk_span_X_eq_iff.mp (AlgHom.congr_fun hθ t)
  rwa [RingHom.comp_apply, constantCoeff_C] at h

/-- Let `T` be a formally étale `S`-algebra and `B` a `T`-algebra. The extension of a deformation
`φ : S → B⟦X⟧` of the composite `S → T → B` to a deformation of the structure map `T → B`: the
`R`-algebra map `T → B⟦X⟧` with constant term `T → B` which agrees with `φ` on `S`. By
`Algebra.FormallyEtale.eq_extendPowerSeries` it is the only such map. For `B = T` it is a
deformation of the identity of `T`. -/
noncomputable def extendPowerSeries : T →ₐ[R] B⟦X⟧ :=
  (exists_extendPowerSeries φ hφ).choose

/-- The extension of `φ` agrees with `φ` on the image of `S`. -/
@[simp]
theorem extendPowerSeries_algebraMap (s : S) :
    extendPowerSeries φ hφ (algebraMap S T s) = φ s :=
  (exists_extendPowerSeries φ hφ).choose_spec.1 s

/-- The extension of `φ` is a deformation of the structure map `T → B`. -/
@[simp]
theorem constantCoeff_extendPowerSeries (t : T) :
    constantCoeff (extendPowerSeries φ hφ t) = algebraMap T B t :=
  (exists_extendPowerSeries φ hφ).choose_spec.2 t

/-- The extension of `φ` is the only deformation of the structure map `T → B` agreeing with `φ`
on `S`. -/
theorem eq_extendPowerSeries {θ : T →ₐ[R] B⟦X⟧} (hS : ∀ s, θ (algebraMap S T s) = φ s)
    (h₀ : ∀ t, constantCoeff (θ t) = algebraMap T B t) : θ = extendPowerSeries φ hφ :=
  FormallyUnramified.powerSeries_algHom_ext (fun s ↦ by rw [hS, extendPowerSeries_algebraMap])
    fun t ↦ by rw [h₀, constantCoeff_extendPowerSeries]

/-- **Naturality of the extension.** For a ring homomorphism `h : B → B'`, a deformation
`g : T → B'⟦X⟧` of the composite `T → B → B'` which agrees on `S` with the image of `φ` is the
image of the extension of `φ` under `h` applied to the coefficients. -/
theorem apply_eq_map_extendPowerSeries {B' : Type*} [CommRing B'] (h : B →+* B')
    {g : T →+* B'⟦X⟧} (hS : ∀ s, g (algebraMap S T s) = map h (φ s))
    (h₀ : ∀ t, constantCoeff (g t) = h (algebraMap T B t)) (t : T) :
    g t = map h (extendPowerSeries φ hφ t) := by
  have key : g = (map h).comp (extendPowerSeries φ hφ).toRingHom :=
    FormallyUnramified.ringHom_ext (R := S) (K := Ideal.span {X})
      (RingHom.ext fun s ↦ by simp [hS])
      fun t ↦ mk_span_X_eq_iff.mpr <| by
        simp [h₀, ← coeff_zero_eq_constantCoeff_apply (map h _), coeff_map]
  simp [key]

end Algebra.FormallyEtale
