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

/-!
# Power series deformations along formally étale algebras

Let `R → S → T` be a tower of commutative rings. An `R`-algebra map `θ : T → B⟦X⟧` whose constant
term is a given map `T → B` is a formal one-parameter deformation of that map; its coefficients
form a Hasse–Schmidt derivation of infinite order. When `B = T` and the constant term is the
identity, `θ` is the Taylor expansion of a family of higher derivations of `T`.

If `T` is formally unramified over `S`, such a deformation is determined by its restriction to `S`
(`Algebra.FormallyUnramified.powerSeries_algHom_ext`): two deformations agreeing on `S` agree
modulo `X`, and `B⟦X⟧` is separated for the `X`-adic topology. If `T` is formally étale over `S`,
every deformation `φ : S → T⟦X⟧` of the structure map extends to a deformation of the identity
of `T` (`Algebra.FormallyEtale.extendPowerSeries`), by formal smoothness and the `X`-adic
completeness of `T⟦X⟧`.

The motivating case is a coordinate: if `T` is formally étale over `R[X]` through `X ↦ x`, the
substitution `p ↦ p (x + X)` extends to an integral Taylor map `T → T⟦X⟧`. Its coefficients are
integral versions of the divided derivatives `(d / dx)ⁿ / n!`, which are therefore defined without
dividing by factorials; this is how the divided derivatives of an étale coordinate are seen to be
integral.

## Main declarations

* `Algebra.FormallyUnramified.powerSeries_algHom_ext`: two `R`-algebra maps `T → B⟦X⟧` from a
  formally unramified `S`-algebra that agree on `S` and have the same constant terms are equal.
* `Algebra.FormallyEtale.extendPowerSeries`: the extension of a deformation `S → T⟦X⟧` of the
  structure map to a deformation `T → T⟦X⟧` of the identity, for `T` formally étale over `S`,
  with `Algebra.FormallyEtale.extendPowerSeries_algebraMap` and
  `Algebra.FormallyEtale.constantCoeff_extendPowerSeries`.
* `Algebra.FormallyEtale.apply_eq_map_extendPowerSeries`: every deformation `T → B⟦X⟧` of the
  map `T → B` which agrees on `S` with the image of the deformation of `S` is the image of the
  extension.

## References

* P. Vojta, *Jets via Hasse–Schmidt derivations*, in *Diophantine geometry*, CRM Series 4,
  Ed. Norm., Pisa (2007), 335–361, for Hasse–Schmidt derivations and their behaviour under étale
  maps.
-/

public section

open PowerSeries

/-- Two power series are congruent modulo `X` exactly when their constant terms agree. -/
private theorem PowerSeries.mk_span_X_eq_iff {B : Type*} [CommRing B] {f g : B⟦X⟧} :
    Ideal.Quotient.mk (Ideal.span {X}) f = Ideal.Quotient.mk (Ideal.span {X}) g ↔
      constantCoeff f = constantCoeff g := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_dvd_iff, map_sub, sub_eq_zero]

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R T] [Algebra S T]

namespace Algebra.FormallyUnramified

/-- **Deformations of a formally unramified algebra are determined on the base.** If `T` is
formally unramified over `S`, two `R`-algebra maps `T → B⟦X⟧` that agree on the image of `S` and
have the same constant terms are equal. -/
theorem powerSeries_algHom_ext [FormallyUnramified S T] {B : Type*} [CommRing B] [Algebra R B]
    {g₁ g₂ : T →ₐ[R] B⟦X⟧} (hS : ∀ s, g₁ (algebraMap S T s) = g₂ (algebraMap S T s))
    (h₀ : ∀ t, constantCoeff (g₁ t) = constantCoeff (g₂ t)) : g₁ = g₂ := by
  -- View `B⟦X⟧` as an `S`-algebra through `g₁`, so that both maps are `S`-algebra maps.
  let : Algebra S B⟦X⟧ := (g₁.toRingHom.comp (algebraMap S T)).toAlgebra
  let g₁' : T →ₐ[S] B⟦X⟧ := { g₁.toRingHom with commutes' := fun _ ↦ rfl }
  let g₂' : T →ₐ[S] B⟦X⟧ := { g₂.toRingHom with commutes' := fun s ↦ (hS s).symm }
  have hX : ⨅ i, Ideal.span {(X : B⟦X⟧)} ^ i = ⊥ := by
    simpa only [Ideal.span_singleton_pow] using iInf_span_X_pow_eq_bot
  have h : g₁' = g₂' := ext_of_iInf _ hX fun t ↦ mk_span_X_eq_iff.mpr (h₀ t)
  exact AlgHom.ext fun t ↦ congr($h t)

end Algebra.FormallyUnramified

namespace Algebra.FormallyEtale

variable [Algebra R S] [IsScalarTower R S T] [FormallyEtale S T] (φ : S →ₐ[R] T⟦X⟧)
  (hφ : ∀ s, constantCoeff (φ s) = algebraMap S T s)

include hφ in
private theorem exists_extendPowerSeries :
    ∃ θ : T →ₐ[R] T⟦X⟧, (∀ s, θ (algebraMap S T s) = φ s) ∧ ∀ t, constantCoeff (θ t) = t := by
  -- View `T⟦X⟧` as an `S`-algebra through `φ`; modulo `X` it is `T` with its `S`-structure.
  let : Algebra S T⟦X⟧ := φ.toRingHom.toAlgebra
  have : IsScalarTower R S T⟦X⟧ := .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  let f : T →ₐ[S] T⟦X⟧ ⧸ Ideal.span {X} :=
    { (Ideal.Quotient.mk (Ideal.span {X})).comp C with
      commutes' := fun s ↦ mk_span_X_eq_iff.mpr (by
        rw [constantCoeff_C]
        exact (hφ s).symm) }
  obtain ⟨θ, hθ⟩ := FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  refine ⟨θ.restrictScalars R, θ.commutes, fun t ↦ ?_⟩
  have h := mk_span_X_eq_iff.mp (AlgHom.congr_fun hθ t)
  rwa [constantCoeff_C] at h

/-- The extension of a deformation `φ : S → T⟦X⟧` of the structure map `S → T` to a deformation
of the identity of a formally étale `S`-algebra `T`: the `R`-algebra map `T → T⟦X⟧` with constant
term the identity which agrees with `φ` on `S`. By
`Algebra.FormallyUnramified.powerSeries_algHom_ext` it is the only such map. -/
noncomputable def extendPowerSeries : T →ₐ[R] T⟦X⟧ :=
  (exists_extendPowerSeries φ hφ).choose

/-- The extension of `φ` agrees with `φ` on the image of `S`. -/
@[simp]
theorem extendPowerSeries_algebraMap (s : S) :
    extendPowerSeries φ hφ (algebraMap S T s) = φ s :=
  (exists_extendPowerSeries φ hφ).choose_spec.1 s

/-- The extension of `φ` is a deformation of the identity. -/
@[simp]
theorem constantCoeff_extendPowerSeries (t : T) :
    constantCoeff (extendPowerSeries φ hφ t) = t :=
  (exists_extendPowerSeries φ hφ).choose_spec.2 t

/-- The extension of `φ` is the only deformation of the identity of `T` agreeing with `φ` on
`S`. -/
theorem eq_extendPowerSeries {θ : T →ₐ[R] T⟦X⟧} (hS : ∀ s, θ (algebraMap S T s) = φ s)
    (h₀ : ∀ t, constantCoeff (θ t) = t) : θ = extendPowerSeries φ hφ :=
  FormallyUnramified.powerSeries_algHom_ext (fun s ↦ by rw [hS, extendPowerSeries_algebraMap])
    fun t ↦ by rw [h₀, constantCoeff_extendPowerSeries]

/-- **Naturality of the extension.** For a `T`-algebra `B`, a deformation `g : T → B⟦X⟧` of the
structure map `T → B` which agrees on `S` with the image of `φ` is the image of the extension
of `φ` under the coefficient map. -/
theorem apply_eq_map_extendPowerSeries {B : Type*} [CommRing B] [Algebra R B] [Algebra T B]
    [IsScalarTower R T B] {g : T →ₐ[R] B⟦X⟧}
    (hS : ∀ s, g (algebraMap S T s) = map (algebraMap T B) (φ s))
    (h₀ : ∀ t, constantCoeff (g t) = algebraMap T B t) (t : T) :
    g t = map (algebraMap T B) (extendPowerSeries φ hφ t) := by
  let j := mapAlgHom (IsScalarTower.toAlgHom R T B)
  have hj (f : T⟦X⟧) : j f = map (algebraMap T B) f := mapAlgHom_apply _ f
  have h : g = j.comp (extendPowerSeries φ hφ) :=
    FormallyUnramified.powerSeries_algHom_ext
      (fun s ↦ by rw [AlgHom.comp_apply, extendPowerSeries_algebraMap, hS, hj])
      fun t ↦ by
        rw [AlgHom.comp_apply, hj, h₀, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
          coeff_zero_eq_constantCoeff_apply, constantCoeff_extendPowerSeries]
  rw [h, AlgHom.comp_apply, hj]

end Algebra.FormallyEtale
