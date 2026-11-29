module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Order.JordanHolder
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# `a`-torsion of the divisible quotient `K ⧸ R`

For an integral domain `R`, a fraction field `K` of `R` (`IsFractionRing R K`), and a nonzero
element `a : R`, the `R`-linear map `x mod (a) ↦ (x / a) mod R` identifies the cyclic quotient
`R ⧸ Ideal.span {a}` with the `a`-torsion submodule of `K ⧸ R`.

## Main definitions

* `TauCeti.IsFractionRing.divQuotMap`: for `a ≠ 0`, the `R`-linear map
  `(R ⧸ Ideal.span {a}) →ₗ[R] K ⧸ (Algebra.linearMap R K).range` sending `x mod (a)` to
  `(algebraMap R K x / algebraMap R K a) mod R`.
* `TauCeti.IsFractionRing.quotSpanEquivTorsionBy`: the resulting `R`-linear equivalence
  `(R ⧸ Ideal.span {a}) ≃ₗ[R] Submodule.torsionBy R (K ⧸ (Algebra.linearMap R K).range) a`.

## Main results

* `TauCeti.IsFractionRing.divQuotMap_mk`: evaluation on `Ideal.Quotient.mk`.
* `TauCeti.IsFractionRing.divQuotMap_injective`: `divQuotMap K ha` is injective.
* `TauCeti.IsFractionRing.range_divQuotMap`: the range of `divQuotMap K ha` equals
  `Submodule.torsionBy R (K ⧸ (Algebra.linearMap R K).range) a`.
* `TauCeti.IsFractionRing.length_torsionBy_quot`: the `R`-module length of the `a`-torsion of
  `K ⧸ R` equals the length of `R ⧸ Ideal.span {a}`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/GaloisRep/Main/DivisibleSelmerModules.lean`
(`divQuot_injective`, `exists_divQuot_eq`, `length_torsionBy_selmerModule_divisibleQuot`).
-/

public section

namespace TauCeti.IsFractionRing

open Submodule

variable {R : Type*} [CommRing R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- For a nonzero `a : R`, the `R`-linear map `(R ⧸ Ideal.span {a}) →ₗ[R] K ⧸ R` sending
`x mod (a)` to `(x / a) mod R`. -/
noncomputable def divQuotMap {a : R} (ha : a ≠ 0) :
    (R ⧸ Ideal.span {a}) →ₗ[R] K ⧸ (Algebra.linearMap R K).range :=
  Submodule.liftQ (Ideal.span {a})
    ((Algebra.linearMap R K).range.mkQ.comp
      ((LinearMap.mulLeft R (algebraMap R K a)⁻¹).comp (Algebra.linearMap R K)))
    (by
      intro x hx
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, mkQ_apply,
        Quotient.mk_eq_zero]
      have haK : algebraMap R K a ≠ 0 :=
        (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr ha
      refine ⟨c, ?_⟩
      simp [Algebra.linearMap_apply, inv_mul_cancel_left₀ haK])

@[simp]
theorem divQuotMap_mk {a : R} (ha : a ≠ 0) (x : R) :
    divQuotMap K ha (Ideal.Quotient.mk (Ideal.span {a}) x) =
      Submodule.Quotient.mk ((algebraMap R K a)⁻¹ * algebraMap R K x) := by
  rfl

/-- `divQuotMap K ha` is injective for every nonzero `a : R`. -/
theorem divQuotMap_injective {a : R} (ha : a ≠ 0) : Function.Injective (divQuotMap K ha) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [divQuotMap_mk, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨c, hc⟩ := hq
  have haK : algebraMap R K a ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr ha
  have hx : algebraMap R K x = algebraMap R K (a * c) := by
    rw [map_mul, Algebra.linearMap_apply] at *
    calc algebraMap R K x
        = algebraMap R K a * ((algebraMap R K a)⁻¹ * algebraMap R K x) := by
          rw [mul_inv_cancel_left₀ haK]
      _ = algebraMap R K a * algebraMap R K c := by rw [hc]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨c, IsFractionRing.injective R K hx⟩

/-- The range of `divQuotMap K ha` is precisely the `a`-torsion submodule of `K ⧸ R`. -/
theorem range_divQuotMap {a : R} (ha : a ≠ 0) :
    (divQuotMap K ha).range = torsionBy R (K ⧸ (Algebra.linearMap R K).range) a := by
  have haK : algebraMap R K a ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr ha
  ext q
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [mem_torsionBy_iff, ← hz, divQuotMap_mk, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨x, by simp [Algebra.smul_def, mul_inv_cancel_left₀ haK]⟩
  · intro hy
    rw [mem_torsionBy_iff, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hy
    obtain ⟨x, hx⟩ := hy
    refine ⟨Ideal.Quotient.mk (Ideal.span {a}) x, ?_⟩
    rw [divQuotMap_mk]
    congr 1
    rw [Algebra.linearMap_apply, Algebra.smul_def] at hx
    rw [hx, inv_mul_cancel_left₀ haK]

/-- For a nonzero `a : R`, `R ⧸ Ideal.span {a}` is `R`-linearly equivalent to the `a`-torsion
submodule of `K ⧸ R`. -/
noncomputable def quotSpanEquivTorsionBy {a : R} (ha : a ≠ 0) :
    (R ⧸ Ideal.span {a}) ≃ₗ[R] torsionBy R (K ⧸ (Algebra.linearMap R K).range) a :=
  (LinearEquiv.ofInjective (divQuotMap K ha) (divQuotMap_injective K ha)).trans
    (LinearEquiv.ofEq _ _ (range_divQuotMap K ha))

/-- The `R`-module length of the `a`-torsion of `K ⧸ R` equals the length of
`R ⧸ Ideal.span {a}`. -/
theorem length_torsionBy_quot {a : R} (ha : a ≠ 0) :
    Module.length R (torsionBy R (K ⧸ (Algebra.linearMap R K).range) a) =
      Module.length R (R ⧸ Ideal.span {a}) :=
  (quotSpanEquivTorsionBy K ha).symm.length_eq

end TauCeti.IsFractionRing

end
