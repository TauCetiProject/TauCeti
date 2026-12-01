/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Torsion in the quotient of a fraction field by its base ring

For a nonzero `a` in a domain `R` with fraction field `K`, the `a`-torsion of `K / R` is
`R / (a)`: send `r` to the class of `r / a`. In particular over the p-adic integers each such
layer is cyclic as an additive group.
-/

public section

namespace TauCeti.IsFractionRing

open Submodule

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Dividing representatives by `a` identifies `R / (a)` with the `a`-torsion of `K / R`. -/
noncomputable def quotientSpanEquivTorsionBy (a : R) (ha : a ≠ 0) :
    (R ⧸ Ideal.span {a}) ≃ₗ[R] torsionBy R (K ⧸ (1 : Submodule R K)) a := by
  let Q : Submodule R K := 1
  let α := algebraMap R K a
  have hα : α ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ha
  let f : R →ₗ[R] K ⧸ Q := Q.mkQ.comp (LinearMap.toSpanSingleton R K α⁻¹)
  have hf (r : R) : f r = Q.mkQ (algebraMap R K r * α⁻¹) := by
    simp only [f, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, Algebra.smul_def]
  have hk : LinearMap.ker f = Ideal.span {a} := by
    ext r
    simp only [LinearMap.mem_ker, hf, mkQ_apply, Quotient.mk_eq_zero, Q, mem_one,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨s, IsFractionRing.injective R K ?_⟩
      rw [map_mul, hs, mul_left_comm, mul_inv_cancel₀ hα, mul_one]
    · rintro ⟨s, rfl⟩
      refine ⟨s, ?_⟩
      rw [map_mul, mul_comm α, mul_inv_cancel_right₀ hα]
  have hr : LinearMap.range f = torsionBy R (K ⧸ Q) a := by
    ext x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective Q x
    rw [LinearMap.mem_range, mem_torsionBy_iff, ← Quotient.mk_smul, Quotient.mk_eq_zero]
    constructor
    · rintro ⟨r, hr⟩
      have hz : a • f r = 0 := by
        rw [← map_smul, ← LinearMap.mem_ker, hk, Ideal.mem_span_singleton]
        exact dvd_mul_right a r
      simpa only [hr, ← Quotient.mk_smul, Quotient.mk_eq_zero] using hz
    · intro hv
      obtain ⟨r, hr⟩ := mem_one.mp hv
      refine ⟨r, ?_⟩
      rw [hf, hr, Algebra.smul_def, mul_comm α, mul_inv_cancel_right₀ hα, mkQ_apply]
  exact (quotEquivOfEq _ _ hk.symm).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hr))

/-- The torsion class associated to `r` is represented by `r / a` in the fraction field. -/
@[simp] theorem quotientSpanEquivTorsionBy_apply_mk (a : R) (ha : a ≠ 0) (r : R) :
    ((quotientSpanEquivTorsionBy (K := K) a ha (Ideal.Quotient.mk _ r)) :
      K ⧸ (1 : Submodule R K)) =
        Submodule.Quotient.mk (algebraMap R K r * (algebraMap R K a)⁻¹) := by
  rw [← Ideal.Quotient.mk_eq_mk]
  simp only [quotientSpanEquivTorsionBy, LinearEquiv.trans_apply, quotEquivOfEq_mk,
    LinearEquiv.coe_ofEq_apply, LinearMap.quotKerEquivRange_apply_mk, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply, mkQ_apply, Algebra.smul_def]

end TauCeti.IsFractionRing
