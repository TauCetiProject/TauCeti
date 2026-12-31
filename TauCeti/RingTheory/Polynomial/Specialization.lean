/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Specializing roots through the integral closure

A map from the integral closure of `R` in `S` can specialize a root in `S` even when the root
itself is not integral. By `isIntegral_leadingCoeff_smul`, the leading coefficient times
the root is integral. Applying `Polynomial.scaleRoots` lets us specialize this product and
recover a root whenever the leading coefficient becomes a unit. For example,
a root in a number field then gives roots in residue fields away from the leading coefficient.
-/

public section

open Polynomial

/-- Let `A` be the integral closure of `R` in `S`. If a polynomial over `R` has a root in `S`,
then it has a root in every `R`-algebra `B` that receives an `R`-algebra map from `A` and in
which the leading coefficient is invertible. -/
theorem AlgHom.exists_aeval_eq_zero_of_isIntegralClosure
    {R A S B : Type*} [CommRing R] [CommSemiring A] [CommRing S] [Semiring B]
    [Algebra R A] [Algebra R S] [Algebra A S] [IsScalarTower R A S] [IsIntegralClosure A R S]
    [Algebra R B] (φ : A →ₐ[R] B) {f : R[X]} {x : S} (hx : aeval x f = 0)
    (hu : IsUnit (algebraMap R B f.leadingCoeff)) : ∃ y : B, aeval y f = 0 := by
  obtain ⟨z, hz⟩ := (IsIntegralClosure.isIntegral_iff (A := A)).mp
    (isIntegral_leadingCoeff_smul f x hx)
  have hroot : aeval z (f.scaleRoots f.leadingCoeff) = 0 := by
    apply IsIntegralClosure.algebraMap_injective A R S
    rw [map_zero, ← IsScalarTower.coe_toAlgHom' R A S, ← aeval_algHom_apply]
    simp only [IsScalarTower.coe_toAlgHom', hz, scaleRoots_aeval_smul, hx, smul_zero]
  -- Undo the scaling only after applying the specialization.
  let y := ↑hu.unit⁻¹ * φ z
  have hy : algebraMap R B f.leadingCoeff * y = φ z := by
    rw [← hu.unit_spec]
    exact hu.unit.mul_inv_cancel_left _
  refine ⟨y, ?_⟩
  have h := (aeval_algHom_apply φ z (f.scaleRoots f.leadingCoeff)).trans
    (by rw [hroot, map_zero])
  rw [← hy, aeval_def, scaleRoots_eval₂_mul_of_commute _ _ _ (Algebra.commutes _ _)
    (fun _ _ ↦ Algebra.commutes _ _), ← aeval_def] at h
  exact (hu.pow _).mul_right_eq_zero.mp h
