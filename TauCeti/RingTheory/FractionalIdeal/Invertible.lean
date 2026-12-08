/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Inverse
public import TauCeti.RingTheory.FractionalIdeal.Projective
public import TauCeti.LinearAlgebra.Dual.FiniteProjective
import TauCeti.RingTheory.FractionalIdeal.LinearEquiv

/-!
# Nonzero projective fractional ideals are invertible

A nonzero fractional ideal that is projective as a module is invertible, without a finite
generation hypothesis. A pointwise dual basis at a nonzero element gives the inverse witness.
-/

public section

open scoped nonZeroDivisors

namespace FractionalIdeal

/-- A nonzero projective fractional ideal in a fraction field is invertible. Finite generation
is not required: a pointwise dual basis suffices. -/
theorem isUnit_of_projective {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] {I : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    [Module.Projective R I] : IsUnit I := by
  classical
  have : IsDomain R := (IsFractionRing.injective R K).isDomain (algebraMap R K)
  obtain ⟨r, hr, hrI⟩ := exists_ne_zero_mem_isInteger hI
  let x : I := ⟨algebraMap R K r, hrI⟩
  have hx : (x : K) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr
  obtain ⟨n, b, φ, hb⟩ :=
    TauCeti.exists_sum_dual_smul_eq_self (R := R) (M := (I : Submodule R K)) x
  choose a ha using fun j => LinearMap.exists_coe_apply_eq_mul
    ((linearEquivOne R⁰ K).toLinearMap.comp (φ j))
  have ha' (j : Fin n) (y : I) : algebraMap R K (φ j y) = a j * y := by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      coe_linearEquivOne_apply] using ha j y
  have hsum : ∑ j, algebraMap R K (φ j x) * (b j : K) = x := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def]
      using congrArg Subtype.val hb
  have hone : ∑ j, a j * (b j : K) = 1 := by
    apply mul_right_cancel₀ hx
    calc
      (∑ j, a j * (b j : K)) * x = ∑ j, algebraMap R K (φ j x) * (b j : K) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [ha' j x]
        ring
      _ = x := hsum
      _ = 1 * x := (one_mul _).symm
  have hinv (j : Fin n) : a j ∈ I⁻¹ := (mem_inv_iff hI).mpr fun y hy => by
    rw [← ha' j ⟨y, hy⟩]
    exact coe_mem_one R⁰ _
  have hsum_mem : ∑ j, a j * (b j : K) ∈ I * I⁻¹ := by
    rw [← mem_coeToSubmodule, coeToSubmodule_mul]
    apply Submodule.sum_mem
    intro j _
    simpa only [mul_comm (a j)] using
      Submodule.mul_mem_mul (b j).property (hinv j)
  have hone_mem : (1 : K) ∈ I * I⁻¹ := hone ▸ hsum_mem
  apply (mul_inv_cancel_iff_isUnit K).mp
  apply le_antisymm mul_one_div_le_one
  have hle : spanSingleton R⁰ (1 : K) ≤ I * I⁻¹ :=
    spanSingleton_le_iff_mem.mpr hone_mem
  simpa only [map_one, inv_eq] using hle

end FractionalIdeal
