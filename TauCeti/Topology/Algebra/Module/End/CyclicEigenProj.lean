/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.CyclicRoots
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Continuous cyclic eigenspace projections

The finite Fourier sum `ContinuousLinearMap.cyclicEigenProj` projects vectors fixed by
`A ^ m` onto the specified cyclic eigenspace.
-/

public section

open scoped BigOperators

namespace ContinuousLinearMap

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V]
  [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul 𝕜 V]

/-- The finite Fourier projector associated to the residue class `a`.
For `ξ ^ m = 1`, it sends vectors fixed by `A ^ m` to the
`ξ ^ a` eigenspace. For `ξ ≠ 0` and `(m : 𝕜) ≠ 0`, it fixes that eigenspace. -/
noncomputable def cyclicEigenProj (A : V →L[𝕜] V) (ξ : 𝕜) (m a : ℕ) : V →L[𝕜] V :=
  (m : 𝕜)⁻¹ • ∑ j ∈ Finset.range m,
    (ξ⁻¹ ^ (a * j)) • A ^ j
/-- The continuous cyclic projector evaluates by a finite Fourier sum. -/
theorem cyclicEigenProj_apply (A : V →L[𝕜] V) (ξ : 𝕜) (m a : ℕ) (v : V) :
    cyclicEigenProj A ξ m a v =
      (m : 𝕜)⁻¹ • ∑ j ∈ Finset.range m, ξ⁻¹ ^ (a * j) • ((A ^ j) v) := by
  simp [cyclicEigenProj, sum_apply]

/-- The continuous Fourier sum agrees with `Module.End.cyclicEigenProj` pointwise. -/
theorem cyclicEigenProj_apply_eq_moduleEnd_cyclicEigenProj {A : V →L[𝕜] V} {ξ : 𝕜} {m a : ℕ}
    [Invertible (m : 𝕜)] (hξ : ξ ≠ 0) (v : V) :
    cyclicEigenProj A ξ m a v =
      Module.End.cyclicEigenProj A.toLinearMap m (Units.mk0 ξ hξ ^ a) v := by
  simp only [cyclicEigenProj, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    Module.End.cyclicEigenProj_def, LinearMap.smul_apply, LinearMap.sum_apply,
    smul_pow, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0,
    invOf_eq_inv, inv_pow, ← pow_mul, ← ContinuousLinearMap.toLinearMap_pow,
    ContinuousLinearMap.coe_coe]
/-- The Fourier projector sends vectors fixed by `A ^ m` to the `ξ ^ a` eigenspace. -/
theorem cyclicEigenProj_apply_mem_eigenspace_of_pow_apply_eq_self
    {A : V →L[𝕜] V} {ξ : 𝕜} {m a : ℕ} {v : V}
    (hξ : ξ ^ m = 1) (hv : (A ^ m) v = v) :
    A (cyclicEigenProj A ξ m a v) = ξ ^ a • cyclicEigenProj A ξ m a v := by
  by_cases hm : (m : 𝕜) = 0
  · simp [cyclicEigenProj_apply, hm]
  have hm0 : m ≠ 0 := fun h ↦ hm (by simp [h])
  have hξ0 : ξ ≠ 0 := by
    intro h
    simpa [h, hm0] using hξ
  let := invertibleOfNonzero hm
  rw [cyclicEigenProj_apply_eq_moduleEnd_cyclicEigenProj hξ0]
  have hpow : (Units.mk0 ξ hξ0 ^ a) ^ m = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [← pow_mul, mul_comm a m, pow_mul, hξ, one_pow]
  have hfixed : (A.toLinearMap ^ m) v = v := by
    simpa only [← ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.coe_coe] using hv
  simpa only [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe,
    Units.val_pow_eq_pow_val, Units.val_mk0] using
    Module.End.cyclicEigenProj_apply_mem_eigenspace_of_pow_apply_eq_self hfixed hpow

/-- The Fourier projector is the identity on its matching eigenspace. -/
theorem cyclicEigenProj_apply_of_apply_eq_smul {A : V →L[𝕜] V} {ξ : 𝕜} {m a : ℕ} {v : V}
    (hm : (m : 𝕜) ≠ 0) (hξ : ξ ≠ 0) (hv : A v = ξ ^ a • v) :
    cyclicEigenProj A ξ m a v = v := by
  let := invertibleOfNonzero hm
  rw [cyclicEigenProj_apply_eq_moduleEnd_cyclicEigenProj hξ]
  apply Module.End.cyclicEigenProj_apply_of_mem_eigenspace
  simpa only [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, Units.val_pow_eq_pow_val,
    Units.val_mk0] using hv
/-- Distinct residue projectors kill an eigenvector in the other residue class. -/
theorem cyclicEigenProj_apply_eq_zero_of_apply_eq_smul_of_ne {A : V →L[𝕜] V} {ξ : 𝕜}
    {m a b : ℕ} {v : V} (hξ : IsPrimitiveRoot ξ m)
    (ha : a < m) (hb : b < m)
    (hab : a ≠ b) (hv : A v = ξ ^ b • v) :
    cyclicEigenProj A ξ m a v = 0 := by
  have : NeZero m := ⟨(Nat.zero_lt_of_lt ha).ne'⟩
  have hm : (m : 𝕜) ≠ 0 := hξ.neZero'.out
  have hξ0 := hξ.ne_zero (Nat.zero_lt_of_lt ha).ne'
  let := invertibleOfNonzero hm
  rw [cyclicEigenProj_apply_eq_moduleEnd_cyclicEigenProj hξ0]
  apply Module.End.cyclicEigenProj_apply_of_mem_eigenspace_ne
    (μ := Units.mk0 ξ hξ0 ^ b)
  · apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [← pow_mul, mul_comm a m, pow_mul, hξ.pow_eq_one, one_pow]
  · apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [← pow_mul, mul_comm b m, pow_mul, hξ.pow_eq_one, one_pow]
  · intro h
    apply hab
    apply hξ.pow_inj ha hb
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using congrArg Units.val h
  · simpa only [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe,
      Units.val_pow_eq_pow_val,
      Units.val_mk0] using hv
end ContinuousLinearMap
