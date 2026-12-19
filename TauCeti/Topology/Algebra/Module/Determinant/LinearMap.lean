/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.Algebra.Module.Equiv.Prod

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.LinearAlgebra.Determinant.IdSub
import TauCeti.LinearAlgebra.Determinant.OneAddCompSelf
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.Topology.Instances.Matrix

/-!
# Determinants of continuous linear maps read from linear maps

The determinant of a continuous linear endomorphism is that of its underlying linear map, so the
determinant identities for linear maps hold for continuous linear maps as well. This file records
the factorization `det (1 - f ∘L f) = det (1 - f) * det (1 + f)`, from
`1 - f ∘L f = (1 - f) ∘L (1 + f)` (`LinearMap.det_one_sub_comp_self`), the nonnegativity of
`det (1 + f ∘L f)` over the reals (`LinearMap.det_one_add_comp_self_nonneg`), the divisibility of
`det (1 - f ^ n)` by `det (1 - f)` (`LinearMap.det_one_sub_dvd_det_one_sub_pow`) and its analogue
for `f ∘L f`, and reads the
determinants of `1 ∓ f` for an endomorphism `f` of `n → R` as those of the matrices
`1 ∓ LinearMap.toMatrix' f`. It also records the determinant of `(u, w) ↦ (A u - w, B w - u)` on
`M × M`, which is `det (1 - B ∘L A)` times that of the exchange of factors
(`LinearMap.det_prodMap_sub_prodComm`).

For an endomorphism `M` of the real plane of determinant one, reading `det (1 ∓ M)` from the matrix
of `M` gives `det (1 + M) = 4` when `M` has the eigenvalue `1`, and `det (1 + M) ≥ 0` when some
nonzero power of `M` has the eigenvalue `1`; by continuity of the determinant, `det (1 + ·)` is
then positive near `M`, unless `M` has the eigenvalue `-1`.

## Main results

* `ContinuousLinearMap.det_one_sub_comp_self`: `det (1 - f ∘L f) = det (1 - f) * det (1 + f)`.
* `ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self`,
  `ContinuousLinearMap.det_one_add_ne_zero_of_comp_self`: if `det (1 - f ∘L f) ≠ 0`, then
  `det (1 - f) ≠ 0` and `det (1 + f) ≠ 0`.
* `ContinuousLinearMap.sign_det_one_add_eq_of_comp_self`: over the reals, maps with the same signs
  of `det (1 - f ∘L f)` and `det (1 - f)`, the first nonzero, have the same sign of `det (1 + f)`.
* `ContinuousLinearMap.det_one_add_comp_self_nonneg`: `0 ≤ det (1 + f ∘L f)` over the reals.
* `ContinuousLinearMap.det_one_sub_dvd_det_one_sub_pow`: `det (1 - f)` divides `det (1 - f ^ n)`.
* `ContinuousLinearMap.det_one_sub_comp_self_dvd_det_one_sub_pow_comp_pow`: `det (1 - f ∘L f)`
  divides `det (1 - fⁿ ∘L fⁿ)`.
* `ContinuousLinearMap.det_prodMap_sub_prodComm`: the determinant of `(u, w) ↦ (A u - w, B w - u)`
  is `det (1 - B ∘L A)` times that of the exchange of factors.
* `ContinuousLinearMap.det_one_sub_eq_det_one_sub_toMatrix'`,
  `ContinuousLinearMap.det_one_add_eq_det_one_add_toMatrix'`: `det (1 ∓ f)` is the determinant
  of the matrix `1 ∓ LinearMap.toMatrix' f`.
* `ContinuousLinearMap.eventually_det_one_add_pos_of_det_one_sub_pow_eq_zero`: `det (1 + ·) > 0`
  near an endomorphism of the plane of determinant one, without the eigenvalue `-1`, some nonzero
  power of which has the eigenvalue `1`.
* `ContinuousLinearMap.eventually_det_one_add_pos_of_det_one_sub_eq_zero`: `det (1 + ·) > 0` near
  an endomorphism of the plane of determinant one with the eigenvalue `1`, its case `n = 1`.
-/

public section

namespace ContinuousLinearMap

variable {R : Type*} [CommRing R]

/-- The determinant of `1 - f ∘L f` is `det (1 - f) * det (1 + f)`, by the factorization
`1 - f ∘L f = (1 - f) ∘L (1 + f)`. This is `LinearMap.det_one_sub_comp_self` for the underlying
linear map. -/
theorem det_one_sub_comp_self {M : Type*} [TopologicalSpace M] [AddCommGroup M]
    [IsTopologicalAddGroup M] [Module R M] (f : M →L[R] M) :
    (1 - f ∘L f).det = (1 - f).det * (1 + f).det := by
  rw [det, det, det, toLinearMap_sub, toLinearMap_sub, toLinearMap_add, toLinearMap_comp,
    toLinearMap_one]
  exact LinearMap.det_one_sub_comp_self (f : M →ₗ[R] M)

/-- **A nondegenerate fixed point of `f ∘L f` is a nondegenerate fixed point of `f`**: if
`det (1 - f ∘L f) ≠ 0`, then `det (1 - f) ≠ 0`, by `ContinuousLinearMap.det_one_sub_comp_self`. -/
theorem det_one_sub_ne_zero_of_comp_self {M : Type*} [TopologicalSpace M] [AddCommGroup M]
    [IsTopologicalAddGroup M] [Module R M] {f : M →L[R] M} (h : (1 - f ∘L f).det ≠ 0) :
    (1 - f).det ≠ 0 :=
  left_ne_zero_of_mul (det_one_sub_comp_self f ▸ h)

/-- If `det (1 - f ∘L f) ≠ 0`, then `det (1 + f) ≠ 0`, by
`ContinuousLinearMap.det_one_sub_comp_self`. -/
theorem det_one_add_ne_zero_of_comp_self {M : Type*} [TopologicalSpace M] [AddCommGroup M]
    [IsTopologicalAddGroup M] [Module R M] {f : M →L[R] M} (h : (1 - f ∘L f).det ≠ 0) :
    (1 + f).det ≠ 0 :=
  right_ne_zero_of_mul (det_one_sub_comp_self f ▸ h)

/-- **Sign of `det (1 + f)` from those of `det (1 - f ∘L f)` and `det (1 - f)`**: over the reals,
if `det (1 - f ∘L f) ≠ 0` and `f` and `g` have the same signs of `det (1 - f ∘L f)` and of
`det (1 - f)`, then they have the same sign of `det (1 + f)`, by
`ContinuousLinearMap.det_one_sub_comp_self`. -/
theorem sign_det_one_add_eq_of_comp_self {M : Type*} [TopologicalSpace M] [AddCommGroup M]
    [IsTopologicalAddGroup M] [Module ℝ M] {f g : M →L[ℝ] M} (hf : (1 - f ∘L f).det ≠ 0)
    (h₂ : SignType.sign (1 - f ∘L f).det = SignType.sign (1 - g ∘L g).det)
    (h₁ : SignType.sign (1 - f).det = SignType.sign (1 - g).det) :
    SignType.sign (1 + f).det = SignType.sign (1 + g).det := by
  rw [det_one_sub_comp_self, det_one_sub_comp_self, sign_mul, sign_mul, ← h₁] at h₂
  exact mul_left_cancel₀ (sign_ne_zero.2 (det_one_sub_ne_zero_of_comp_self hf)) h₂

/-- The determinant of `1 + f ∘L f` is nonnegative for a continuous linear endomorphism `f` of a
real vector space. This is `LinearMap.det_one_add_comp_self_nonneg` for the underlying linear
map. -/
theorem det_one_add_comp_self_nonneg {M : Type*} [TopologicalSpace M] [AddCommGroup M]
    [IsTopologicalAddGroup M] [Module ℝ M] (f : M →L[ℝ] M) : 0 ≤ (1 + f ∘L f).det := by
  rw [det, toLinearMap_add, toLinearMap_comp, toLinearMap_one]
  exact LinearMap.det_one_add_comp_self_nonneg (f : M →ₗ[ℝ] M)

/-- The determinant of `1 - f` divides that of `1 - f ^ n`. This is
`LinearMap.det_one_sub_dvd_det_one_sub_pow` for the underlying linear map; in particular `1 - f`
is nondegenerate when `1 - f ^ n` is. -/
theorem det_one_sub_dvd_det_one_sub_pow {M : Type*} [TopologicalSpace M] [AddCommGroup M]
    [IsTopologicalAddGroup M] [Module R M] (f : M →L[R] M) (n : ℕ) :
    (1 - f).det ∣ (1 - f ^ n).det := by
  rw [det, det, toLinearMap_sub, toLinearMap_sub, toLinearMap_pow, toLinearMap_one]
  exact LinearMap.det_one_sub_dvd_det_one_sub_pow (f : M →ₗ[R] M) n

/-- The determinant of `1 - f ∘L f` divides that of `1 - fⁿ ∘L fⁿ`, where `fⁿ ∘L fⁿ` is the
`n`-th power of `f ∘L f`; in particular `1 - f ∘L f` is nondegenerate when `1 - fⁿ ∘L fⁿ` is. -/
theorem det_one_sub_comp_self_dvd_det_one_sub_pow_comp_pow {M : Type*} [TopologicalSpace M]
    [AddCommGroup M] [IsTopologicalAddGroup M] [Module R M] (f : M →L[R] M) (n : ℕ) :
    (1 - f ∘L f).det ∣ (1 - (f ^ n) ∘L (f ^ n)).det := by
  simpa only [← mul_def, (Commute.refl f).mul_pow] using det_one_sub_dvd_det_one_sub_pow (f * f) n

/-- The determinant of `(u, w) ↦ (A u - w, B w - u)` on `M × M` is `det (1 - B ∘L A)` times the
determinant of the exchange of the two factors. This is `LinearMap.det_prodMap_sub_prodComm` for
the underlying linear maps. -/
theorem det_prodMap_sub_prodComm {M : Type*} [TopologicalSpace M] [AddCommGroup M]
    [IsTopologicalAddGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (A B : M →L[R] M) :
    (A.prodMap B - (ContinuousLinearEquiv.prodComm R M M : M × M →L[R] M × M)).det =
      (ContinuousLinearEquiv.prodComm R M M : M × M →L[R] M × M).det * (1 - B ∘L A).det :=
  LinearMap.det_prodMap_sub_prodComm (A : M →ₗ[R] M) B

section toMatrix'

variable [TopologicalSpace R] [IsTopologicalAddGroup R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant of `1 - f`, for a continuous linear endomorphism `f` of `n → R`, is that of
the matrix `1 - LinearMap.toMatrix' f`. -/
theorem det_one_sub_eq_det_one_sub_toMatrix' (f : (n → R) →L[R] n → R) :
    (1 - f).det = (1 - LinearMap.toMatrix' (f : (n → R) →ₗ[R] n → R)).det := by
  rw [det, ← LinearMap.det_toMatrix', toLinearMap_sub, toLinearMap_one, map_sub,
    LinearMap.toMatrix'_one]

/-- The determinant of `1 + f`, for a continuous linear endomorphism `f` of `n → R`, is that of
the matrix `1 + LinearMap.toMatrix' f`. -/
theorem det_one_add_eq_det_one_add_toMatrix' (f : (n → R) →L[R] n → R) :
    (1 + f).det = (1 + LinearMap.toMatrix' (f : (n → R) →ₗ[R] n → R)).det := by
  rw [det, ← LinearMap.det_toMatrix', toLinearMap_add, toLinearMap_one, map_add,
    LinearMap.toMatrix'_one]

end toMatrix'

section FinTwo

open Topology

/-- **`det (1 + N) > 0` near a map with a power of eigenvalue `1`.** Let `P` be a linear map of the
plane of determinant one with `det (1 - Pⁿ) = 0` for some `n ≠ 0`, such as the return map of a
fixed point of an area-preserving map whose rotation is a multiple of `2π / n`. Then
`|trace P| ≤ 2` (`Matrix.abs_trace_le_two_of_det_one_sub_pow_eq_zero`), so
`det (1 + P) = 2 + trace P ≥ 0`, and if `-1` is not an eigenvalue of `P`, then `det (1 + N) > 0`
for every `N` close to `P`. This is `Matrix.eventually_det_one_add_pos_of_det_one_sub_pow_eq_zero`
read through the matrix of `P`, which depends continuously on `P`. -/
theorem eventually_det_one_add_pos_of_det_one_sub_pow_eq_zero {P : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ}
    (hdet : P.det = 1) {n : ℕ} (hn : n ≠ 0) (hPn : (1 - P ^ n).det = 0)
    (hP : (1 + P).det ≠ 0) : ∀ᶠ N in 𝓝 P, 0 < (1 + N).det := by
  have hB : (LinearMap.toMatrix' (P : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)).det = 1 := by
    rwa [LinearMap.det_toMatrix']
  -- The matrix of `Pⁿ` is the `n`-th power of the matrix of `P`.
  have hBn : (1 - LinearMap.toMatrix' (P : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) ^ n).det = 0 := by
    rwa [← LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix_pow, LinearMap.toMatrix_eq_toMatrix',
      ← toLinearMap_pow, ← det_one_sub_eq_det_one_sub_toMatrix']
  -- Reading a map as its matrix is continuous, so it carries the matrix statement back to `P`.
  have hcont : Continuous fun N : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ ↦
      LinearMap.toMatrix' (N : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) :=
    (LinearMap.toMatrix'.toLinearMap ∘ₗ coeLM ℝ).continuous_of_finiteDimensional
  rw [det_one_add_eq_det_one_add_toMatrix'] at hP
  exact (hcont.continuousAt.eventually
    (Matrix.eventually_det_one_add_pos_of_det_one_sub_pow_eq_zero hB hn hBn hP)).mono
    fun N hN ↦ by rwa [det_one_add_eq_det_one_add_toMatrix']

/-- **`det (1 + N) > 0` near a map with eigenvalue `1`.** Let `M` be a linear map of the plane of
determinant one with the eigenvalue `1`, that is `det (1 - M) = 0`. Then `trace M = 2` and
`det (1 + M) = 4` (`Matrix.det_one_add_eq_four_of_det_one_sub_eq_zero`), so `det (1 + N) > 0` for
every `N` close to `M`. This is the case `n = 1` of
`ContinuousLinearMap.eventually_det_one_add_pos_of_det_one_sub_pow_eq_zero`. -/
theorem eventually_det_one_add_pos_of_det_one_sub_eq_zero {M : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ}
    (hdet : M.det = 1) (h : (1 - M).det = 0) : ∀ᶠ N in 𝓝 M, 0 < (1 + N).det := by
  refine eventually_det_one_add_pos_of_det_one_sub_pow_eq_zero hdet one_ne_zero
    (by rwa [pow_one]) ?_
  have hB : (LinearMap.toMatrix' (M : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)).det = 1 := by
    rwa [LinearMap.det_toMatrix']
  rw [det_one_sub_eq_det_one_sub_toMatrix'] at h
  rw [det_one_add_eq_det_one_add_toMatrix',
    Matrix.det_one_add_eq_four_of_det_one_sub_eq_zero hB h]
  norm_num

end FinTwo

end ContinuousLinearMap
