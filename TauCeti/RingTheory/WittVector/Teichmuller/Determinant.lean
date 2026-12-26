/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
import Mathlib.Tactic.LinearCombination

/-!
# Determinants of matrices of Witt vectors in Teichmüller coordinates

Let `R` be a perfect ring of characteristic `p` and `X` a matrix over `𝕎 R`. Entry by entry,
`X ≡ [X₀] + p [X₁]` modulo `p ^ 2`, where `X₀` and `X₁` are the matrices of the first two
Teichmüller coordinates. This file expresses congruences for the determinant of `X` through `X₀`
and `X₁`. The Teichmüller map is not additive, so they do not follow from the determinant of
`[X₀] + p [X₁]` by applying a ring homomorphism.

## Main results

* `WittVector.p_pow_two_dvd_det_fin_two_iff` : the determinant of a `2 × 2` matrix `X` is divisible
  by `p ^ 2` exactly when `det X₀ = 0` and `tr (adj X₀ * X₁) = 0`.
-/

public section

open Matrix

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

local notation "𝕎" => WittVector p

/-- For a `2 × 2` matrix `X ≡ [X₀] + p [X₁]` of Witt vectors, the determinant of `X` vanishes modulo
`p ^ 2` exactly when `det X₀ = 0` and `tr (adj X₀ * X₁) = 0`. -/
theorem p_pow_two_dvd_det_fin_two_iff {X : Matrix (Fin 2) (Fin 2) (𝕎 R)} :
    (p : 𝕎 R) ^ 2 ∣ X.det ↔
    (X.map (teichmullerCoeff · 0)).det = 0 ∧
      ((X.map (teichmullerCoeff · 0)).adjugate * X.map (teichmullerCoeff · 1)).trace = 0 := by
  obtain ⟨s, hs, hs'⟩ := exists_eq_teichmuller_add_natCast_mul (X 0 0)
  obtain ⟨t, ht, ht'⟩ := exists_eq_teichmuller_add_natCast_mul (X 1 0)
  have h : X.det = teichmuller p ((X 0 0).teichmullerCoeff 0) * X 1 1 -
      teichmuller p ((X 1 0).teichmullerCoeff 0) * X 0 1 + p * (s * X 1 1 - t * X 0 1) := by
    rw [det_fin_two]
    linear_combination X 1 1 * hs - X 0 1 * ht
  have hz : (s * X 1 1 - t * X 0 1).teichmullerCoeff 0 =
      (X 0 0).teichmullerCoeff 1 * (X 1 1).teichmullerCoeff 0 -
        (X 1 0).teichmullerCoeff 1 * (X 0 1).teichmullerCoeff 0 := by
    rw [← hs' 0, ← ht' 0]
    simp only [teichmullerCoeff_zero, ← constantCoeff_apply, map_sub, map_mul]
  rw [h, p_pow_two_dvd_teichmuller_mul_sub_teichmuller_mul_add_iff, hz, det_fin_two,
    adjugate_fin_two, trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, map_apply, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one]
  grind

end WittVector
