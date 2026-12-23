/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.MonicCoeff
import Mathlib.Algebra.Polynomial.Roots

/-!
# Weyl alternants against Schur polynomials in the coefficients

Let `K` be a field, `a` odd and `r₁, r₂ : Fin a → K` nonzero, the roots of the monic polynomials
`Q₁ = ∏ (X - r₁ t)` and `Q₂ = ∏ (X - r₂ t)`. Weyl's character formula for a factor
`det ^ e ⊗ 𝕊^ρ` of a representation of `GL_a` at an element with eigenvalues `x` reads
`χ · det (x_i ^ (a - 1 - b)) = det (x_i ^ (e + ρ_b + a - 1 - b))`. When the eigenvalues are
`x = r₁⁻¹`, or `x = r₂`, this file rewrites `(∏ r₁ ∏ r₂) ^ m · χ` as a product of two values at the
coefficients of `Q₁` and `Q₂`: the Schur polynomial `TauCeti.monicAlternantQuotient ℤ l` of
exponents `l_b = m + b - (e + ρ_b)` (resp. `l_j = m + e + ρ_{a-1-j} + j`) at one of them, and
`(-c_0) ^ m`, the `m`-th power of the product of the roots, at the other.

## Main results

* `TauCeti.aeval_coeff_prod_neg_X_zero_pow`: `(-c_0) ^ m` at the coefficients of `∏ (X - r t)`.
* `TauCeti.det_of_zpow_add`: the factor `(∏ r) ^ c` of a generalized Vandermonde determinant.
* `TauCeti.prod_mul_prod_pow_mul_eq_of_inv`: the identity for the eigenvalues `r₁⁻¹`.
* `TauCeti.prod_mul_prod_pow_mul_eq`: the identity for the eigenvalues `r₂`.

## Provenance

Adapted from `New.Variety.det_inv_rev_zpow`, `New.Variety.rootCoeffEval_genericSchur_mul_det_zpow`
and `New.Variety.mul_det_alternant_eq_rootCoeffEval_mul_vandermonde` in
`src/Lib/Shimura/Transfer/WeightOccurs.lean` of the community repository
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0),
which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026 Anthropic, PBC. There the
Schur polynomial is evaluated at the roots (`New.Variety.rootCoeffEval`) and the inverted
eigenvalues are reversed; here it is `MvPolynomial.aeval` at the coefficients of
`TauCeti.monicAlternantQuotient ℤ l`, and the exponents `l` absorb the order of the columns.
-/

public section

open Polynomial Matrix Finset

namespace TauCeti

variable {K : Type*} [Field K] {a : ℕ}

/-- Evaluation at the coefficients of a monic `Q` of degree `a` sends the generic monic polynomial
of degree `a` to `Q`. -/
private theorem map_freeMonic_aeval_coeff {Q : K[X]} (hQ : Q.Monic) (hdeg : Q.natDegree = a) :
    (freeMonic ℤ a).map
      ((MvPolynomial.aeval fun i : Fin a ↦ Q.coeff i : MvPolynomial (Fin a) ℤ →ₐ[ℤ] K) :
        MvPolynomial (Fin a) ℤ →+* K) = Q := by
  ext k
  rw [coeff_map, coeff_freeMonic]
  split_ifs with h₁ h₂
  · simp
  · subst h₂
    rw [map_one, ← hdeg, hQ.coeff_natDegree]
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

/-- For odd `a`, `(-c_0) ^ m` takes the value `(∏ r) ^ m` at the coefficients of
`∏ (X - r t)`. -/
theorem aeval_coeff_prod_neg_X_zero_pow [NeZero a] (ha : Odd a) (r : Fin a → K) (m : ℕ) :
    MvPolynomial.aeval (fun i : Fin a ↦ (∏ t, (X - C (r t))).coeff i)
      ((-MvPolynomial.X 0 : MvPolynomial (Fin a) ℤ) ^ m) = (∏ t, r t) ^ m := by
  rw [map_pow, map_neg, MvPolynomial.aeval_X, Fin.val_zero, coeff_zero_eq_eval_zero, eval_prod]
  simp [Finset.prod_neg, ha.neg_one_pow]

/-- **The factor `(∏ r) ^ c` of a generalized Vandermonde determinant**, with integer exponents:
`det (r i ^ (c + k j)) = (∏ r) ^ c * det (r i ^ k j)` for nonzero `r i`. -/
theorem det_of_zpow_add {r : Fin a → K} (hr : ∀ i, r i ≠ 0) (c : ℤ) (k : Fin a → ℤ) :
    (of fun i j : Fin a ↦ r i ^ (c + k j)).det =
      (∏ i, r i) ^ c * (of fun i j : Fin a ↦ r i ^ k j).det := by
  have h : (of fun i j : Fin a ↦ r i ^ (c + k j)) = of fun i j ↦ r i ^ c * r i ^ k j := by
    ext i j
    simp [zpow_add₀ (hr i)]
  have h' := det_mul_column (fun i ↦ r i ^ c) (of fun i j : Fin a ↦ r i ^ k j)
  simp only [of_apply] at h'
  rw [h, h', Finset.prod_zpow]

/-- The bialternant formula for the Schur polynomial `monicAlternantQuotient ℤ l` at the
coefficients of a monic `Q = ∏ (X - r t)` of degree `a`. -/
private theorem aeval_mul_det_vandermonde {Q : K[X]} (hQ : Q.Monic) (hdeg : Q.natDegree = a)
    {r : Fin a → K} (hr : Q = ∏ t, (X - C (r t))) (l : Fin a → ℕ) :
    MvPolynomial.aeval (fun i : Fin a ↦ Q.coeff i) (monicAlternantQuotient ℤ l) *
        (vandermonde r).det = (of fun i j : Fin a ↦ r i ^ l j).det :=
  map_monicAlternantQuotient_mul_det_vandermonde l r _
    (by rw [map_freeMonic_aeval_coeff hQ hdeg, hr])

/-- The cast of `a - 1 - b` for `b : Fin a`. -/
private theorem natCast_sub_one_sub (b : Fin a) : ((a - 1 - b : ℕ) : ℤ) = a - 1 - b := by
  have := b.isLt
  omega

/-- **The alternant identity at inverted eigenvalues.** Let `Q₁ = ∏ (X - r₁ t)` and
`Q₂ = ∏ (X - r₂ t)` be monic of degree `a` odd, with `r₁` injective and nonzero and `r₂`
nonzero, and let `x = r₁⁻¹`. If `χ · det (x_i ^ (a - 1 - b)) = det (x_i ^ (e + ρ_b + a - 1 - b))`
and `l_b = m + b - (e + ρ_b)`, then `(∏ r₁ ∏ r₂) ^ m · χ` is the Schur polynomial of `l` at the
coefficients of `Q₁` times `(-c_0) ^ m` at those of `Q₂`. -/
theorem prod_mul_prod_pow_mul_eq_of_inv [NeZero a] (ha : Odd a) {Q₁ Q₂ : K[X]}
    (hQ₁ : Q₁.Monic) (hdeg₁ : Q₁.natDegree = a) {r₁ r₂ : Fin a → K}
    (hr₁ : Q₁ = ∏ t, (X - C (r₁ t))) (hr₂ : Q₂ = ∏ t, (X - C (r₂ t))) (h₁ : ∀ i, r₁ i ≠ 0)
    (hinj : Function.Injective r₁) {x : Fin a → Kˣ} (hx : ∀ i, (x i : K) = (r₁ i)⁻¹) {e : ℤ}
    {ρ l : Fin a → ℕ} {m : ℕ} (hl : ∀ b, (l b : ℤ) = m + b - (e + ρ b)) {χ : K}
    (hχ : χ * (of fun i b : Fin a ↦ (x i : K) ^ (a - 1 - (b : ℕ))).det =
      (of fun i b : Fin a ↦ ((x i ^ (e + ((ρ b + (a - 1 - b) : ℕ) : ℤ)) : Kˣ) : K)).det) :
    ((∏ i, r₁ i) * ∏ i, r₂ i) ^ m * χ =
      MvPolynomial.aeval (fun i : Fin a ↦ Q₁.coeff i) (monicAlternantQuotient ℤ l) *
        MvPolynomial.aeval (fun i : Fin a ↦ Q₂.coeff i)
          ((-MvPolynomial.X 0 : MvPolynomial (Fin a) ℤ) ^ m) := by
  set P := ∏ i, r₁ i
  set W := (of fun i b : Fin a ↦ r₁ i ^ ((b : ℤ) - (e + ρ b))).det
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ h₁ i
  -- Both alternants in `x = r₁⁻¹` are `P ^ (1 - a)` times alternants in `r₁`.
  have hV' : (of fun i b : Fin a ↦ r₁ i ^ ((b : ℕ) : ℤ)).det = (vandermonde r₁).det := by
    congr 1
    ext i b
    simp
  have hD : (of fun i b : Fin a ↦ (x i : K) ^ (a - 1 - (b : ℕ))).det =
      P ^ (-((a : ℤ) - 1)) * (vandermonde r₁).det := by
    rw [← hV', ← det_of_zpow_add h₁]
    congr 1
    ext i b
    rw [of_apply, of_apply, hx, ← zpow_natCast, inv_zpow', natCast_sub_one_sub]
    congr 1
    ring
  have hA : (of fun i b : Fin a ↦ ((x i ^ (e + ((ρ b + (a - 1 - b) : ℕ) : ℤ)) : Kˣ) : K)).det =
      P ^ (-((a : ℤ) - 1)) * W := by
    rw [← det_of_zpow_add h₁]
    congr 1
    ext i b
    rw [of_apply, of_apply, Units.val_zpow_eq_zpow_val, hx, inv_zpow', Nat.cast_add,
      natCast_sub_one_sub]
    congr 1
    ring
  have hL : (of fun i j : Fin a ↦ r₁ i ^ l j).det = P ^ m * W := by
    rw [← zpow_natCast, ← det_of_zpow_add h₁]
    congr 1
    ext i b
    rw [of_apply, of_apply, ← zpow_natCast, hl]
    congr 1
    ring
  have hS := aeval_mul_det_vandermonde hQ₁ hdeg₁ hr₁ l
  have hN := aeval_coeff_prod_neg_X_zero_pow ha r₂ m
  rw [← hr₂] at hN
  rw [hN]
  have hV : (vandermonde r₁).det ≠ 0 := det_vandermonde_ne_zero_iff.2 hinj
  refine mul_right_cancel₀ (mul_ne_zero (zpow_ne_zero (-((a : ℤ) - 1)) hP) hV) ?_
  rw [hD, hA] at hχ
  linear_combination (P * ∏ i, r₂ i) ^ m * hχ - (∏ i, r₂ i) ^ m * P ^ (-((a : ℤ) - 1)) * hS -
    (∏ i, r₂ i) ^ m * P ^ (-((a : ℤ) - 1)) * hL

/-- **The alternant identity at the eigenvalues themselves.** Let `Q₁ = ∏ (X - r₁ t)` and
`Q₂ = ∏ (X - r₂ t)` be monic of degree `a` odd, with `r₂` injective and nonzero, and let
`x = r₂`. If `χ · det (x_i ^ (a - 1 - b)) = det (x_i ^ (e + ρ_b + a - 1 - b))` and
`l_j = m + e + ρ_{a-1-j} + j`, then `(∏ r₁ ∏ r₂) ^ m · χ` is `(-c_0) ^ m` at the coefficients of
`Q₁` times the Schur polynomial of `l` at those of `Q₂`. -/
theorem prod_mul_prod_pow_mul_eq [NeZero a] (ha : Odd a) {Q₁ Q₂ : K[X]}
    (hQ₂ : Q₂.Monic) (hdeg₂ : Q₂.natDegree = a) {r₁ r₂ : Fin a → K}
    (hr₁ : Q₁ = ∏ t, (X - C (r₁ t))) (hr₂ : Q₂ = ∏ t, (X - C (r₂ t))) (h₂ : ∀ i, r₂ i ≠ 0)
    (hinj : Function.Injective r₂) {x : Fin a → Kˣ} (hx : ∀ i, (x i : K) = r₂ i) {e : ℤ}
    {ρ l : Fin a → ℕ} {m : ℕ} (hl : ∀ j, (l j : ℤ) = m + (e + ρ j.rev) + j) {χ : K}
    (hχ : χ * (of fun i b : Fin a ↦ (x i : K) ^ (a - 1 - (b : ℕ))).det =
      (of fun i b : Fin a ↦ ((x i ^ (e + ((ρ b + (a - 1 - b) : ℕ) : ℤ)) : Kˣ) : K)).det) :
    ((∏ i, r₁ i) * ∏ i, r₂ i) ^ m * χ =
      MvPolynomial.aeval (fun i : Fin a ↦ Q₁.coeff i)
          ((-MvPolynomial.X 0 : MvPolynomial (Fin a) ℤ) ^ m) *
        MvPolynomial.aeval (fun i : Fin a ↦ Q₂.coeff i) (monicAlternantQuotient ℤ l) := by
  set P := ∏ i, r₂ i
  set W := (of fun i j : Fin a ↦ r₂ i ^ (e + ρ j.rev + (j : ℤ))).det
  -- Reversing the columns turns both alternants into alternants with increasing exponents.
  have hD : (of fun i b : Fin a ↦ (x i : K) ^ (a - 1 - (b : ℕ))).det =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin a)) : ℤ) : K) * (vandermonde r₂).det := by
    rw [← det_permute']
    congr 1
    ext i b
    simp only [submatrix_apply, of_apply, id, vandermonde_apply, Fin.revPerm_apply, Fin.val_rev,
      hx]
    congr 1
    omega
  have hA : (of fun i b : Fin a ↦ ((x i ^ (e + ((ρ b + (a - 1 - b) : ℕ) : ℤ)) : Kˣ) : K)).det =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin a)) : ℤ) : K) * W := by
    rw [← det_permute']
    congr 1
    ext i b
    simp only [submatrix_apply, of_apply, id, Units.val_zpow_eq_zpow_val, hx, Fin.revPerm_apply,
      Fin.rev_rev, Fin.val_rev]
    congr 1
    have := b.isLt
    omega
  set s := ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin a)) : ℤ) : K)
  have hL : (of fun i j : Fin a ↦ r₂ i ^ l j).det = P ^ m * W := by
    rw [← zpow_natCast, ← det_of_zpow_add h₂]
    congr 1
    ext i b
    rw [of_apply, of_apply, ← zpow_natCast, hl]
    congr 1
    ring
  have hS := aeval_mul_det_vandermonde hQ₂ hdeg₂ hr₂ l
  have hN := aeval_coeff_prod_neg_X_zero_pow ha r₁ m
  rw [← hr₁] at hN
  rw [hN]
  have hs : s ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin a))) with h | h <;>
      simp [s, h]
  have hV : (vandermonde r₂).det ≠ 0 := det_vandermonde_ne_zero_iff.2 hinj
  refine mul_right_cancel₀ (mul_ne_zero hs hV) ?_
  rw [hD, hA] at hχ
  linear_combination ((∏ i, r₁ i) * P) ^ m * hχ - (∏ i, r₁ i) ^ m * s * hS -
    (∏ i, r₁ i) ^ m * s * hL

end TauCeti
