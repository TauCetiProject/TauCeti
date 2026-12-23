/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.MonicCoeff
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.RingTheory.Polynomial.Resultant.FreeMonic

/-!
# Weyl alternants against Schur polynomials in the coefficients

Let `K` be a field and `r₁, r₂ : Fin a → K` the roots of the monic polynomials
`Q₁ = ∏ (X - r₁ t)` and `Q₂ = ∏ (X - r₂ t)`. Weyl's character formula for a factor
`det ^ e ⊗ 𝕊^ρ` of a representation of `GL_a` at an element with eigenvalues `x` reads
`χ · det (x_i ^ (a - 1 - b)) = det (x_i ^ (e + ρ_b + a - 1 - b))`. When the eigenvalues are
`x = r₁⁻¹`, or `x = r₂`, and are pairwise distinct, this file rewrites `(∏ r₁ ∏ r₂) ^ m · χ` as a
product of two values at the coefficients of `Q₁` and `Q₂`: the Schur polynomial
`TauCeti.monicAlternantQuotient ℤ l` of exponents `l_b = m + b - (e + ρ_b)` (resp.
`l_j = m + e + ρ_{a-1-j} + j`) at the one giving the eigenvalues, and `((-1) ^ a c_0) ^ m`, the
`m`-th power of the product of the roots, at the other. The eigenvalues are units, so the family
giving them (`r₁`, resp. `r₂`) consists of nonzero elements; the other family is arbitrary.

## Main results

* `TauCeti.aeval_coeff_prod_neg_one_pow_mul_X_zero_pow`: `((-1) ^ a c_0) ^ m` at the coefficients
  of `∏ (X - r t)`.
* `TauCeti.prod_mul_prod_pow_mul_eq_aeval_monicAlternantQuotient_mul_aeval_of_inv`: the identity for
  the eigenvalues `r₁⁻¹`.
* `TauCeti.prod_mul_prod_pow_mul_eq_aeval_mul_aeval_monicAlternantQuotient`: the identity for the
  eigenvalues `r₂`.

## Provenance

Adapted from `New.Variety.det_inv_rev_zpow`, `New.Variety.rootCoeffEval_genericSchur_mul_det_zpow`
and `New.Variety.mul_det_alternant_eq_rootCoeffEval_mul_vandermonde` in
`src/Lib/Shimura/Transfer/WeightOccurs.lean` of the community repository
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0),
which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026 Anthropic, PBC. There the
Schur polynomial is evaluated at the roots (`New.Variety.rootCoeffEval`) and the inverted
eigenvalues are reversed; here it is `MvPolynomial.aeval` at the coefficients of
`TauCeti.monicAlternantQuotient ℤ l`, and the exponents `l` absorb the order of the columns. The
determinant identity `TauCeti.det_of_zpow_add` behind them is in
`TauCeti/LinearAlgebra/Vandermonde.lean`.
-/

public section

open Polynomial Matrix Finset

namespace TauCeti

variable {K : Type*} [Field K] {a : ℕ}

/-- `((-1) ^ a c_0) ^ m` takes the value `(∏ r) ^ m` at the coefficients of `∏ (X - r t)`. -/
theorem aeval_coeff_prod_neg_one_pow_mul_X_zero_pow {R : Type*} [CommRing R] [NeZero a]
    (r : Fin a → R) (m : ℕ) :
    MvPolynomial.aeval (fun i : Fin a ↦ (∏ t, (X - C (r t))).coeff i)
      (((-1) ^ a * MvPolynomial.X 0 : MvPolynomial (Fin a) ℤ) ^ m) = (∏ t, r t) ^ m := by
  rw [map_pow, map_mul, map_pow, map_neg, map_one, MvPolynomial.aeval_X, Fin.val_zero,
    coeff_zero_eq_eval_zero, eval_prod]
  simp [Finset.prod_neg, ← mul_assoc, ← mul_pow]

/-- The bialternant formula for the Schur polynomial `monicAlternantQuotient ℤ l` at the
coefficients of `Q = ∏ (X - r t)`, with the factor `(∏ r) ^ m` taken out of the exponents
`l j = m + k j`. -/
private theorem aeval_mul_det_vandermonde {Q : K[X]} {r : Fin a → K}
    (hr : Q = ∏ t, (X - C (r t))) (hne : ∀ i, r i ≠ 0) {l : Fin a → ℕ} {m : ℕ} {k : Fin a → ℤ}
    (hl : ∀ j, (l j : ℤ) = m + k j) :
    MvPolynomial.aeval (fun i : Fin a ↦ Q.coeff i) (monicAlternantQuotient ℤ l) *
        (vandermonde r).det = (∏ i, r i) ^ m * (of fun i j : Fin a ↦ r i ^ k j).det := by
  have hQ : Q.Monic := hr ▸ monic_prod_of_monic _ _ fun t _ ↦ monic_X_sub_C (r t)
  have hdeg : Q.natDegree = a := by
    rw [hr, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  have h : MvPolynomial.aeval (fun i : Fin a ↦ Q.coeff i) (monicAlternantQuotient ℤ l) *
      (vandermonde r).det = (of fun i j : Fin a ↦ r i ^ l j).det :=
    map_monicAlternantQuotient_mul_det_vandermonde l r _
      ((map_aeval_coeff_freeMonic (R := ℤ) hQ hdeg).trans hr)
  rw [h, ← zpow_natCast, ← det_of_zpow_add hne]
  simp only [← hl, zpow_natCast]

/-- The cast of `a - 1 - b` for `b : Fin a`. -/
private theorem natCast_sub_one_sub (b : Fin a) : ((a - 1 - b : ℕ) : ℤ) = a - 1 - b := by
  have := b.isLt
  omega

/-- **The alternant identity at inverted eigenvalues.** Let `Q₁ = ∏ (X - r₁ t)` and
`Q₂ = ∏ (X - r₂ t)` be of degree `a`, with `r₁` injective, and let the units `x` be `r₁⁻¹`. If
`χ · det (x_i ^ (a - 1 - b)) = det (x_i ^ (e + ρ_b + a - 1 - b))` and `l_b = m + b - (e + ρ_b)`,
then `(∏ r₁ ∏ r₂) ^ m · χ` is the Schur polynomial of `l` at the coefficients of `Q₁` times
`((-1) ^ a c_0) ^ m` at those of `Q₂`. -/
theorem prod_mul_prod_pow_mul_eq_aeval_monicAlternantQuotient_mul_aeval_of_inv [NeZero a]
    {Q₁ Q₂ : K[X]} {r₁ r₂ : Fin a → K} (hr₁ : Q₁ = ∏ t, (X - C (r₁ t)))
    (hr₂ : Q₂ = ∏ t, (X - C (r₂ t))) (hinj : Function.Injective r₁) {x : Fin a → Kˣ}
    (hx : ∀ i, (x i : K) = (r₁ i)⁻¹) {e : ℤ} {ρ l : Fin a → ℕ} {m : ℕ}
    (hl : ∀ b, (l b : ℤ) = m + b - (e + ρ b)) {χ : K}
    (hχ : χ * (of fun i b : Fin a ↦ (x i : K) ^ (a - 1 - (b : ℕ))).det =
      (of fun i b : Fin a ↦ ((x i ^ (e + ((ρ b + (a - 1 - b) : ℕ) : ℤ)) : Kˣ) : K)).det) :
    ((∏ i, r₁ i) * ∏ i, r₂ i) ^ m * χ =
      MvPolynomial.aeval (fun i : Fin a ↦ Q₁.coeff i) (monicAlternantQuotient ℤ l) *
        MvPolynomial.aeval (fun i : Fin a ↦ Q₂.coeff i)
          (((-1) ^ a * MvPolynomial.X 0 : MvPolynomial (Fin a) ℤ) ^ m) := by
  have h₁ (i : Fin a) : r₁ i ≠ 0 := fun h ↦ (x i).ne_zero (by rw [hx, h, _root_.inv_zero])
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
  have hS := aeval_mul_det_vandermonde hr₁ h₁ (l := l) (m := m)
    (k := fun b ↦ (b : ℤ) - (e + ρ b)) fun b ↦ by rw [hl]; ring
  have hN := aeval_coeff_prod_neg_one_pow_mul_X_zero_pow r₂ m
  rw [← hr₂] at hN
  rw [hN]
  have hV : (vandermonde r₁).det ≠ 0 := det_vandermonde_ne_zero_iff.2 hinj
  refine mul_right_cancel₀ (mul_ne_zero (zpow_ne_zero (-((a : ℤ) - 1)) hP) hV) ?_
  rw [hD, hA] at hχ
  linear_combination (P * ∏ i, r₂ i) ^ m * hχ - (∏ i, r₂ i) ^ m * P ^ (-((a : ℤ) - 1)) * hS

/-- **The alternant identity at the eigenvalues themselves.** Let `Q₁ = ∏ (X - r₁ t)` and
`Q₂ = ∏ (X - r₂ t)` be of degree `a`, with `r₂` injective, and let the units `x` be `r₂`. If
`χ · det (x_i ^ (a - 1 - b)) = det (x_i ^ (e + ρ_b + a - 1 - b))` and
`l_j = m + e + ρ_{a-1-j} + j`, then `(∏ r₁ ∏ r₂) ^ m · χ` is `((-1) ^ a c_0) ^ m` at the
coefficients of `Q₁` times the Schur polynomial of `l` at those of `Q₂`. -/
theorem prod_mul_prod_pow_mul_eq_aeval_mul_aeval_monicAlternantQuotient [NeZero a]
    {Q₁ Q₂ : K[X]} {r₁ r₂ : Fin a → K} (hr₁ : Q₁ = ∏ t, (X - C (r₁ t)))
    (hr₂ : Q₂ = ∏ t, (X - C (r₂ t))) (hinj : Function.Injective r₂) {x : Fin a → Kˣ}
    (hx : ∀ i, (x i : K) = r₂ i) {e : ℤ} {ρ l : Fin a → ℕ} {m : ℕ}
    (hl : ∀ j, (l j : ℤ) = m + (e + ρ j.rev) + j) {χ : K}
    (hχ : χ * (of fun i b : Fin a ↦ (x i : K) ^ (a - 1 - (b : ℕ))).det =
      (of fun i b : Fin a ↦ ((x i ^ (e + ((ρ b + (a - 1 - b) : ℕ) : ℤ)) : Kˣ) : K)).det) :
    ((∏ i, r₁ i) * ∏ i, r₂ i) ^ m * χ =
      MvPolynomial.aeval (fun i : Fin a ↦ Q₁.coeff i)
          (((-1) ^ a * MvPolynomial.X 0 : MvPolynomial (Fin a) ℤ) ^ m) *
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
  have hS := aeval_mul_det_vandermonde hr₂ (fun i ↦ hx i ▸ (x i).ne_zero) (l := l) (m := m)
    (k := fun j ↦ e + ρ j.rev + (j : ℤ)) fun j ↦ by rw [hl]; ring
  have hN := aeval_coeff_prod_neg_one_pow_mul_X_zero_pow r₁ m
  rw [← hr₁] at hN
  rw [hN]
  have hs : s ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin a))) with h | h <;>
      simp [s, h]
  have hV : (vandermonde r₂).det ≠ 0 := det_vandermonde_ne_zero_iff.2 hinj
  refine mul_right_cancel₀ (mul_ne_zero hs hV) ?_
  rw [hD, hA] at hχ
  linear_combination ((∏ i, r₁ i) * P) ^ m * hχ - (∏ i, r₁ i) ^ m * s * hS

end TauCeti
