/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing

import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Data.Fin.Rev
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.RingTheory.Polynomial.Resultant.FreeMonic

/-!
# Alternant quotients in the coefficients of a monic polynomial

For a commutative ring `R₀` and an exponent tuple `l : Fin a → ℕ`, the **division-free alternant
quotient in the coefficients of a monic polynomial**
`TauCeti.monicAlternantQuotient R₀ l : MvPolynomial (Fin a) R₀` is defined without division as the
determinant of the `a × a` matrix whose `(k, j)` entry is the `k`-th coefficient of
`X ^ l j %ₘ Polynomial.freeMonic R₀ a`.

For any commutative `R₀`-algebra `R` and any `R₀`-algebra homomorphism
`φ : MvPolynomial (Fin a) R₀ →ₐ[R₀] R` specializing `Polynomial.freeMonic R₀ a` to
`∏ i, (X - C (r i))` (such as `(MvPolynomial.mapEquivMonic R₀ R a).symm` applied to that monic
polynomial), evaluating `monicAlternantQuotient R₀ l` via `φ` satisfies the division-free
bialternant formula (`TauCeti.map_monicAlternantQuotient_mul_det_vandermonde`):

`φ (monicAlternantQuotient R₀ l) * (vandermonde r).det = det (r i ^ l j)`.

When `l = λ + δ` is strictly decreasing (with `δ` the staircase `(a - 1, …, 0)`),
`φ (monicAlternantQuotient R₀ l)` is the Schur polynomial `s_λ(r)` up to the sign determined by
Mathlib's `Matrix.vandermonde` ordering; for an arbitrary exponent tuple `l`, it equals a Schur
polynomial up to sign or vanishes (when `l` has a repeated entry).

Over a field `K`, multiplying by Lagrange interpolation basis polynomials and summing over `i`
yields the scaling identity (`TauCeti.sum_aeval_lagrangeBasis_mul_map_monicAlternantQuotient`):
if `ψ i` specializes `Polynomial.freeMonic R₀ a` to the monic polynomial with `r i` scaled by `X`,
then

`∑ i, aeval (X * C (r i)) (Lagrange.basis univ r i) * ψ i (monicAlternantQuotient R₀ l) =
  C (φ (monicAlternantQuotient R₀ l)) * ∑ j, X ^ l j`.

## Main definitions and results

* `TauCeti.monicAlternantQuotient`, `TauCeti.monicAlternantQuotient_def`: division-free alternant
  quotient in the `a` coefficients of `Polynomial.freeMonic R₀ a`, for an arbitrary exponent tuple
  `l : Fin a → ℕ`.
* `TauCeti.map_monicAlternantQuotient_mul_det_vandermonde`: division-free bialternant formula over
  any commutative `R₀`-algebra `R`.
* `TauCeti.aeval_coeff_monicAlternantQuotient_mul_det_vandermonde`: the bialternant formula at the
  coefficients of `∏ i, (X - C (r i))` for nonzero `r i` in a field, with a power of `∏ i, r i`
  taken out of the exponents.
* `TauCeti.aeval_coeff_prod_neg_one_pow_mul_X_zero_pow`: `((-1) ^ a * X 0) ^ m` at the coefficients
  of `∏ i, (X - C (r i))` is `(∏ i, r i) ^ m`.
* `TauCeti.prod_pow_mul_eq_aeval_monicAlternantQuotient_of_inv`,
  `TauCeti.prod_pow_mul_eq_aeval_monicAlternantQuotient`: the alternants of Weyl's character formula
  at the eigenvalues `r⁻¹` or `r` of one matrix, as the alternant quotient at the coefficients of
  `∏ i, (X - C (r i))`.
* `TauCeti.sum_aeval_lagrangeBasis_mul_map_monicAlternantQuotient`: Lagrange scaling identity in
  `K[X]` for distinct roots `r : Fin a ↪ K` over a field `K`.

## Provenance

Adapted from `New.Variety.genericSchur`, `New.Variety.rootCoeffEval_genericSchur_mul_det`,
`New.Variety.sum_aeval_lagrange_basis_mul_C_pow`, and `New.Variety.sum_lagrange_smul_rootCoeffEval`
in `src/Lib/General/Combinatorics.lean` of grh-lean (https://github.com/lsernau/grh-lean, commit
`72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).

`aeval_coeff_monicAlternantQuotient_mul_det_vandermonde` is adapted from
`New.Variety.rootCoeffEval_genericSchur_mul_det_zpow` in
`src/Lib/Shimura/Transfer/WeightOccurs.lean` of its descendant
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC). There the Schur polynomial is evaluated at the roots
(`New.Variety.rootCoeffEval`); here `monicAlternantQuotient R₀ l` is evaluated by
`MvPolynomial.aeval` at the coefficients of the polynomial with these roots.

`prod_pow_mul_eq_aeval_monicAlternantQuotient_of_inv` and
`prod_pow_mul_eq_aeval_monicAlternantQuotient` are adapted from `New.Variety.det_inv_rev_zpow` and
`New.Variety.mul_det_alternant_eq_rootCoeffEval_mul_vandermonde` in the same file of the same
repository. There the inverted eigenvalues are reversed; here the exponents absorb the order of the
columns.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter I, §3.
-/

public section

noncomputable section

open Matrix Polynomial Finset Lagrange

namespace TauCeti

/-! ### Generic alternant quotients in monic coefficients and the bialternant formula -/

/-- For a commutative ring `R₀` and exponents `l : Fin a → ℕ`, the determinant of the matrix of
coefficients of the remainders `X ^ l j %ₘ Polynomial.freeMonic R₀ a` in degrees `< a`. -/
def monicAlternantQuotient (R₀ : Type*) [CommRing R₀] {a : ℕ} (l : Fin a → ℕ) :
    MvPolynomial (Fin a) R₀ :=
  (Matrix.of fun k j : Fin a ↦ (X ^ l j %ₘ freeMonic R₀ a).coeff k.val).det

/-- Definitional expansion of `monicAlternantQuotient R₀ l` as a determinant of remainder
coefficients. -/
theorem monicAlternantQuotient_def (R₀ : Type*) [CommRing R₀] {a : ℕ} (l : Fin a → ℕ) :
    monicAlternantQuotient R₀ l =
      (Matrix.of fun k j : Fin a ↦ (X ^ l j %ₘ freeMonic R₀ a).coeff k.val).det := (rfl)

/-- **Division-free bialternant formula in monic coefficients.** Over any commutative `R₀`-algebra
`R`, if `φ : MvPolynomial (Fin a) R₀ →ₐ[R₀] R` maps `Polynomial.freeMonic R₀ a` to
`∏ i, (X - C (r i))`, then `φ (monicAlternantQuotient R₀ l) * (vandermonde r).det` equals the
generalized Vandermonde determinant `det (r i ^ l j)`. -/
theorem map_monicAlternantQuotient_mul_det_vandermonde {a : ℕ} {R₀ R : Type*}
    [CommRing R₀] [CommRing R] [Algebra R₀ R] (l : Fin a → ℕ) (r : Fin a → R)
    (φ : MvPolynomial (Fin a) R₀ →ₐ[R₀] R)
    (hφ : (freeMonic R₀ a).map (φ : _ →+* R) = ∏ t : Fin a, (X - C (r t))) :
    φ (monicAlternantQuotient R₀ l) * (vandermonde r).det =
      (Matrix.of fun i j : Fin a ↦ r i ^ l j).det := by
  nontriviality R
  have : Nontrivial R₀ := (algebraMap R₀ R).domain_nontrivial
  have hrem (i j : Fin a) : (X ^ l j %ₘ freeMonic R₀ a).eval₂ (φ : _ →+* R) (r i) = r i ^ l j := by
    have hroot : (freeMonic R₀ a).eval₂ (φ : _ →+* R) (r i) = 0 := by
      rw [eval₂_eq_eval_map, hφ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [eval₂_modByMonic_eq_self_of_root hroot, eval₂_X_pow]
  have hmul : vandermonde r *
      φ.mapMatrix (Matrix.of fun k j : Fin a ↦ (X ^ l j %ₘ freeMonic R₀ a).coeff k.val) =
        Matrix.of fun i j : Fin a ↦ r i ^ l j := by
    ext i j
    rw [Matrix.of_apply, ← hrem i j, Matrix.mul_apply]
    have hdeg : (X ^ l j %ₘ freeMonic R₀ a).degree < a :=
      (degree_modByMonic_lt _ (monic_freeMonic R₀ a)).trans_eq (degree_freeMonic R₀ a)
    rw [eval₂_eq_sum, ← Polynomial.sum_fin (fun k c ↦ (φ : _ →+* R) c * r i ^ k) (by simp) hdeg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [vandermonde_apply, mul_comm]
  rw [monicAlternantQuotient_def, mul_comm, AlgHom.map_det, ← det_mul, hmul]

/-- **The bialternant formula at the coefficients of a split polynomial.** For nonzero `r i` in a
field and exponents `l j = m + k j` with `k j` an integer, the value of
`monicAlternantQuotient R₀ l` at the coefficients of `∏ t, (X - C (r t))`, times
`(vandermonde r).det`, is `(∏ i, r i) ^ m * det (r i ^ k j)`. -/
theorem aeval_coeff_monicAlternantQuotient_mul_det_vandermonde {a : ℕ} {R₀ K : Type*}
    [CommRing R₀] [Field K] [Algebra R₀ K] {r : Fin a → K} (hr : ∀ i, r i ≠ 0) {l : Fin a → ℕ}
    {m : ℕ} {k : Fin a → ℤ} (hl : ∀ j, (l j : ℤ) = m + k j) :
    MvPolynomial.aeval (fun i : Fin a ↦ (∏ t, (X - C (r t))).coeff i)
        (monicAlternantQuotient R₀ l) * (vandermonde r).det =
      (∏ i, r i) ^ m * (Matrix.of fun i j : Fin a ↦ r i ^ k j).det := by
  have h : MvPolynomial.aeval (fun i : Fin a ↦ (∏ t, (X - C (r t))).coeff i)
      (monicAlternantQuotient R₀ l) * (vandermonde r).det =
        (Matrix.of fun i j : Fin a ↦ r i ^ l j).det :=
    map_monicAlternantQuotient_mul_det_vandermonde l r _
      (map_aeval_coeff_freeMonic (monic_prod_X_sub_C r univ) (by simp))
  rw [h, ← zpow_natCast, ← det_of_zpow_add hr]
  simp only [← hl, zpow_natCast]

/-- `((-1) ^ a * X 0) ^ m` takes the value `(∏ t, r t) ^ m` at the coefficients of
`∏ t, (X - C (r t))`. -/
theorem aeval_coeff_prod_neg_one_pow_mul_X_zero_pow {a : ℕ} {R₀ R : Type*} [CommRing R₀]
    [CommRing R] [Algebra R₀ R] [NeZero a] (r : Fin a → R) (m : ℕ) :
    MvPolynomial.aeval (fun i : Fin a ↦ (∏ t, (X - C (r t))).coeff i)
      (((-1) ^ a * MvPolynomial.X 0 : MvPolynomial (Fin a) R₀) ^ m) = (∏ t, r t) ^ m := by
  rw [map_pow, map_mul, map_pow, map_neg, map_one, MvPolynomial.aeval_X, Fin.val_zero,
    coeff_zero_eq_eval_zero, eval_prod]
  simp [Finset.prod_neg, ← mul_assoc, ← mul_pow]

/-! ### Weyl alternants against alternant quotients in the coefficients -/

section Alternant

variable {R₀ K : Type*} [CommRing R₀] [Field K] [Algebra R₀ K] {a : ℕ}

/-- **The alternant identity at inverted eigenvalues.** Let `r` be injective and let the units `x`
be `r⁻¹`. If `χ · det (x_i ^ (a - 1 - b)) = det (x_i ^ (e + ρ_b + a - 1 - b))`, as in Weyl's
character formula, and `l_b = m + b - (e + ρ_b)`, then `(∏ r) ^ m · χ` is the alternant quotient
`monicAlternantQuotient R₀ l` at the coefficients of `∏ (X - r t)`. When `l` is strictly increasing,
this is the value of a Schur polynomial at the roots `r`. -/
theorem prod_pow_mul_eq_aeval_monicAlternantQuotient_of_inv {r : Fin a → K}
    (hinj : Function.Injective r) {x : Fin a → Kˣ} (hx : ∀ i, (x i : K) = (r i)⁻¹) {e : ℤ}
    {ρ l : Fin a → ℕ} {m : ℕ} (hl : ∀ b, (l b : ℤ) = m + b - (e + ρ b)) {χ : K}
    (hχ : χ * (of fun i b : Fin a ↦ (x i : K) ^ (a - 1 - (b : ℕ))).det =
      (of fun i b : Fin a ↦ ((x i ^ (e + ((ρ b + (a - 1 - b) : ℕ) : ℤ)) : Kˣ) : K)).det) :
    (∏ i, r i) ^ m * χ =
      MvPolynomial.aeval (fun i : Fin a ↦ (∏ t, (X - C (r t))).coeff i)
        (monicAlternantQuotient R₀ l) := by
  have hr (i : Fin a) : r i ≠ 0 := fun h ↦ (x i).ne_zero (by rw [hx, h, _root_.inv_zero])
  set P := ∏ i, r i
  set W := (of fun i b : Fin a ↦ r i ^ ((b : ℤ) - (e + ρ b))).det
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ hr i
  -- Both alternants in `x = r⁻¹` are `P ^ (1 - a)` times alternants in `r`.
  have hV' : (of fun i b : Fin a ↦ r i ^ ((b : ℕ) : ℤ)).det = (vandermonde r).det := by
    congr 1
    ext i b
    simp
  have hD : (of fun i b : Fin a ↦ (x i : K) ^ (a - 1 - (b : ℕ))).det =
      P ^ (-((a : ℤ) - 1)) * (vandermonde r).det := by
    rw [← hV', ← det_of_zpow_add hr]
    congr 1
    ext i b
    rw [of_apply, of_apply, hx, ← zpow_natCast, _root_.inv_zpow', Nat.sub_sub,
      Nat.add_comm 1, ← Fin.val_rev, Fin.natCast_val_rev]
    congr 1
    ring
  have hA : (of fun i b : Fin a ↦ ((x i ^ (e + ((ρ b + (a - 1 - b) : ℕ) : ℤ)) : Kˣ) : K)).det =
      P ^ (-((a : ℤ) - 1)) * W := by
    rw [← det_of_zpow_add hr]
    congr 1
    ext i b
    rw [of_apply, of_apply, Units.val_zpow_eq_zpow_val, hx, _root_.inv_zpow', Nat.cast_add,
      Nat.sub_sub, Nat.add_comm 1, ← Fin.val_rev, Fin.natCast_val_rev]
    congr 1
    ring
  have hS := aeval_coeff_monicAlternantQuotient_mul_det_vandermonde (R₀ := R₀) hr (l := l) (m := m)
    (k := fun b ↦ (b : ℤ) - (e + ρ b)) fun b ↦ by rw [hl]; ring
  have hV : (vandermonde r).det ≠ 0 := det_vandermonde_ne_zero_iff.2 hinj
  refine mul_right_cancel₀ (mul_ne_zero (zpow_ne_zero (-((a : ℤ) - 1)) hP) hV) ?_
  rw [hD, hA] at hχ
  linear_combination P ^ m * hχ - P ^ (-((a : ℤ) - 1)) * hS

/-- **The alternant identity at the eigenvalues themselves.** Let `r` be injective and let the
units `x` be `r`. If `χ · det (x_i ^ (a - 1 - b)) = det (x_i ^ (e + ρ_b + a - 1 - b))`, as in Weyl's
character formula, and `l_j = m + e + ρ_{a-1-j} + j`, then `(∏ r) ^ m · χ` is the alternant
quotient `monicAlternantQuotient R₀ l` at the coefficients of `∏ (X - r t)`. When `l` is strictly
increasing, this is the value of a Schur polynomial at the roots `r`. -/
theorem prod_pow_mul_eq_aeval_monicAlternantQuotient {r : Fin a → K}
    (hinj : Function.Injective r) {x : Fin a → Kˣ} (hx : ∀ i, (x i : K) = r i) {e : ℤ}
    {ρ l : Fin a → ℕ} {m : ℕ} (hl : ∀ j, (l j : ℤ) = m + (e + ρ j.rev) + j) {χ : K}
    (hχ : χ * (of fun i b : Fin a ↦ (x i : K) ^ (a - 1 - (b : ℕ))).det =
      (of fun i b : Fin a ↦ ((x i ^ (e + ((ρ b + (a - 1 - b) : ℕ) : ℤ)) : Kˣ) : K)).det) :
    (∏ i, r i) ^ m * χ =
      MvPolynomial.aeval (fun i : Fin a ↦ (∏ t, (X - C (r t))).coeff i)
        (monicAlternantQuotient R₀ l) := by
  set P := ∏ i, r i
  set W := (of fun i j : Fin a ↦ r i ^ (e + ρ j.rev + (j : ℤ))).det
  -- Reversing the columns turns both alternants into alternants with increasing exponents.
  have hD : (of fun i b : Fin a ↦ (x i : K) ^ (a - 1 - (b : ℕ))).det =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin a)) : ℤ) : K) * (vandermonde r).det := by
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
  have hS := aeval_coeff_monicAlternantQuotient_mul_det_vandermonde (R₀ := R₀)
    (fun i ↦ hx i ▸ (x i).ne_zero) (l := l) (m := m)
    (k := fun j ↦ e + ρ j.rev + (j : ℤ)) fun j ↦ by rw [hl]; ring
  have hs : s ≠ 0 := Int.cast_units_ne_zero _
  have hV : (vandermonde r).det ≠ 0 := det_vandermonde_ne_zero_iff.2 hinj
  refine mul_right_cancel₀ (mul_ne_zero hs hV) ?_
  rw [hD, hA] at hχ
  linear_combination P ^ m * hχ - s * hS

end Alternant

/-! ### Lagrange scaling identity -/

/-- **Lagrange scaling identity for alternant quotients.** For distinct elements `r : Fin a ↪ K`
of a field `K` (an `R₀`-algebra) and exponents `l : Fin a → ℕ`, if `φ` specializes
`Polynomial.freeMonic R₀ a` to `∏ i, (X - C (r i))` and each `ψ i` specializes it to the monic
polynomial with `r i` scaled by `X` in `K[X]`, then summing `ψ i (monicAlternantQuotient R₀ l)`
against the Lagrange basis polynomials evaluated at `X * C (r i)` multiplies
`C (φ (monicAlternantQuotient R₀ l))` by `∑ j, X ^ l j`. -/
theorem sum_aeval_lagrangeBasis_mul_map_monicAlternantQuotient {a : ℕ} {R₀ K : Type*}
    [CommRing R₀] [Field K] [Algebra R₀ K] (l : Fin a → ℕ) (r : Fin a ↪ K)
    (φ : MvPolynomial (Fin a) R₀ →ₐ[R₀] K)
    (hφ : (freeMonic R₀ a).map (φ : _ →+* K) = ∏ t : Fin a, (X - C (r t)))
    (ψ : Fin a → (MvPolynomial (Fin a) R₀ →ₐ[R₀] K[X]))
    (hψ : ∀ i : Fin a, (freeMonic R₀ a).map (ψ i : _ →+* K[X]) =
      ∏ k : Fin a, (X - C ((if k = i then X else 1) * C (r k)))) :
    ∑ i : Fin a, aeval (X * C (r i)) (Lagrange.basis Finset.univ r i) *
        ψ i (monicAlternantQuotient R₀ l) =
      C (φ (monicAlternantQuotient R₀ l)) * ∑ j : Fin a, X ^ l j := by
  refine mul_right_cancel₀ (b := (vandermonde (C ∘ r)).det)
    (det_vandermonde_ne_zero_iff.2 (C_injective.comp r.injective)) ?_
  have hschur : C (φ (monicAlternantQuotient R₀ l)) * (vandermonde (C ∘ r)).det =
      (Matrix.of fun k j : Fin a ↦ C (r k) ^ l j).det := by
    let φC : MvPolynomial (Fin a) R₀ →ₐ[R₀] K[X] :=
      (Polynomial.CAlgHom (R := R₀) (A := K)).comp φ
    have hφC : (freeMonic R₀ a).map (φC : _ →+* K[X]) = ∏ t : Fin a, (X - C (C (r t))) := by
      have hcomp : (φC : MvPolynomial (Fin a) R₀ →+* K[X]) =
          Polynomial.C.comp (φ : MvPolynomial (Fin a) R₀ →+* K) :=
        RingHom.ext fun x ↦ by simp [φC, Polynomial.CAlgHom_apply]
      rw [hcomp, ← Polynomial.map_map, hφ, Polynomial.map_prod]
      simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact map_monicAlternantQuotient_mul_det_vandermonde l (C ∘ r) φC hφC
  have hreplace (i : Fin a) :
      aeval (X * C (r i)) (Lagrange.basis Finset.univ r i) * (vandermonde (C ∘ r)).det =
        (vandermonde fun k ↦ (if k = i then X else 1) * C (r k)).det := by
    rw [← smul_eq_mul, ← det_updateRow_sum _ i fun k ↦
      aeval (X * C (r i)) (Lagrange.basis Finset.univ r k)]
    congr 1
    ext k j : 1
    by_cases hk : k = i
    · subst hk
      have hlag := Lagrange.sum_aeval_basis_mul_algebraMap_pow (A := K[X]) (s := Finset.univ)
        r.injective.injOn (C (r k) * X) (j := j) (by simp)
      simp only [Polynomial.algebraMap_eq] at hlag
      simpa [vandermonde_apply, Finset.sum_apply] using hlag
    · simp [hk, vandermonde_apply]
  have hleft (i : Fin a) : aeval (X * C (r i)) (Lagrange.basis Finset.univ r i) *
      ψ i (monicAlternantQuotient R₀ l) * (vandermonde (C ∘ r)).det =
      (Matrix.of fun k j : Fin a ↦ ((if k = i then X else 1) * C (r k)) ^ l j).det := by
    rw [mul_right_comm, hreplace i, mul_comm,
      map_monicAlternantQuotient_mul_det_vandermonde l _ (ψ i) (hψ i)]
  rw [Finset.sum_mul, mul_right_comm, hschur, Finset.sum_congr rfl fun i _ ↦ hleft i]
  set A : Matrix (Fin a) (Fin a) K[X] := Matrix.of fun k j ↦ C (r k) ^ l j
  have hrow (i : Fin a) :
      Matrix.of (fun k j : Fin a ↦ ((if k = i then X else 1) * C (r k)) ^ l j) =
        A.updateRow i fun j ↦ X ^ l j * A i j := by
    ext k j : 1
    by_cases hk : k = i
    · subst hk; simp [A, mul_pow]; ring
    · simp [A, hk]
  simp_rw [hrow]
  rw [Matrix.sum_det_updateRow_mul_row, mul_comm]

end TauCeti

end
