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

import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Lagrange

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
* `TauCeti.sum_aeval_lagrangeBasis_mul_map_monicAlternantQuotient`: Lagrange scaling identity in
  `K[X]` for distinct roots `r : Fin a ↪ K` over a field `K`.

## Provenance

Adapted from `New.Variety.genericSchur`, `New.Variety.rootCoeffEval_genericSchur_mul_det`,
`New.Variety.sum_aeval_lagrange_basis_mul_C_pow`, and `New.Variety.sum_lagrange_smul_rootCoeffEval`
in `src/Lib/General/Combinatorics.lean` of grh-lean (https://github.com/lsernau/grh-lean, commit
`72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).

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
