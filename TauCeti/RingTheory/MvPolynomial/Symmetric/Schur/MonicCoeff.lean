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

import TauCeti.LinearAlgebra.Lagrange
import TauCeti.RingTheory.Polynomial.Resultant.FreeMonic

/-!
# Alternant quotients in the coefficients of a monic polynomial

For a commutative ring `R₀` and an exponent tuple `l : Fin a → ℕ`, the **division-free alternant
quotient in the coefficients of a monic polynomial**
`TauCeti.monicAlternantQuotient R₀ l : MvPolynomial (Fin a) R₀` is defined without division as the
determinant of the `a × a` matrix whose `(k, j)` entry is the `k`-th coefficient of
`X ^ l j %ₘ Polynomial.freeMonic R₀ a`.

Given a multiset `s : Multiset R` over an `R₀`-algebra `R`, `s.rootCoeffEval` evaluates
`MvPolynomial (Fin a) R₀` at the coefficients of `∏ t ∈ s, (X - C t)` in degrees `< a`. Writing
`q_l(r) := (Finset.univ.val.map r).rootCoeffEval (monicAlternantQuotient R₀ l)` for `r : Fin a → R`,
evaluating `monicAlternantQuotient R₀ l` at the coefficients of `∏ i, (X - C (r i))` satisfies the
division-free bialternant formula
(`TauCeti.rootCoeffEval_monicAlternantQuotient_mul_det_vandermonde`) over any commutative
`R₀`-algebra `R`:

`q_l(r) * (vandermonde r).det = det (r i ^ l j)`.

When `l = λ + δ` is strictly decreasing (with `δ` the staircase `(a - 1, …, 0)`), `q_l(r)` is the
Schur polynomial `s_λ(r)` up to the sign determined by Mathlib's `Matrix.vandermonde` ordering; for
an arbitrary exponent tuple `l`, it equals a Schur polynomial up to sign or vanishes (when `l` has
a repeated entry).

Over a field `K`, multiplying by Lagrange interpolation basis polynomials and summing over `i`
yields the scaling identity
(`TauCeti.sum_aeval_lagrangeBasis_mul_rootCoeffEval_monicAlternantQuotient`):

`∑ i, aeval (X * C (r i)) (Lagrange.basis univ r i) * q_l(r₁, …, X rᵢ, …, rₐ) =
  C (q_l(r)) * ∑ j, X ^ l j`.

## Main definitions and results

* `TauCeti.monicAlternantQuotient`, `TauCeti.monicAlternantQuotient_def`: division-free alternant
  quotient in the `a` coefficients of `Polynomial.freeMonic R₀ a`, for an arbitrary exponent tuple
  `l : Fin a → ℕ`.
* `Multiset.rootCoeffEval`, `Multiset.rootCoeffEval_def`, `Multiset.rootCoeffEval_X`:
  `R₀`-algebra homomorphism evaluating `MvPolynomial (Fin a) R₀` at the coefficients of
  `∏ t ∈ s, (X - C t)`.
* `Multiset.rootCoeffEval_map`: `Multiset.rootCoeffEval` commutes with `R₀`-algebra homomorphisms
  applied to the multiset of roots.
* `Multiset.map_rootCoeffEval_freeMonic`: `s.rootCoeffEval` specializes `Polynomial.freeMonic R₀ a`
  to `∏ t ∈ s, (X - C t)` when `s` has cardinality `a`.
* `TauCeti.rootCoeffEval_monicAlternantQuotient_mul_det_vandermonde`: division-free bialternant
  formula over any commutative `R₀`-algebra `R`.
* `TauCeti.sum_aeval_lagrangeBasis_mul_rootCoeffEval_monicAlternantQuotient`: Lagrange scaling
  identity in `K[X]` for distinct roots `r : Fin a ↪ K` over a field `K`.

## Provenance

Adapted from `New.Variety.genericSchur`, `New.Variety.rootCoeffEval`,
`New.Variety.rootCoeffEval_map`, `New.Variety.rootCoeffEval_genericSchur_mul_det`,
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

/-! ### Evaluation at coefficients of a monic polynomial from its multiset of roots -/

namespace Multiset

/-- Evaluation of `MvPolynomial (Fin a) R₀` at the coefficients of degree `< a` of the monic
polynomial `∏ t ∈ s, (X - C t)`. -/
def rootCoeffEval {a : ℕ} {R₀ R : Type*} [CommSemiring R₀] [CommRing R] [Algebra R₀ R]
    (s : Multiset R) : MvPolynomial (Fin a) R₀ →ₐ[R₀] R :=
  MvPolynomial.aeval fun i : Fin a ↦ (s.map fun t : R ↦ X - C t).prod.coeff i.val

/-- Definitional expansion of `s.rootCoeffEval` as `MvPolynomial.aeval`. -/
theorem rootCoeffEval_def {a : ℕ} {R₀ R : Type*} [CommSemiring R₀] [CommRing R] [Algebra R₀ R]
    (s : Multiset R) :
    s.rootCoeffEval (a := a) (R₀ := R₀) =
      MvPolynomial.aeval fun i : Fin a ↦ (s.map fun t : R ↦ X - C t).prod.coeff i.val := (rfl)

/-- `s.rootCoeffEval` sends the `i`-th variable to the `i`-th coefficient of
`∏ t ∈ s, (X - C t)`. -/
@[simp]
theorem rootCoeffEval_X {a : ℕ} {R₀ R : Type*} [CommSemiring R₀] [CommRing R] [Algebra R₀ R]
    (s : Multiset R) (i : Fin a) :
    s.rootCoeffEval (a := a) (R₀ := R₀) (MvPolynomial.X i) =
      (s.map fun t : R ↦ X - C t).prod.coeff i.val := by
  simp [rootCoeffEval_def]

/-- `Multiset.rootCoeffEval` commutes with `R₀`-algebra homomorphisms applied to the multiset of
roots. -/
@[simp]
theorem rootCoeffEval_map {a : ℕ} {R₀ R S F : Type*} [CommSemiring R₀] [CommRing R] [CommRing S]
    [Algebra R₀ R] [Algebra R₀ S] [FunLike F R S] [AlgHomClass F R₀ R S] (f : F) (s : Multiset R)
    (q : MvPolynomial (Fin a) R₀) :
    (s.map f).rootCoeffEval (a := a) (R₀ := R₀) q =
      f (s.rootCoeffEval (a := a) (R₀ := R₀) q) := by
  have h : (s.map f).rootCoeffEval (a := a) (R₀ := R₀) =
      (AlgHom.ofClass (R := R₀) f).comp (s.rootCoeffEval (a := a) (R₀ := R₀)) :=
    MvPolynomial.algHom_ext fun i ↦ by
      have := Polynomial.coeff_map (p := (s.map fun t : R ↦ X - C t).prod) (f : R →+* S) i
      simpa [Polynomial.map_multiset_prod, Multiset.map_map] using this
  exact DFunLike.congr_fun h q

/-- Mapping `Polynomial.freeMonic R₀ a` along `s.rootCoeffEval`, for a multiset `s` of
cardinality `a`, gives `∏ t ∈ s, (X - C t)`. -/
@[simp]
theorem map_rootCoeffEval_freeMonic {a : ℕ} {R₀ R : Type*} [CommRing R₀] [CommRing R]
    [Algebra R₀ R] (s : Multiset R) (hs : Multiset.card s = a) :
    (freeMonic R₀ a).map (s.rootCoeffEval (a := a) (R₀ := R₀) : MvPolynomial (Fin a) R₀ →+* R) =
      (s.map fun t : R ↦ X - C t).prod := by
  nontriviality R
  rw [rootCoeffEval_def]
  exact map_aeval_coeff_freeMonic (monic_multiset_prod_of_monic _ _ fun t _ ↦ monic_X_sub_C t)
    (by rw [natDegree_multiset_prod_X_sub_C_eq_card, hs])

end Multiset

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
`R`, evaluating `monicAlternantQuotient R₀ l` at the coefficients of `∏ i, (X - C (r i))` and
multiplying by the Vandermonde determinant `(vandermonde r).det` gives the generalized Vandermonde
determinant `det (r i ^ l j)`. -/
theorem rootCoeffEval_monicAlternantQuotient_mul_det_vandermonde {a : ℕ} {R₀ R : Type*}
    [CommRing R₀] [CommRing R] [Algebra R₀ R] (l : Fin a → ℕ) (r : Fin a → R) :
    (Finset.univ.val.map r).rootCoeffEval (monicAlternantQuotient R₀ l) * (vandermonde r).det =
      (Matrix.of fun i j : Fin a ↦ r i ^ l j).det := by
  nontriviality R
  have : Nontrivial R₀ := (algebraMap R₀ R).domain_nontrivial
  let φ : MvPolynomial (Fin a) R₀ →ₐ[R₀] R := (Finset.univ.val.map r).rootCoeffEval
  have hφ_free : (freeMonic R₀ a).map (φ : _ →+* R) = ∏ t : Fin a, (X - C (r t)) := by
    rw [Multiset.map_rootCoeffEval_freeMonic _ (by simp), Finset.prod_eq_multiset_prod,
      Multiset.map_map, Function.comp_def]
  have hrem (i j : Fin a) : (X ^ l j %ₘ freeMonic R₀ a).eval₂ (φ : _ →+* R) (r i) = r i ^ l j := by
    have hroot : (freeMonic R₀ a).eval₂ (φ : _ →+* R) (r i) = 0 := by
      rw [eval₂_eq_eval_map, hφ_free, eval_prod]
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
of a field `K` (an `R₀`-algebra) and exponents `l : Fin a → ℕ`, scaling one root `r i` by `X` in
`K[X]` and summing against the Lagrange basis polynomials evaluated at `X * r i` multiplies
`C ((Finset.univ.val.map r).rootCoeffEval (monicAlternantQuotient R₀ l))` by `∑ j, X ^ l j`. -/
theorem sum_aeval_lagrangeBasis_mul_rootCoeffEval_monicAlternantQuotient {a : ℕ} {R₀ K : Type*}
    [CommRing R₀] [Field K] [Algebra R₀ K] (l : Fin a → ℕ) (r : Fin a ↪ K) :
    ∑ i : Fin a, aeval (X * C (r i)) (Lagrange.basis Finset.univ r i) *
        (Finset.univ.val.map fun k : Fin a ↦ (if k = i then X else 1) * C (r k)).rootCoeffEval
          (monicAlternantQuotient R₀ l) =
      C ((Finset.univ.val.map r).rootCoeffEval (monicAlternantQuotient R₀ l)) *
        ∑ j : Fin a, X ^ l j := by
  refine mul_right_cancel₀ (b := (vandermonde (C ∘ r)).det)
    (det_vandermonde_ne_zero_iff.2 (C_injective.comp r.injective)) ?_
  have hschur : C ((Finset.univ.val.map r).rootCoeffEval (monicAlternantQuotient R₀ l)) *
      (vandermonde (C ∘ r)).det = (Matrix.of fun k j : Fin a ↦ C (r k) ^ l j).det := by
    have hmap : (Finset.univ.val.map (C ∘ r)).rootCoeffEval (monicAlternantQuotient R₀ l) =
        C ((Finset.univ.val.map r).rootCoeffEval (monicAlternantQuotient R₀ l)) := by
      have h := Multiset.rootCoeffEval_map (R₀ := R₀) (Polynomial.CAlgHom (R := R₀) (A := K))
        (Finset.univ.val.map r) (monicAlternantQuotient R₀ l)
      simpa [Multiset.map_map, Function.comp_def, Polynomial.CAlgHom_apply] using h
    rw [← hmap]
    exact rootCoeffEval_monicAlternantQuotient_mul_det_vandermonde (R₀ := R₀) l (C ∘ r)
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
      (Finset.univ.val.map fun k : Fin a ↦ (if k = i then X else 1) * C (r k)).rootCoeffEval
        (monicAlternantQuotient R₀ l) * (vandermonde (C ∘ r)).det =
      (Matrix.of fun k j : Fin a ↦ ((if k = i then X else 1) * C (r k)) ^ l j).det := by
    rw [mul_right_comm, hreplace i, mul_comm,
      rootCoeffEval_monicAlternantQuotient_mul_det_vandermonde]
  rw [Finset.sum_mul, mul_right_comm, hschur, Finset.sum_congr rfl fun i _ ↦ hleft i]
  have hterm (σ : Equiv.Perm (Fin a)) (i : Fin a) :
      ∏ j : Fin a, ((if σ j = i then X else 1) * C (r (σ j))) ^ l j =
        X ^ l (σ.symm i) * ∏ j : Fin a, C (r (σ j)) ^ l j := by
    simp_rw [mul_pow, Finset.prod_mul_distrib]
    simp [← Equiv.eq_symm_apply]
  simp_rw [det_apply', Matrix.of_apply, hterm]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, σ.symm.sum_comp fun j : Fin a ↦ X ^ l j]
  ring

end TauCeti

end
