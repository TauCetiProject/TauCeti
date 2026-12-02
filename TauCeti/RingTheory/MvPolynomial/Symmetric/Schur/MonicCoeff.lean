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

import TauCeti.RingTheory.Polynomial.Resultant.FreeMonic

/-!
# Schur polynomials in the coefficients of a monic polynomial

For a commutative ring `R₀` and an exponent tuple `l : Fin a → ℕ`, the **generic Schur polynomial
in the coefficients of a monic polynomial** `TauCeti.monicSchurPoly R₀ l : MvPolynomial (Fin a) R₀`
is defined without division as the determinant of the `a × a` matrix whose `(k, j)` entry is the
`k`-th coefficient of `X ^ l j %ₘ Polynomial.freeMonic R₀ a`.

Given a multiset `s : Multiset R` over an `R₀`-algebra `R`, `TauCeti.rootCoeffEval s` evaluates
`MvPolynomial (Fin a) R₀` at the coefficients of `∏ t ∈ s, (X - C t)` in degrees `< a`. Evaluating
`monicSchurPoly R₀ l` at the coefficients of `∏ i, (X - C (r i))` satisfies the division-free
bialternant formula (`TauCeti.rootCoeffEval_monicSchurPoly_mul_det`) over any commutative
`R₀`-algebra `R`:

`rootCoeffEval (univ.val.map r) (monicSchurPoly R₀ l) * (vandermonde r).det = det (r i ^ l j)`.

Over a field `K`, multiplying by Lagrange interpolation basis polynomials and summing over `i`
yields the scaling identity (`TauCeti.sum_lagrange_basis_mul_rootCoeffEval_monicSchurPoly`):

`∑ i, aeval (X * C (r i)) (Lagrange.basis univ r i) * s_l(r₁, …, X rᵢ, …, rₐ) =
  C (s_l(r)) * ∑ j, X ^ l j`.

## Main definitions and results

* `TauCeti.monicSchurPoly`, `TauCeti.monicSchurPoly_def`: division-free Schur polynomial in the `a`
  coefficients of `Polynomial.freeMonic R₀ a`, for an arbitrary exponent tuple `l : Fin a → ℕ`.
* `TauCeti.rootCoeffEval`, `TauCeti.rootCoeffEval_def`, `TauCeti.rootCoeffEval_X`: `R₀`-algebra
  homomorphism evaluating `MvPolynomial (Fin a) R₀` at the coefficients of `∏ t ∈ s, (X - C t)`.
* `TauCeti.rootCoeffEval_map`: `rootCoeffEval` commutes with `R₀`-algebra homomorphisms applied
  to the multiset of roots.
* `TauCeti.rootCoeffEval_monicSchurPoly_mul_det`: division-free bialternant formula over any
  commutative `R₀`-algebra `R`.
* `TauCeti.sum_lagrange_basis_mul_rootCoeffEval_monicSchurPoly`: Lagrange–Schur scaling identity
  in `K[X]` for distinct roots `r : Fin a ↪ K` over a field `K`.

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

namespace TauCeti

/-! ### Generic Schur polynomials in monic coefficients and the bialternant formula -/

/-- For a commutative ring `R₀` and exponents `l : Fin a → ℕ`, the determinant of the matrix of
coefficients of the remainders `X ^ l j %ₘ Polynomial.freeMonic R₀ a` in degrees `< a`. -/
def monicSchurPoly (R₀ : Type*) [CommRing R₀] {a : ℕ} (l : Fin a → ℕ) : MvPolynomial (Fin a) R₀ :=
  (Matrix.of fun k j : Fin a ↦ (X ^ l j %ₘ freeMonic R₀ a).coeff k.val).det

/-- Definitional expansion of `monicSchurPoly R₀ l` as a determinant of remainder coefficients. -/
theorem monicSchurPoly_def (R₀ : Type*) [CommRing R₀] {a : ℕ} (l : Fin a → ℕ) :
    monicSchurPoly R₀ l =
      (Matrix.of fun k j : Fin a ↦ (X ^ l j %ₘ freeMonic R₀ a).coeff k.val).det := by
  unfold monicSchurPoly; rfl

/-- Evaluation of `MvPolynomial (Fin a) R₀` at the coefficients of degree `< a` of the monic
polynomial `∏ t ∈ s, (X - C t)`. -/
def rootCoeffEval {a : ℕ} {R₀ R : Type*} [CommSemiring R₀] [CommRing R] [Algebra R₀ R]
    (s : Multiset R) : MvPolynomial (Fin a) R₀ →ₐ[R₀] R :=
  MvPolynomial.aeval fun i : Fin a ↦ (s.map fun t : R ↦ X - C t).prod.coeff i.val

/-- Definitional expansion of `rootCoeffEval s` as `MvPolynomial.aeval`. -/
theorem rootCoeffEval_def {a : ℕ} {R₀ R : Type*} [CommSemiring R₀] [CommRing R] [Algebra R₀ R]
    (s : Multiset R) :
    rootCoeffEval (a := a) (R₀ := R₀) s =
      MvPolynomial.aeval fun i : Fin a ↦ (s.map fun t : R ↦ X - C t).prod.coeff i.val := by
  unfold rootCoeffEval; rfl

/-- `rootCoeffEval s` sends the `i`-th variable to the `i`-th coefficient of
`∏ t ∈ s, (X - C t)`. -/
@[simp]
theorem rootCoeffEval_X {a : ℕ} {R₀ R : Type*} [CommSemiring R₀] [CommRing R] [Algebra R₀ R]
    (s : Multiset R) (i : Fin a) :
    rootCoeffEval (a := a) (R₀ := R₀) s (MvPolynomial.X i) =
      (s.map fun t : R ↦ X - C t).prod.coeff i.val := by
  simp [rootCoeffEval_def]

/-- `rootCoeffEval` commutes with `R₀`-algebra homomorphisms applied to the multiset of roots. -/
theorem rootCoeffEval_map {a : ℕ} {R₀ R S F : Type*} [CommSemiring R₀] [CommRing R] [CommRing S]
    [Algebra R₀ R] [Algebra R₀ S] [FunLike F R S] [AlgHomClass F R₀ R S] (f : F) (s : Multiset R)
    (q : MvPolynomial (Fin a) R₀) :
    rootCoeffEval (a := a) (R₀ := R₀) (s.map f) q = f (rootCoeffEval (a := a) (R₀ := R₀) s q) := by
  let fAlg : R →ₐ[R₀] S := AlgHom.ofClass f
  suffices rootCoeffEval (a := a) (R₀ := R₀) (s.map fAlg) q =
      fAlg (rootCoeffEval (a := a) (R₀ := R₀) s q) from this
  rw [rootCoeffEval_def, rootCoeffEval_def, MvPolynomial.aeval_eq_eval₂Hom,
    MvPolynomial.aeval_eq_eval₂Hom, ← AlgHom.coe_toRingHom, MvPolynomial.map_eval₂Hom,
    AlgHom.comp_algebraMap]
  refine congrArg (fun g ↦ MvPolynomial.eval₂Hom (algebraMap R₀ S) g q) (funext fun i ↦ ?_)
  rw [← Polynomial.coeff_map, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine congrArg (fun p : S[X] ↦ p.coeff i.val)
    (congrArg Multiset.prod (Multiset.map_congr rfl fun t _ ↦ by simp [Polynomial.map_sub]))

private theorem eval₂_eq_sum_fin {R₀ R : Type*} [Semiring R₀] [Semiring R]
    (φ : R₀ →+* R) {a : ℕ} {p : R₀[X]} (hp : p.degree < a) (x : R) :
    p.eval₂ φ x = ∑ k : Fin a, φ (p.coeff k.val) * x ^ k.val := by
  by_cases h0 : p = 0
  · simp [h0]
  · rw [Polynomial.eval₂_eq_sum_range' φ ((natDegree_lt_iff_degree_lt h0).mpr hp),
      ← Fin.sum_univ_eq_sum_range]

/-- **Division-free bialternant formula in monic coefficients.** Over any commutative `R₀`-algebra
`R`, evaluating `monicSchurPoly R₀ l` at the coefficients of `∏ i, (X - C (r i))` and multiplying
by the Vandermonde determinant `(vandermonde r).det` gives the generalized Vandermonde determinant
`det (r i ^ l j)`. -/
theorem rootCoeffEval_monicSchurPoly_mul_det {a : ℕ} {R₀ R : Type*} [CommRing R₀] [CommRing R]
    [Algebra R₀ R] (l : Fin a → ℕ) (r : Fin a → R) :
    rootCoeffEval (Finset.univ.val.map r) (monicSchurPoly R₀ l) * (vandermonde r).det =
      (Matrix.of fun i j : Fin a ↦ r i ^ l j).det := by
  nontriviality R
  have : Nontrivial R₀ := (algebraMap R₀ R).domain_nontrivial
  let p : R[X] := (Finset.univ.val.map fun t : Fin a ↦ X - C (r t)).prod
  have hp_eq : p = ∏ t : Fin a, (X - C (r t)) := by
    simp [p, Finset.prod_eq_multiset_prod]
  have hp_monic : p.Monic := by
    rw [hp_eq]
    exact monic_prod_of_monic _ _ fun t _ ↦ monic_X_sub_C (r t)
  have hp_deg : p.natDegree = a := by
    rw [hp_eq, natDegree_prod_of_monic _ _ fun t _ ↦ monic_X_sub_C (r t)]
    simp
  let φ : MvPolynomial (Fin a) R₀ →ₐ[R₀] R := rootCoeffEval (Finset.univ.val.map r)
  have hφ_free : (freeMonic R₀ a).map φ.toRingHom = p := by
    have hcoeff : (fun i : Fin a ↦ ((Finset.univ.val.map r).map fun t ↦ X - C t).prod.coeff i.val) =
        fun i : Fin a ↦ p.coeff i.val := by
      funext i
      rw [Multiset.map_map]
      simp only [p, Function.comp_def]
    simpa only [φ, rootCoeffEval_def, hcoeff] using
      map_aeval_coeff_freeMonic (R := R₀) hp_monic hp_deg
  have hrem (i j : Fin a) : (X ^ l j %ₘ freeMonic R₀ a).eval₂ φ.toRingHom (r i) = r i ^ l j := by
    have hroot : (freeMonic R₀ a).eval₂ φ.toRingHom (r i) = 0 := by
      rw [eval₂_eq_eval_map, hφ_free, hp_eq, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [eval₂_modByMonic_eq_self_of_root hroot, eval₂_X_pow]
  have hmul : vandermonde r *
      φ.mapMatrix (Matrix.of fun k j : Fin a ↦ (X ^ l j %ₘ freeMonic R₀ a).coeff k.val) =
        Matrix.of fun i j : Fin a ↦ r i ^ l j := by
    ext i j
    rw [Matrix.of_apply, ← hrem i j, Matrix.mul_apply]
    have hdeg : (X ^ l j %ₘ freeMonic R₀ a).degree < a :=
      (degree_modByMonic_lt _ (monic_freeMonic R₀ a)).trans_eq (degree_freeMonic R₀ a)
    rw [eval₂_eq_sum_fin φ.toRingHom hdeg (r i)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [vandermonde_apply, mul_comm]
  rw [monicSchurPoly_def, mul_comm, AlgHom.map_det, ← det_mul, hmul]

/-! ### Lagrange–Schur scaling identity -/

private theorem sum_aeval_lagrange_basis_mul_C_pow {a : ℕ} {K : Type*} [Field K]
    (r : Fin a ↪ K) (t : K[X]) (j : Fin a) :
    ∑ k : Fin a, aeval t (Lagrange.basis Finset.univ r k) * C (r k) ^ j.val = t ^ j.val := by
  have hpow : (X : K[X]) ^ j.val =
      ∑ k : Fin a, Lagrange.basis Finset.univ r k * C (r k) ^ j.val := by
    have h := Lagrange.eq_interpolate (f := (X : K[X]) ^ j.val) (s := Finset.univ)
      r.injective.injOn (by simp)
    simp only [Lagrange.interpolate_apply, eval_pow, eval_X] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_pow C, mul_comm]
  have hmap := congrArg (aeval t) hpow.symm
  simpa only [map_sum, map_mul, map_pow, aeval_X, aeval_C, Polynomial.algebraMap_eq] using hmap

/-- **Lagrange–Schur scaling identity.** For distinct elements `r : Fin a ↪ K` of a field `K`
(an `R₀`-algebra) and exponents `l : Fin a → ℕ`, scaling one root `r i` by `X` in `K[X]` and
summing against the Lagrange basis polynomials evaluated at `X * r i` yields
`C (s_l(r)) * ∑ j, X ^ l j`. -/
theorem sum_lagrange_basis_mul_rootCoeffEval_monicSchurPoly {a : ℕ} {R₀ K : Type*} [CommRing R₀]
    [Field K] [Algebra R₀ K] (l : Fin a → ℕ) (r : Fin a ↪ K) :
    ∑ i : Fin a, aeval (X * C (r i)) (Lagrange.basis Finset.univ r i) *
        rootCoeffEval (Finset.univ.val.map fun k : Fin a ↦ (if k = i then X else 1) * C (r k))
          (monicSchurPoly R₀ l) =
      C (rootCoeffEval (Finset.univ.val.map r) (monicSchurPoly R₀ l)) *
        ∑ j : Fin a, X ^ l j := by
  refine mul_right_cancel₀ (b := (vandermonde (C ∘ r)).det)
    (det_vandermonde_ne_zero_iff.2 (C_injective.comp r.injective)) ?_
  have hschur : C (rootCoeffEval (Finset.univ.val.map r) (monicSchurPoly R₀ l)) *
      (vandermonde (C ∘ r)).det = (Matrix.of fun k j : Fin a ↦ C (r k) ^ l j).det := by
    have hmap : rootCoeffEval (Finset.univ.val.map (C ∘ r)) (monicSchurPoly R₀ l) =
        C (rootCoeffEval (Finset.univ.val.map r) (monicSchurPoly R₀ l)) := by
      have h := rootCoeffEval_map (R₀ := R₀) (Polynomial.CAlgHom (R := R₀) (A := K))
        (Finset.univ.val.map r) (monicSchurPoly R₀ l)
      rw [Multiset.map_map] at h
      exact h
    rw [← hmap]
    exact rootCoeffEval_monicSchurPoly_mul_det (R₀ := R₀) l (C ∘ r)
  have hreplace (i : Fin a) :
      aeval (X * C (r i)) (Lagrange.basis Finset.univ r i) * (vandermonde (C ∘ r)).det =
        (vandermonde fun k ↦ (if k = i then X else 1) * C (r k)).det := by
    rw [← smul_eq_mul, ← det_updateRow_sum _ i fun k ↦
      aeval (X * C (r i)) (Lagrange.basis Finset.univ r k)]
    congr 1
    ext k j : 1
    by_cases hk : k = i
    · subst hk
      simp [vandermonde_apply, Finset.sum_apply, sum_aeval_lagrange_basis_mul_C_pow]
    · simp [hk, vandermonde_apply]
  have hleft (i : Fin a) : aeval (X * C (r i)) (Lagrange.basis Finset.univ r i) *
      rootCoeffEval (Finset.univ.val.map fun k : Fin a ↦ (if k = i then X else 1) * C (r k))
        (monicSchurPoly R₀ l) * (vandermonde (C ∘ r)).det =
      (Matrix.of fun k j : Fin a ↦ ((if k = i then X else 1) * C (r k)) ^ l j).det := by
    rw [mul_right_comm, hreplace i, mul_comm, rootCoeffEval_monicSchurPoly_mul_det]
  rw [Finset.sum_mul, mul_right_comm, hschur, Finset.sum_congr rfl fun i _ ↦ hleft i]
  have hterm (σ : Equiv.Perm (Fin a)) (i : Fin a) :
      ∏ j : Fin a, ((if σ j = i then X else 1) * C (r (σ j))) ^ l j =
        X ^ l (σ.symm i) * ∏ j : Fin a, C (r (σ j)) ^ l j := by
    simp_rw [mul_pow, Finset.prod_mul_distrib]
    simp [← Equiv.eq_symm_apply]
  simp_rw [det_apply', Matrix.of_apply, hterm]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, σ.symm.sum_comp fun j : Fin a ↦ X ^ l j,
    mul_assoc, mul_comm (∑ j : Fin a, X ^ l j), ← mul_assoc]

end TauCeti

end
