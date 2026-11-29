/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant.Basic
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.Algebra.BigOperators.Associated
import TauCeti.RingTheory.MvPolynomial.Prime

/-!
# Divisibility by the Vandermonde alternant

Over any integral domain `R`, the linear factors `X j - X i` (`i < j`) of the Vandermonde
alternant `TauCeti.alternant (Fin m) R (fun j => (j : ℕ))` are pairwise non-associated primes in
`MvPolynomial (Fin m) R`. Consequently:

* Any polynomial divisible by each difference `X j - X i` (`i < j`) is divisible by the
  Vandermonde product `∏_{i < j} (X j - X i)` (`MvPolynomial.vandermonde_dvd_of_forall_dvd`).
* If a polynomial `p` whose variable permutations remain associated to `p` (in particular, any
  symmetric or antisymmetric polynomial) is divisible by one root difference `X i₀ - X j₀`
  (`i₀ ≠ j₀`), then it is divisible by the entire Vandermonde alternant
  (`TauCeti.alternant_fin_val_dvd_of_associated_rename`,
  `TauCeti.alternant_fin_val_dvd_of_isSymmetric`), with no unique factorization assumption on `R`.

## Main results

* `MvPolynomial.vandermonde_dvd_of_forall_dvd`: the Vandermonde product divides every polynomial
  divisible by each difference `X j - X i`.
* `MvPolynomial.vandermonde_dvd_of_rename_swap`: over a domain with `2 ≠ 0`, the Vandermonde
  product divides every polynomial that changes sign under every transposition of variables.
* `TauCeti.alternant_fin_val_dvd_of_associated_rename`,
  `TauCeti.alternant_fin_val_dvd_of_isSymmetric`: divisibility by the Vandermonde alternant from
  a single root-difference divisor.
-/

public section

namespace MvPolynomial

open Equiv Finset

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}

/-- Over a domain, a polynomial divisible by each difference `X j - X i` of two variables is
divisible by their product, the Vandermonde product. -/
theorem vandermonde_dvd_of_forall_dvd {p : MvPolynomial (Fin n) R}
    (h : ∀ i j : Fin n, i < j → X j - X i ∣ p) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) R) ∣ p := by
  classical
  rw [← prod_finset_product' {q : Fin n × Fin n | q.1 < q.2} univ Ioi (by simp)]
  refine prod_primes_dvd_of_pairwise_not_dvd
    (fun q hq ↦ prime_X_sub_X (mem_filter.1 hq).2.ne') ?_ fun q hq ↦ h _ _ (mem_filter.1 hq).2
  rintro ⟨c, d⟩ hcd ⟨a, b⟩ hab hne hdvd
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hab hcd
  -- Renaming `d` to `c` kills `X d - X c`, so it kills its multiple `X b - X a`.
  have h0 := X_sub_X_dvd_iff.1 hdvd
  simp only [map_sub, rename_X, sub_eq_zero, X_inj, Function.update_apply, id] at h0
  refine hne (Eq.symm ?_)
  split_ifs at h0 with h1 h2 h2 <;> simp only [Prod.mk.injEq] <;> grind

/-- Over a domain in which `2 ≠ 0`, a polynomial that changes sign under every transposition of
two variables is divisible by the Vandermonde product. -/
theorem vandermonde_dvd_of_rename_swap (h2 : (2 : R) ≠ 0) {p : MvPolynomial (Fin n) R}
    (hp : ∀ i j : Fin n, i ≠ j → rename (swap i j) p = -p) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) R) ∣ p := by
  classical
  refine vandermonde_dvd_of_forall_dvd fun i j hij ↦ X_sub_X_dvd_iff.2 ?_
  -- On the diagonal `X j = X i` the transposition of `i` and `j` acts trivially, so the value
  -- of `p` there equals its own negative.
  have hcomp : Function.update id j i ∘ swap i j = Function.update id j i := by
    ext k
    simp only [Function.comp_apply, Function.update_apply, id, swap_apply_def]
    split_ifs <;> grind
  have hneg : rename (Function.update id j i) p = -rename (Function.update id j i) p := by
    conv_lhs => rw [← neg_neg p, ← hp i j hij.ne, map_neg, rename_rename, hcomp]
  have h2' : (2 : MvPolynomial (Fin n) R) ≠ 0 := by
    rw [← map_ofNat C 2, Ne, C_eq_zero]
    exact h2
  refine (mul_eq_zero.1 ?_).resolve_left h2'
  rw [two_mul]
  exact add_eq_zero_iff_eq_neg.2 hneg

end MvPolynomial

namespace TauCeti

open MvPolynomial Equiv Finset

variable {R : Type*} [CommRing R]

/-- Over an integral domain `R`, if `p : MvPolynomial (Fin m) R` satisfies
`Associated (rename e p) p` for every permutation `e` (in particular, if `p` is symmetric or
antisymmetric) and is divisible by one root difference `X i₀ - X j₀` (`i₀ ≠ j₀`), then it is
divisible by the Vandermonde alternant `alternant (Fin m) R (fun j => (j : ℕ))`. -/
theorem alternant_fin_val_dvd_of_associated_rename [IsDomain R] {m : ℕ}
    {p : MvPolynomial (Fin m) R} (hp : ∀ e : Equiv.Perm (Fin m), Associated (rename e p) p)
    {i₀ j₀ : Fin m} (h₀ : i₀ ≠ j₀) (hdvd₀ : X i₀ - X j₀ ∣ p) :
    alternant (Fin m) R (fun j => (j : ℕ)) ∣ p := by
  rw [alternant_fin_val_eq_vandermonde]
  refine vandermonde_dvd_of_forall_dvd fun i j hij => ?_
  obtain ⟨e, he1, he2⟩ := MulAction.is_two_pretransitive_iff.mp
    (Equiv.Perm.isMultiplyPretransitive (Fin m) 2) h₀ hij.ne'
  simp only [Equiv.Perm.smul_def] at he1 he2
  have hmap : X j - X i ∣ rename (R := R) e p := by
    have hd := _root_.map_dvd (rename (R := R) e) hdvd₀
    simpa [he1, he2] using hd
  exact hmap.trans (hp e).dvd

/-- Over an integral domain `R`, if a symmetric polynomial in `Fin m` is divisible by one root
difference `X i₀ - X j₀` (`i₀ ≠ j₀`), then it is divisible by the Vandermonde alternant
`alternant (Fin m) R (fun j => (j : ℕ))`. -/
theorem alternant_fin_val_dvd_of_isSymmetric [IsDomain R] {m : ℕ}
    {p : MvPolynomial (Fin m) R} (hp : p.IsSymmetric) {i₀ j₀ : Fin m}
    (h₀ : i₀ ≠ j₀) (hdvd₀ : X i₀ - X j₀ ∣ p) :
    alternant (Fin m) R (fun j => (j : ℕ)) ∣ p :=
  alternant_fin_val_dvd_of_associated_rename (fun e => by rw [hp e]) h₀ hdvd₀

end TauCeti
