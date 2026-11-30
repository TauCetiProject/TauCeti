/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant.Basic
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.RingTheory.MvPolynomial.Prime

/-!
# Divisibility by the Vandermonde alternant

Over any commutative ring `R`, differences `X j - X i` (`i ≠ j`) of distinct variables are regular
and satisfy joint divisibility via `MvPolynomial.prod_X_sub_X_dvd_of_forall_dvd`. Consequently:

* Any polynomial divisible by each difference `X j - X i` (`i < j`) is divisible by the
  Vandermonde product `∏_{i < j} (X j - X i)` (`MvPolynomial.vandermonde_dvd_of_forall_dvd`).
* When `2` is regular in `R`, any polynomial that changes sign under every transposition of two
  variables is divisible by the Vandermonde product (`MvPolynomial.vandermonde_dvd_of_rename_swap`).
* If a polynomial `p` whose variable permutations remain associated to `p` (in particular, any
  symmetric or antisymmetric polynomial) is divisible by one root difference `X i₀ - X j₀`
  (`i₀ ≠ j₀`), then it is divisible by the entire Vandermonde alternant
  (`TauCeti.alternant_fin_val_dvd_of_associated_rename`,
  `TauCeti.alternant_fin_val_dvd_of_isSymmetric`), with no domain or unique factorization
  assumption on `R`.

## Main results

* `MvPolynomial.vandermonde_dvd_of_forall_dvd`: the Vandermonde product divides every polynomial
  divisible by each difference `X j - X i`.
* `MvPolynomial.vandermonde_dvd_of_rename_swap`: if `2` is regular, the Vandermonde product
  divides every polynomial that changes sign under every transposition of variables.
* `TauCeti.alternant_fin_val_dvd_of_associated_rename`,
  `TauCeti.alternant_fin_val_dvd_of_isSymmetric`: divisibility by the Vandermonde alternant from
  a single root-difference divisor.
-/

public section

namespace MvPolynomial

open Equiv Finset

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A polynomial divisible by each difference `X j - X i` of two variables is
divisible by their product, the Vandermonde product. -/
theorem vandermonde_dvd_of_forall_dvd {p : MvPolynomial (Fin n) R}
    (h : ∀ i j : Fin n, i < j → X j - X i ∣ p) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) R) ∣ p := by
  classical
  rw [← prod_finset_product' {q : Fin n × Fin n | q.1 < q.2} univ Ioi (by simp)]
  refine p.prod_X_sub_X_dvd_of_forall_dvd ?_ fun q hq ↦ h _ _ (mem_filter.1 hq).2
  exact fun q hq hswap ↦ (mem_filter.1 hq).2.not_gt (mem_filter.1 hswap).2

/-- If `2` is regular, a polynomial that changes sign under every transposition of
two variables is divisible by the Vandermonde product. -/
theorem vandermonde_dvd_of_rename_swap (h2 : IsLeftRegular (2 : R)) {p : MvPolynomial (Fin n) R}
    (hp : ∀ i j : Fin n, i ≠ j → rename (swap i j) p = -p) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) R) ∣ p :=
  vandermonde_dvd_of_forall_dvd fun i j hij ↦ p.X_sub_X_dvd_of_rename_swap
    h2 (swap_comm i j ▸ hp i j hij.ne)

end MvPolynomial

namespace TauCeti

open MvPolynomial Equiv Finset

variable {R : Type*} [CommRing R]

/-- If `p : MvPolynomial (Fin m) R` satisfies `Associated (rename e p) p` for every permutation
`e` (in particular, if `p` is symmetric or antisymmetric) and is divisible by one root difference
`X i₀ - X j₀` (`i₀ ≠ j₀`), then it is divisible by the Vandermonde alternant
`alternant (Fin m) R (fun j => (j : ℕ))`. -/
theorem alternant_fin_val_dvd_of_associated_rename {m : ℕ}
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

/-- If a symmetric polynomial in `Fin m` is divisible by one root difference `X i₀ - X j₀`
(`i₀ ≠ j₀`), then it is divisible by the Vandermonde alternant
`alternant (Fin m) R (fun j => (j : ℕ))`. -/
theorem alternant_fin_val_dvd_of_isSymmetric {m : ℕ}
    {p : MvPolynomial (Fin m) R} (hp : p.IsSymmetric) {i₀ j₀ : Fin m}
    (h₀ : i₀ ≠ j₀) (hdvd₀ : X i₀ - X j₀ ∣ p) :
    alternant (Fin m) R (fun j => (j : ℕ)) ∣ p :=
  alternant_fin_val_dvd_of_associated_rename (fun e => by rw [hp e]) h₀ hdvd₀

end TauCeti
