/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.Algebra.BigOperators.Associated
import TauCeti.Algebra.MvPolynomial.Coeff

/-!
# The difference of two variables is prime

The polynomials divisible by `X i - X j` in `MvPolynomial σ R` are exactly those that vanish on
the diagonal `X i = X j`, that is, those killed by renaming the variable `i` to `j`
(`MvPolynomial.X_sub_X_dvd_iff`). Over a domain that renaming lands in a domain, so for `i ≠ j`
the difference `X i - X j` is prime (`MvPolynomial.prime_X_sub_X`). These differences are the
prime factors of the Vandermonde product, and so of the discriminant of the generic polynomial
written in its roots.

## Main results

* `MvPolynomial.X_sub_X_dvd_iff`: `X i - X j ∣ p` iff `rename (Function.update id i j) p = 0`.
* `MvPolynomial.X_sub_X_dvd_of_rename_swap`: if `2` is regular in `R`, `X i - X j` divides every
  polynomial that changes sign when `i` and `j` are exchanged.
* `MvPolynomial.prime_X_sub_X`: over a domain, `X i - X j` is prime for `i ≠ j`.
* `MvPolynomial.prod_X_sub_X_dvd_of_forall_dvd`: such differences with distinct unordered
  endpoint pairs divide a polynomial jointly if they divide it individually.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] [DecidableEq σ]

/-- The polynomial `p` is divisible by `X i - X j` exactly when substituting `X j` for `X i` in
`p` gives zero. -/
theorem X_sub_X_dvd_iff {i j : σ} {p : MvPolynomial σ R} :
    X i - X j ∣ p ↔ rename (Function.update id i j) p = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    simp [Function.update_apply]
  · intro h
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    -- Modulo `X i - X j`, renaming `i` to `j` changes nothing.
    have hcomp : (Ideal.Quotient.mkₐ R (Ideal.span {X i - X j})).comp
        (rename (Function.update id i j)) = Ideal.Quotient.mkₐ R (Ideal.span {X i - X j}) := by
      ext k
      rcases eq_or_ne k i with rfl | hk
      · simp only [AlgHom.comp_apply, rename_X, Function.update_self, Ideal.Quotient.mkₐ_eq_mk]
        rw [Ideal.Quotient.eq, ← neg_sub (X k)]
        exact neg_mem (Ideal.mem_span_singleton_self _)
      · simp [Function.update_of_ne hk]
    simpa [h] using (congr($hcomp p)).symm

/-- If `2` is regular in `R`, a polynomial that changes sign when the variables `i` and `j` are
exchanged is divisible by `X i - X j`. -/
theorem X_sub_X_dvd_of_rename_swap (p : MvPolynomial σ R) (h2 : IsLeftRegular (2 : R)) {i j : σ}
    (hp : rename (Equiv.swap i j) p = -p) : X i - X j ∣ p := by
  refine X_sub_X_dvd_iff.2 ?_
  -- On the diagonal `X i = X j` the transposition acts trivially, so the value of `p` there
  -- equals its own negative.
  have hcomp : Function.update id i j ∘ Equiv.swap i j = Function.update id i j := by
    set f := Function.update id i j
    have h : f i = f j := by simp [f, Function.update_apply]
    have hi : Function.update f i (f j) = f := by
      simpa only [h] using Function.update_eq_self i f
    have hj : Function.update f j (f i) = f := by
      simpa only [h] using Function.update_eq_self j f
    rw [Equiv.comp_swap_eq_update, hj, hi]
  have hneg : rename (Function.update id i j) p = -rename (Function.update id i j) p := by
    conv_lhs => rw [← neg_neg p, ← hp, map_neg, rename_rename, hcomp]
  exact (rename (Function.update id i j) p).eq_zero_of_add_self_eq_zero h2
    (add_eq_zero_iff_eq_neg.2 hneg)

omit [DecidableEq σ] in
/-- Over a domain, the difference `X i - X j` of two distinct variables is prime. -/
theorem prime_X_sub_X [IsDomain R] {i j : σ} (h : i ≠ j) :
    Prime (X i - X j : MvPolynomial σ R) := by
  classical
  exact ⟨sub_ne_zero.2 ((X_injective (σ := σ) (R := R)).ne h), fun hu ↦ by
    simpa [Function.update_apply] using hu.map (rename (R := R) (Function.update id i j)),
    fun a b hab ↦ by
    simpa only [X_sub_X_dvd_iff, map_mul, mul_eq_zero] using hab⟩

open Finset in
omit [DecidableEq σ] in
/-- A finite product of differences of variables divides a polynomial if each difference divides
it and no endpoint pair belongs to the indexing set along with its reverse. -/
theorem prod_X_sub_X_dvd_of_forall_dvd [IsDomain R] (P : MvPolynomial σ R)
    {s : Finset (σ × σ)} (hswap : ∀ x ∈ s, x.swap ∉ s) (h : ∀ x ∈ s, X x.2 - X x.1 ∣ P) :
    ∏ x ∈ s, (X x.2 - X x.1) ∣ P := by
  classical
  have hdiag (x) (hx : x ∈ s) : x.1 ≠ x.2 := by
    obtain ⟨i, j⟩ := x
    intro he
    have hij : i = j := he
    subst j
    exact hswap (i, i) hx hx
  refine prod_primes_dvd_of_pairwise_not_dvd (fun x hx ↦ prime_X_sub_X (hdiag x hx).symm) ?_ h
  rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl hne hdvd
  -- Identifying the endpoints of the divisor must also identify the endpoints of its multiple.
  have hz := X_sub_X_dvd_iff.1 hdvd
  simp only [map_sub, rename_X, sub_eq_zero, X_inj, Function.update_apply, id] at hz
  have hkne := hdiag (k, l) hkl
  have hends : (i, j) = (k, l) ∨ (j, i) = (k, l) := by
    split_ifs at hz <;> grind
  rcases hends with he | he
  · exact hne he
  · exact hswap (i, j) hij (by simpa only [Prod.swap, he, mem_coe] using hkl)

end MvPolynomial
