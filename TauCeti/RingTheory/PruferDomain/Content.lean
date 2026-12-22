/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ContentIdeal
public import TauCeti.RingTheory.PruferDomain.Basic
import Mathlib.RingTheory.LocalProperties.Basic
import TauCeti.RingTheory.Polynomial.ContentIdeal
import TauCeti.RingTheory.PruferDomain.Ideal
import TauCeti.RingTheory.PruferDomain.Localization
import TauCeti.RingTheory.Valuation.ValuationRing.ContentIdeal

/-!
# The content formula for Prüfer domains

A domain `R` is a Prüfer domain exactly when the content ideal is multiplicative on `R[X]`:
`c(f * g) = c(f) * c(g)` for all polynomials `f` and `g`.

In a Prüfer domain, `Ideal.eq_of_localization_maximal` reduces the equality to the localizations
at the maximal ideals, and `Polynomial.contentIdeal_map_eq_map_contentIdeal` moves the content
ideals there. Each such localization is a valuation ring
(`Ideal.valuationRing_localizationAtPrime`), where the formula is
`Polynomial.contentIdeal_mul_of_preValuationRing`.

Conversely, the formula for `f = c X + d` and `g = c X - d` gives `(c, d) ^ 2 ≤ (c ^ 2, d ^ 2)`,
and for `f = c X + d` and `g = d X + c` it gives `(c, d) ^ 2 ≤ (c * d, c ^ 2 + d ^ 2)`. The first
inclusion gives `a * b = u * a ^ 2 + v * b ^ 2`. Put `𝔞 = (a, b)` and `𝔟 = (u * a, v * b)`. Then
`(𝔞 * 𝔟) ^ 2 = ((a * b) ^ 2)`, so for nonzero `a` and `b` the ideal `𝔞` divides a nonzero
principal ideal, and `TauCeti.IsPruferDomain.of_forall_exists_mul_eq_span_singleton` applies.

## Main statements

* `Polynomial.contentIdeal_mul_of_isPruferDomain`: in a Prüfer domain, the content ideal of a
  product is the product of the content ideals.
* `TauCeti.isPruferDomain_iff_contentIdeal_mul`: a domain is a Prüfer domain exactly when the
  content ideal is multiplicative.

## References

* H. Lombardi and C. Quitté, *Commutative algebra: constructive methods. Finite projective
  modules*, [arXiv:1605.04832v4](https://arxiv.org/abs/1605.04832v4): Exercises VIII-9 and
  VIII-12 (p. 475) with their solutions (pp. 481-483).
-/

public section

open Ideal

namespace Polynomial

open TauCeti

variable {R : Type*} [CommRing R]

/-- In a Prüfer domain, the content ideal of `f * g` is the product of the content ideals of `f`
and `g`. -/
@[simp]
theorem contentIdeal_mul_of_isPruferDomain [IsDomain R] [IsPruferDomain R] (f g : R[X]) :
    (f * g).contentIdeal = f.contentIdeal * g.contentIdeal := by
  refine eq_of_localization_maximal fun P hP => ?_
  have := hP.isPrime
  simp only [Ideal.map_mul, ← contentIdeal_map_eq_map_contentIdeal, Polynomial.map_mul]
  exact contentIdeal_mul_of_preValuationRing _ _

end Polynomial

open Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- If the content ideal is multiplicative, then `(c, d) ^ 2 ≤ (c ^ 2, d ^ 2)`. -/
private theorem span_pair_mul_self_le_span_sq
    (h : ∀ f g : R[X], (f * g).contentIdeal = f.contentIdeal * g.contentIdeal) (c d : R) :
    span {c, d} * span {c, d} ≤ span {c ^ 2, d ^ 2} := by
  have hfg : (C c * X + C d) * (C c * X + C (-d)) = C (c ^ 2) * X ^ 2 + C (-d ^ 2) := by
    simp only [map_neg, map_pow]
    ring
  -- The two terms of the product have disjoint supports `{2}` and `{0}`.
  have hdisj : Disjoint (C (c ^ 2) * X ^ 2).support (C (-d ^ 2)).support := by
    rw [C_mul_X_pow_eq_monomial]
    exact Finset.disjoint_of_subset_left (support_monomial_subset 2 _)
      (Finset.disjoint_of_subset_right (support_C_subset _) (by simp))
  refine le_of_eq ?_
  calc span {c, d} * span {c, d}
      = ((C c * X + C d) * (C c * X + C (-d))).contentIdeal := by
        rw [h, contentIdeal_C_mul_X_add_C, contentIdeal_C_mul_X_add_C, span_pair_neg]
    _ = span {c ^ 2, d ^ 2} := by
        rw [hfg, contentIdeal_add_of_disjoint_support hdisj, contentIdeal_C_mul_X_pow,
          contentIdeal_C, ← span_insert, span_pair_neg]

/-- If the content ideal is multiplicative, then `(c, d) ^ 2 ≤ (c * d, c ^ 2 + d ^ 2)`. -/
private theorem span_pair_mul_self_le_span_mul_add
    (h : ∀ f g : R[X], (f * g).contentIdeal = f.contentIdeal * g.contentIdeal) (c d : R) :
    span {c, d} * span {c, d} ≤ span {c * d, c ^ 2 + d ^ 2} := by
  have hfg : (C c * X + C d) * (C d * X + C c) =
      C (c * d) * X ^ 2 + C (c ^ 2 + d ^ 2) * X + C (c * d) := by
    simp only [map_mul, map_add, map_pow]
    ring
  calc span {c, d} * span {c, d}
      = ((C c * X + C d) * (C d * X + C c)).contentIdeal := by
        rw [h, contentIdeal_C_mul_X_add_C, contentIdeal_C_mul_X_add_C, Set.pair_comm d c]
    _ ≤ span {c * d, c ^ 2 + d ^ 2} := by
        rw [hfg]
        refine ((contentIdeal_add_le _ _).trans
          (sup_le_sup_right (contentIdeal_add_le _ _) _)).trans_eq ?_
        rw [contentIdeal_C_mul_X_pow, contentIdeal_C_mul_X, contentIdeal_C]
        simp [span_insert]

/-- If the content ideal is multiplicative, then `(a, b)` divides `((a * b) ^ 2)`. -/
private theorem exists_mul_eq_span_singleton
    (h : ∀ f g : R[X], (f * g).contentIdeal = f.contentIdeal * g.contentIdeal) (a b : R) :
    ∃ J : Ideal R, span {a, b} * J = span {(a * b) ^ 2} := by
  have h₁ := span_pair_mul_self_le_span_sq h
  have h₂ := span_pair_mul_self_le_span_mul_add h
  have hpair (c d : R) : c ∈ span {c, d} := subset_span (Set.mem_insert c {d})
  obtain ⟨u, v, huv⟩ := mem_span_pair.1 (h₁ a b (mul_mem_mul (hpair a b)
    (subset_span (Set.mem_insert_of_mem a rfl))))
  -- `a * b = a * (u * a) + b * (v * b)` lies in `(a, b) * (u * a, v * b)`.
  have hab : a * b ∈ span {a, b} * span {u * a, v * b} := by
    have e : a * b = a * (u * a) + b * (v * b) := by linear_combination -huv
    rw [e]
    exact add_mem (mul_mem_mul (subset_span (by simp)) (subset_span (by simp)))
      (mul_mem_mul (subset_span (by simp)) (subset_span (by simp)))
  -- By `span_pair_mul_self_le_span_mul_add`, which uses the multiplicativity hypothesis `h`:
  -- if `x * y` and `x ^ 2 + y ^ 2` lie in an ideal `I`, so does `x ^ 2`.
  have hsq (x y : R) {I : Ideal R} (hxy : x * y ∈ I) (hs : x ^ 2 + y ^ 2 ∈ I) : x ^ 2 ∈ I := by
    have hx := h₂ x y (mul_mem_mul (hpair x y) (hpair x y))
    rw [← sq] at hx
    exact span_le.2 (Set.insert_subset_iff.2 ⟨hxy, Set.singleton_subset_iff.2 hs⟩) hx
  have hmul : u * a ^ 2 * (v * b ^ 2) ∈ span {(a * b) ^ 2} :=
    mem_span_singleton.2 ⟨u * v, by ring⟩
  have hadd : (u * a ^ 2) ^ 2 + (v * b ^ 2) ^ 2 ∈ span {(a * b) ^ 2} :=
    mem_span_singleton.2
      ⟨1 - 2 * u * v, by linear_combination (u * a ^ 2 + v * b ^ 2 + a * b) * huv⟩
  -- The identity that turns the two diagonal generators into squares.
  have hpow (x r : R) : x ^ 2 * (r * x) ^ 2 = (r * x ^ 2) ^ 2 := by ring
  refine ⟨span {u * a, v * b} * (span {a, b} * span {u * a, v * b}), ?_⟩
  rw [← mul_assoc]
  refine le_antisymm ?_ ((span_singleton_le_iff_mem _).2 (by rw [sq]; exact mul_mem_mul hab hab))
  rw [mul_mul_mul_comm]
  refine (mul_mono (h₁ a b) (h₁ (u * a) (v * b))).trans ?_
  rw [span_pair_mul_span_pair]
  simp only [span_le, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
  refine ⟨?_, mem_span_singleton.2 ⟨v ^ 2, by ring⟩, mem_span_singleton.2 ⟨u ^ 2, by ring⟩, ?_⟩
  · rw [hpow]
    exact hsq _ _ hmul hadd
  · rw [hpow]
    exact hsq _ (u * a ^ 2) (by rwa [mul_comm (v * b ^ 2)])
      (by rwa [add_comm ((v * b ^ 2) ^ 2)])

/-- A domain is a Prüfer domain exactly when the content ideal is multiplicative on `R[X]`:
`c(f * g) = c(f) * c(g)` for all polynomials `f` and `g`. -/
theorem isPruferDomain_iff_contentIdeal_mul [IsDomain R] :
    IsPruferDomain R ↔
      ∀ f g : R[X], (f * g).contentIdeal = f.contentIdeal * g.contentIdeal :=
  ⟨fun _ => contentIdeal_mul_of_isPruferDomain, fun h =>
    IsPruferDomain.of_forall_exists_mul_eq_span_singleton fun a b ha hb => by
      obtain ⟨J, hJ⟩ := exists_mul_eq_span_singleton h a b
      exact ⟨J, (a * b) ^ 2, pow_ne_zero 2 (mul_ne_zero ha hb), hJ⟩⟩

end TauCeti
