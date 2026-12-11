/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.FieldTheory.KummerPolynomial
import TauCeti.RingTheory.MvPolynomial.Quotient.OneVariable
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.PointCount
import TauCeti.RingTheory.MvPolynomial.ZeroLocus

/-!
# Counting points of zero-dimensional ideals over an imperfect field

Over a perfect field `k`, a zero-dimensional radical ideal `I` of `k[X_σ]` has exactly
`dim_k (k[X_σ] ⧸ I)` points in a separably closed extension of `k`
(`TauCeti.card_zeroLocus_eq_finrank_iff_isRadical`). This file shows that perfectness cannot be
dropped, and in fact characterises perfect fields by this count.

The witness is the ideal `(x ^ p - t)` in one variable, where `p` is the exponential
characteristic of `k` and `t ∈ k` is not a `p`-th power. Since `p` is prime, `x ^ p - t` is
irreducible (`irreducible_X_pow_sub_C_iff_of_prime`), so the ideal is maximal, and the quotient has
dimension `p`. Its points in any extension `K` of `k` are the `p`-th roots of `t` in `K`, and
there is at most one of them because the Frobenius map of `K` is injective.

## Main results

* `TauCeti.isMaximal_span_X_pow_sub_C_iff`: for a prime `p`, `(x ^ p - t)` is a maximal ideal of
  `k[x]` exactly when `t` is not a `p`-th power.
* `TauCeti.finrank_quotient_span_X_pow_sub_C`: the quotient `k[x] ⧸ (x ^ p - t)` has dimension `p`.
* `TauCeti.zeroLocus_span_X_pow_sub_C`: the points of `(x ^ p - t)` are the `p`-th roots of `t`.
* `TauCeti.subsingleton_zeroLocus_span_X_pow_sub_C` and `TauCeti.card_zeroLocus_span_X_pow_sub_C`:
  when `p` is the exponential characteristic, there is at most one point, and exactly one over a
  perfect field.
* `TauCeti.exists_isMaximal_card_zeroLocus_lt_finrank`: over an imperfect field, some maximal
  ideal of `k[x]` with finite-dimensional quotient has fewer points than the dimension of its
  quotient, in every extension of `k`.
* `TauCeti.perfectField_iff_forall_card_zeroLocus_eq_finrank`: `k` is perfect exactly when every
  radical ideal of `k[x]` with finite-dimensional quotient has as many points in a separably
  closed extension as the dimension of its quotient.

For example, over `𝔽_p(t)` the variable `t` is not a `p`-th power (`TauCeti.ratFunc_pow_ne_X`), so
the maximal ideal `(x ^ p - t)` has a `p`-dimensional quotient and a single point over an
algebraic closure.

## References

* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, Proposition 2.1 (the count of points, over `ℚ`).
-/

public section

namespace TauCeti

open MvPolynomial Module

variable {k : Type*} [Field k]

/-- `MvPolynomial.uniqueAlgEquiv` sends `x ^ p - t` to the univariate `X ^ p - C t`. -/
private theorem uniqueAlgEquiv_X_pow_sub_C (p : ℕ) (t : k) :
    uniqueAlgEquiv k Unit (X () ^ p - C t) = Polynomial.X ^ p - Polynomial.C t := by
  simp

/-- **`(x ^ p - t)` is a maximal ideal** of the one-variable polynomial ring over a field `k`,
for a prime `p`, exactly when `t` is not a `p`-th power in `k`. -/
theorem isMaximal_span_X_pow_sub_C_iff {p : ℕ} (hp : p.Prime) {t : k} :
    (Ideal.span {(X () ^ p - C t : MvPolynomial Unit k)}).IsMaximal ↔ ∀ b : k, b ^ p ≠ t := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient,
    (quotientSpanAlgEquivAdjoinRoot _).toMulEquiv.isField_congr, uniqueAlgEquiv_X_pow_sub_C,
    AdjoinRoot.isField_iff_irreducible, irreducible_X_pow_sub_C_iff_of_prime hp]

/-- The quotient of the one-variable polynomial ring by `(x ^ p - t)`, `p ≠ 0`, is
finite-dimensional. -/
theorem moduleFinite_quotient_span_X_pow_sub_C {p : ℕ} (hp : p ≠ 0) (t : k) :
    Module.Finite k (MvPolynomial Unit k ⧸ Ideal.span {(X () ^ p - C t : MvPolynomial Unit k)}) :=
  (moduleFinite_quotient_span_singleton_iff _).mpr <|
    (map_ne_zero_iff _ (uniqueAlgEquiv k Unit).injective).mp <|
      (uniqueAlgEquiv_X_pow_sub_C p t).symm ▸ (Polynomial.monic_X_pow_sub_C t hp).ne_zero

/-- The quotient of the one-variable polynomial ring by `(x ^ p - t)`, `p ≠ 0`, has dimension `p`
over `k`. -/
theorem finrank_quotient_span_X_pow_sub_C {p : ℕ} (hp : p ≠ 0) (t : k) :
    finrank k (MvPolynomial Unit k ⧸ Ideal.span {(X () ^ p - C t : MvPolynomial Unit k)}) = p := by
  have hm := (uniqueAlgEquiv_X_pow_sub_C p t).symm ▸ Polynomial.monic_X_pow_sub_C t hp
  rw [finrank_quotient_span_singleton_of_monic _ hm, uniqueAlgEquiv_X_pow_sub_C,
    Polynomial.natDegree_X_pow_sub_C]

/-- The points of `(x ^ p - t)` with coordinates in an extension `K` of `k` are the `p`-th roots
of `t` in `K`. -/
@[simp]
theorem zeroLocus_span_X_pow_sub_C (K : Type*) [Field K] [Algebra k K] (p : ℕ) (t : k) :
    zeroLocus K (Ideal.span {(X () ^ p - C t : MvPolynomial Unit k)}) =
      {a | a () ^ p = algebraMap k K t} := by
  rw [zeroLocus_span_singleton _ K, uniqueAlgEquiv_X_pow_sub_C]
  ext a
  simp [sub_eq_zero]

/-- When `p` is the exponential characteristic of `k`, the ideal `(x ^ p - t)` has at most one
point in any extension `K` of `k`: the Frobenius map of `K` is injective. -/
theorem subsingleton_zeroLocus_span_X_pow_sub_C (K : Type*) [Field K] [Algebra k K] (p : ℕ)
    [ExpChar k p] (t : k) :
    (zeroLocus K (Ideal.span {(X () ^ p - C t : MvPolynomial Unit k)})).Subsingleton := by
  have := expChar_of_injective_algebraMap (algebraMap k K).injective p
  rw [zeroLocus_span_X_pow_sub_C]
  intro a ha b hb
  funext u
  exact frobenius_inj K p (by simpa [frobenius_def] using ha.trans hb.symm)

/-- **Over a perfect field, `(x ^ p - t)` has exactly one point** when `p` is the exponential
characteristic of `k`: the unique `p`-th root of `t`. -/
theorem card_zeroLocus_span_X_pow_sub_C (K : Type*) [Field K] [PerfectField K] [Algebra k K]
    (p : ℕ) [ExpChar k p] (t : k) :
    Nat.card (zeroLocus K (Ideal.span {(X () ^ p - C t : MvPolynomial Unit k)})) = 1 := by
  have := expChar_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨b, hb⟩ := surjective_frobenius K p (algebraMap k K t)
  refine Nat.card_eq_one_iff_unique.2
    ⟨(subsingleton_zeroLocus_span_X_pow_sub_C K p t).coe_sort, ?_⟩
  exact ⟨⟨fun _ ↦ b, by simpa [zeroLocus_span_X_pow_sub_C, frobenius_def] using hb⟩⟩

/-- **Over an imperfect field the count of points of a zero-dimensional radical ideal fails.**
If `k` is not perfect, the one-variable polynomial ring over `k` has a maximal ideal `I` with
finite-dimensional quotient that has fewer points than `dim_k (k[x] ⧸ I)` in every extension `K`
of `k`: take `I = (x ^ p - t)` with `p` the characteristic and `t` not a `p`-th power. -/
theorem exists_isMaximal_card_zeroLocus_lt_finrank (hk : ¬PerfectField k) :
    ∃ I : Ideal (MvPolynomial Unit k), I.IsMaximal ∧ Module.Finite k (MvPolynomial Unit k ⧸ I) ∧
      ∀ (K : Type*) [Field K] [Algebra k K],
        Nat.card (zeroLocus K I) < finrank k (MvPolynomial Unit k ⧸ I) := by
  obtain ⟨p, _⟩ := ExpChar.exists k
  -- Since `k` is not perfect, its Frobenius map is not surjective.
  obtain ⟨t, ht⟩ : ∃ t : k, ∀ b : k, b ^ p ≠ t := by
    by_contra! h
    have : PerfectRing k p := .ofSurjective k p fun t ↦ by simpa [frobenius_def] using h t
    exact hk (PerfectRing.toPerfectField k p)
  -- The exponential characteristic is then not `1`, so it is prime.
  have hp : p.Prime := (expChar_is_prime_or_one k p).resolve_right fun h ↦ ht t (by simp [h])
  refine ⟨_, (isMaximal_span_X_pow_sub_C_iff hp).2 ht,
    moduleFinite_quotient_span_X_pow_sub_C hp.ne_zero t, fun K _ _ ↦ ?_⟩
  rw [finrank_quotient_span_X_pow_sub_C hp.ne_zero]
  have := (subsingleton_zeroLocus_span_X_pow_sub_C K p t).coe_sort
  exact (Finite.card_le_one_iff_subsingleton.2 this).trans_lt hp.one_lt

/-- **A field is perfect exactly when zero-dimensional radical ideals have the expected number of
points.** A field `k` is perfect if and only if every radical ideal `I` of the one-variable
polynomial ring over `k` with finite-dimensional quotient has exactly `dim_k (k[x] ⧸ I)` points in
a separably closed extension `K` of `k`. -/
theorem perfectField_iff_forall_card_zeroLocus_eq_finrank (K : Type*) [Field K] [IsSepClosed K]
    [Algebra k K] :
    PerfectField k ↔ ∀ I : Ideal (MvPolynomial Unit k),
      Module.Finite k (MvPolynomial Unit k ⧸ I) → I.IsRadical →
        Nat.card (zeroLocus K I) = finrank k (MvPolynomial Unit k ⧸ I) := by
  refine ⟨fun _ I _ hI ↦ (card_zeroLocus_eq_finrank_iff_isRadical K I).2 hI, fun h ↦ ?_⟩
  by_contra hk
  obtain ⟨I, hmax, hfin, hlt⟩ := exists_isMaximal_card_zeroLocus_lt_finrank hk
  exact (hlt K).ne (h I hfin hmax.isPrime.isRadical)

end TauCeti
