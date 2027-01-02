/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LinearRecurrence.NatShift
public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.Algebra.Polynomial.Reverse.Involution
import TauCeti.RingTheory.PowerSeries.LinearRecurrence
import TauCeti.RingTheory.PowerSeries.Rational.LowestTerms

/-!
# Minimal recurrences of rational power series

Let `f` be a sequence with `(∑ f(n) Xⁿ) * Q = P` for polynomials `P` and `Q`. A polynomial `g` acts
on sequences through the shift `E`, which sends `f` to `n ↦ f(n + 1)`; it annihilates `f` if and
only if `f` satisfies the linear recurrence with constant coefficients `∑ gᵢ f(n + i) = 0`. This
file finds all recurrences of `f`, and of its tails `n ↦ f(n + k)`, from a presentation in lowest
terms.

Let the coefficients lie in a commutative semiring without zero divisors. If `P ≠ 0` and `Q` are
coprime and `e = P.natDegree + 1 - Q.natDegree`, the polynomials that annihilate the tail of `f`
from `k` on are the multiples of `X ^ (e - k) * Q.reverse`; both subtractions are truncated at `0`.
So `Q.reverse` generates the recurrences that hold eventually, and `X ^ e * Q.reverse` those that
hold from the start. If `Q` has constant coefficient `1`, these generators are monic. For example,
the sequence `1, 0, 0, …` has `P = Q = 1` and `e = 1`: it is annihilated by the multiples of `X`,
and its tail from `1` on by every polynomial.

Over a field, if `Q` has nonzero constant coefficient and `deg P < deg Q`, then conversely `P` and
`Q` are coprime as soon as `f` satisfies no recurrence of order less than `deg Q`.

## Main results

* `IsCoprime.aeval_funLeft_succ_tail_eq_zero_iff`: the polynomials that annihilate the tail of `f`
  from `k` on. The case `k = 0` describes the recurrences that hold from the start.
* `IsCoprime.aeval_funLeft_succ_tail_eq_zero_iff_reverse_dvd`: if `deg P < deg Q + k`, these are
  the multiples of `Q.reverse`.
* `IsCoprime.exists_aeval_funLeft_succ_tail_eq_zero_iff`: `g` annihilates some tail of `f` if and
  only if `Q.reverse` divides `g`.
* `PowerSeries.tfae_isCoprime_dvd_natDegree_le`: over a field, for `Q` with nonzero constant
  coefficient and `deg P < deg Q`, the fraction is in lowest terms if and only if `f` satisfies no
  recurrence of order less than `deg Q`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Corollary 4.2.1, p. 539 of the
  author's version.
* The minimality criterion is adapted from AxiomMath/EnumerativeCombinatorics (Colin Defant,
  Apache 2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/RationalSeries/MinimalRecurrence.lean`:
  `tfae_isCoprime_not_exists_shorter_recurrence_degree_eq`, and
  `not_exists_shorter_recurrence_of_isCoprime` for the use of coprimality.
-/

public section

open scoped Polynomial

namespace PowerSeries

section NoZeroDivisors

variable {R : Type*} [CommSemiring R] [NoZeroDivisors R] {P Q : R[X]} {f : ℕ → R}

/-- **Minimal recurrences**: let `(∑ f(n) Xⁿ) * Q = P` with `P ≠ 0` and `Q` coprime, over a
commutative semiring without zero divisors. A polynomial `g`, evaluated at the shift of sequences,
annihilates the tail `n ↦ f (n + k)` if and only if it is a multiple of `X ^ (e - k) * Q.reverse`,
where `e = P.natDegree + 1 - Q.natDegree` and both subtractions are truncated at `0`. For `k = 0`
these are the recurrences that `f` satisfies from the start, the multiples of `X ^ e * Q.reverse`.

The condition `P ≠ 0` is needed: every polynomial annihilates `f = 0`, which has the presentation
`P = 0`, `Q = 1`, for which this formula gives `e = 1` because `natDegree 0 = 0`. -/
theorem _root_.IsCoprime.aeval_funLeft_succ_tail_eq_zero_iff (hPQ : IsCoprime P Q) (hP : P ≠ 0)
    (hf : mk f * (Q : R⟦X⟧) = P) (k : ℕ) (g : R[X]) :
    Polynomial.aeval (LinearMap.funLeft R R Nat.succ) g (fun n ↦ f (n + k)) = 0 ↔
      Polynomial.X ^ (P.natDegree + 1 - Q.natDegree - k) * Q.reverse ∣ g := by
  obtain rfl | hg := eq_or_ne g 0
  · simp
  have : Nontrivial R := Polynomial.nontrivial_iff.1 ⟨_, _, hP⟩
  have hQ := (hPQ.isUnit_coeff_zero_of_mul_coe_eq hf).ne_zero
  rw [aeval_funLeft_succ_tail_eq_zero_iff_exists_degree_lt le_rfl, ← Polynomial.reverse]
  -- For `g.reverse = Q * U`, the product `g.reverse * f` is the polynomial `U * P`.
  have key {U : R[X]} (hU : g.reverse = Q * U) : (U * P).degree < (g.natDegree + k : ℕ) ↔
      P.natDegree + 1 - Q.natDegree - k ≤ g.natTrailingDegree := by
    have hU0 : Q * U ≠ 0 := hU ▸ Polynomial.reverse_eq_zero.not.2 hg
    have hdeg := g.natDegree_eq_reverse_natDegree_add_natTrailingDegree
    rw [hU, Polynomial.natDegree_mul (left_ne_zero_of_mul hU0) (right_ne_zero_of_mul hU0)] at hdeg
    rw [← Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero (right_ne_zero_of_mul hU0) hP),
      Polynomial.natDegree_mul (right_ne_zero_of_mul hU0) hP]
    omega
  have hmul {U : R[X]} (hU : g.reverse = Q * U) : (g.reverse : R⟦X⟧) * mk f = (U * P : R[X]) := by
    rw [hU, Polynomial.coe_mul, Polynomial.coe_mul, ← hf]
    ring
  constructor
  · rintro ⟨S, hS, h⟩
    obtain ⟨U, hU⟩ := hPQ.dvd_of_mul_coe_eq hf (mul_comm _ (mk f) ▸ h)
    have hSU : S = U * P := Polynomial.coe_injective R (h.symm.trans (hmul hU))
    rw [mul_comm, ← g.reverse_reverse_mul_X_pow_natTrailingDegree]
    exact mul_dvd_mul (Polynomial.reverse_dvd_reverse ⟨U, hU⟩)
      (pow_dvd_pow _ ((key hU).1 (hSU ▸ hS)))
  · intro h
    obtain ⟨U, hU⟩ := (Polynomial.dvd_reverse_iff_of_coeff_zero_ne_zero hQ).2
      (dvd_of_mul_left_dvd h)
    exact ⟨U * P, (key hU).2 (Polynomial.le_natTrailingDegree hg
      (Polynomial.X_pow_dvd_iff.1 (dvd_of_mul_right_dvd h))), hmul hU⟩

/-- Let `(∑ f(n) Xⁿ) * Q = P` with `P` and `Q` coprime and `deg P < deg Q + k`. A polynomial,
evaluated at the shift of sequences, annihilates the tail `n ↦ f (n + k)` if and only if it is a
multiple of `Q.reverse`. -/
theorem _root_.IsCoprime.aeval_funLeft_succ_tail_eq_zero_iff_reverse_dvd (hPQ : IsCoprime P Q)
    (hf : mk f * (Q : R⟦X⟧) = P) {k : ℕ} (hk : P.degree < (Q.natDegree + k : ℕ)) (g : R[X]) :
    Polynomial.aeval (LinearMap.funLeft R R Nat.succ) g (fun n ↦ f (n + k)) = 0 ↔
      Q.reverse ∣ g := by
  obtain rfl | hP := eq_or_ne P 0
  · have hQ : IsUnit Q := isCoprime_zero_left.1 hPQ
    have h₀ : mk f = 0 := by
      rwa [Polynomial.coe_zero, ← Polynomial.coeToPowerSeries.ringHom_apply,
        (hQ.map _).mul_left_eq_zero] at hf
    have hf₀ : (fun n ↦ f (n + k)) = 0 :=
      funext fun n ↦ by simpa using congrArg (coeff (n + k)) h₀
    obtain ⟨c, -, rfl⟩ := Polynomial.isUnit_iff.1 hQ
    exact iff_of_true (by rw [hf₀, map_zero]) (by rw [Polynomial.reverse_C]; exact hQ.dvd)
  · rw [hPQ.aeval_funLeft_succ_tail_eq_zero_iff hP hf, Nat.sub_eq_zero_of_le, pow_zero, one_mul]
    have := (Polynomial.natDegree_lt_iff_degree_lt hP).2 hk
    omega

/-- Let `(∑ f(n) Xⁿ) * Q = P` with `P` and `Q` coprime. A polynomial, evaluated at the shift of
sequences, annihilates some tail `n ↦ f (n + k)` if and only if it is a multiple of
`Q.reverse`. -/
theorem _root_.IsCoprime.exists_aeval_funLeft_succ_tail_eq_zero_iff (hPQ : IsCoprime P Q)
    (hf : mk f * (Q : R⟦X⟧) = P) (g : R[X]) :
    (∃ k, Polynomial.aeval (LinearMap.funLeft R R Nat.succ) g (fun n ↦ f (n + k)) = 0) ↔
      Q.reverse ∣ g := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ⟨P.natDegree + 1, ?_⟩⟩
  · obtain rfl | hP := eq_or_ne P 0
    · exact (hPQ.aeval_funLeft_succ_tail_eq_zero_iff_reverse_dvd hf (by simp) g).1 hk
    · exact dvd_of_mul_left_dvd ((hPQ.aeval_funLeft_succ_tail_eq_zero_iff hP hf k g).1 hk)
  · refine (hPQ.aeval_funLeft_succ_tail_eq_zero_iff_reverse_dvd hf ?_ g).2 h
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (by omega))

end NoZeroDivisors

section Field

variable {K : Type*} [Field K] {P Q : K[X]} {f : ℕ → K}

/-- **Minimality criterion**: let `(∑ f(n) Xⁿ) * Q = P` over a field, where `Q` has nonzero constant
coefficient and `deg P < deg Q`. The following are equivalent: `P` and `Q` are coprime; the
polynomials which, evaluated at the shift of sequences, annihilate `f` are the multiples of
`Q.reverse`; no nonzero polynomial of degree less than `deg Q` annihilates `f`, that is, `f`
satisfies no linear recurrence with constant coefficients of order less than `deg Q`. -/
theorem tfae_isCoprime_dvd_natDegree_le (hQ : Q.coeff 0 ≠ 0) (hdeg : P.degree < Q.degree)
    (hf : mk f * (Q : K⟦X⟧) = P) :
    List.TFAE [IsCoprime P Q,
      ∀ g : K[X], Polynomial.aeval (LinearMap.funLeft K K Nat.succ) g f = 0 ↔ Q.reverse ∣ g,
      ∀ g : K[X], g ≠ 0 → Polynomial.aeval (LinearMap.funLeft K K Nat.succ) g f = 0 →
        Q.natDegree ≤ g.natDegree] := by
  have hQ₀ : Q ≠ 0 := by rintro rfl; simp at hQ
  tfae_have 1 → 2 := fun h g ↦ by
    simpa using h.aeval_funLeft_succ_tail_eq_zero_iff_reverse_dvd hf (k := 0)
      (by simpa [← Polynomial.degree_eq_natDegree hQ₀] using hdeg) g
  tfae_have 2 → 3 := fun h g hg hgf ↦ by
    have := Polynomial.natDegree_le_of_dvd ((h g).1 hgf) hg
    rwa [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.2 (.inr hQ),
      Nat.sub_zero] at this
  tfae_have 3 → 1 := fun h ↦ by
    refine EuclideanDomain.isCoprime_of_dvd (fun h₀ ↦ hQ₀ h₀.2) ?_
    rintro D hD hD₀ ⟨P', rfl⟩ ⟨Q', rfl⟩
    have hQ' := right_ne_zero_of_mul hQ₀
    rw [mul_coe_mul_eq_coe_mul_iff hD₀] at hf
    rw [Polynomial.degree_mul, Polynomial.degree_mul] at hdeg
    -- `Q'.reverse` is a shorter recurrence, unless `D` is constant.
    have hann : Polynomial.aeval (LinearMap.funLeft K K Nat.succ) Q'.reverse f = 0 := by
      simpa [Polynomial.reverse] using (aeval_funLeft_succ_reflect_tail_eq_zero_iff le_rfl hf 0).2
        (by simpa [← Polynomial.degree_eq_natDegree hQ'] using lt_of_add_lt_add_left hdeg)
    have hle := (h _ (Polynomial.reverse_eq_zero.not.2 hQ') hann).trans
      Q'.reverse_natDegree_le
    rw [Polynomial.natDegree_mul hD₀ hQ'] at hle
    exact hD (Polynomial.isUnit_iff_degree_eq_zero.2 (by
      rw [Polynomial.degree_eq_natDegree hD₀]
      exact_mod_cast (by omega : D.natDegree = 0)))
  tfae_finish

end Field

end PowerSeries
