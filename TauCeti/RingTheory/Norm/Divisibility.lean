/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Ideal.Span

/-!
# Scalar divisibility and the algebra norm

For a free algebra `S` of rank `n` over `R`, the norm of `algebraMap R S r` is `r ^ n`
(Mathlib's `Algebra.norm_algebraMap`) and the norm is multiplicative, so divisibility of `a` by
`algebraMap R S r ^ e` gives `r ^ (n * e) ∣ Algebra.norm R a`. Likewise, because `Algebra.norm R`
preserves divisibility, two elements generating the same principal ideal have norms generating the
same principal ideal.

## Main results

* `Algebra.pow_finrank_dvd_norm_of_algebraMap_dvd`: `r ^ finrank R S ∣ norm R a` whenever
  `algebraMap R S r ∣ a`.
* `Algebra.pow_finrank_mul_dvd_norm_of_algebraMap_pow_dvd`: `r ^ (finrank R S * e) ∣ norm R a`
  whenever `algebraMap R S r ^ e ∣ a`.
* `Algebra.span_singleton_norm_eq_of_span_singleton_eq`: if `(x) = (y)` in `S`, then
  `(norm R x) = (norm R y)` in `R`.

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter 2, p. 31.
-/

public section

open Module

namespace Algebra

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S] [Free R S]

/-- If `algebraMap R S r` divides `a` in a free `R`-algebra `S`, then `r ^ finrank R S` divides the
norm of `a`. -/
theorem pow_finrank_dvd_norm_of_algebraMap_dvd {r : R} {a : S} (h : algebraMap R S r ∣ a) :
    r ^ finrank R S ∣ norm R a := by
  simpa using map_dvd (norm R) h

/-- If `algebraMap R S r ^ e` divides `a` in a free `R`-algebra `S`, then `r ^ (finrank R S * e)`
divides the norm of `a`. -/
theorem pow_finrank_mul_dvd_norm_of_algebraMap_pow_dvd {r : R} {e : ℕ} {a : S}
    (h : algebraMap R S r ^ e ∣ a) : r ^ (finrank R S * e) ∣ norm R a := by
  rw [mul_comm, pow_mul]
  exact pow_finrank_dvd_norm_of_algebraMap_dvd (by simpa using h)

/-- Two elements generating the same principal ideal of a commutative `R`-algebra `S` have norms
generating the same principal ideal of `R`. -/
theorem span_singleton_norm_eq_of_span_singleton_eq {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {x y : S} (h : Ideal.span {x} = Ideal.span {y}) :
    Ideal.span {norm R x} = Ideal.span {norm R y} :=
  le_antisymm
    (Ideal.span_singleton_le_span_singleton.mpr
      (map_dvd (norm R) (Ideal.span_singleton_le_span_singleton.mp h.le)))
    (Ideal.span_singleton_le_span_singleton.mpr
      (map_dvd (norm R) (Ideal.span_singleton_le_span_singleton.mp h.ge)))

end Algebra
