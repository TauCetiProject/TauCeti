/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hankel
public import TauCeti.RingTheory.PowerSeries.Rational

/-!
# Kronecker's criterion for rational power series

A power series `f = ∑ aₙ Xⁿ` over a field is rational if and only if the Hankel determinants
`det (a (i + j))_{i,j<n}` of its coefficients vanish for all large `n`.

## Main results

* `PowerSeries.IsRational.eventually_hankelDet_eq_zero`: over any commutative ring, the Hankel
  determinants of a rational power series vanish from some size on.
* `PowerSeries.isRational_iff_eventually_hankelDet_eq_zero`: **Kronecker's criterion** over a
  field.
* `PowerSeries.isRational_iff_eventually_hankelDet_add_eq_zero`: the same criterion for the
  Hankel determinants of the shifted coefficients `a (k + s)`.

The converse direction rests on `TauCeti.exists_linearRecurrence_of_forall_hankelDet_eq_zero`: if
the Hankel determinants of size larger than `N` vanish, the coefficients satisfy a linear
recurrence of order at most `N`.

A single vanishing determinant is not enough: for `a = 0, 1, 0, 0, …` the determinant of size `1`
is `0` while the one of size `2` is `-1`.

## References

* L. Kronecker, *Zur Theorie der Elimination einer Variabeln aus zwei algebraischen Gleichungen*,
  Monatsber. Königl. Preuss. Akad. Wiss. Berlin (1881), 535–600.
* A. Iribar López, *The Carlson–Pólya theorem on rational functions*, §2, Theorem 1 and proof
  (pp. 2–3), for `TauCeti.exists_linearRecurrence_of_forall_hankelDet_eq_zero`, whose proof
  follows its argument of taking the largest `r` with a nonzero Hankel determinant and deriving a
  contradiction at the first failure of the resulting recurrence.
-/

public section

open Filter TauCeti

namespace PowerSeries

/-- The Hankel determinants of the coefficients of a rational power series over a commutative ring
vanish from some size on. -/
theorem IsRational.eventually_hankelDet_eq_zero {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f.IsRational) : ∀ᶠ n in atTop, hankelDet (fun k ↦ coeff k f) n = 0 := by
  obtain ⟨E, hE⟩ := isRational_iff_exists_isSolution.1 hf
  filter_upwards [eventually_gt_atTop E.order] with n hn
  refine hankelDet_eq_zero_of_recurrence hn
    (fun l ↦ if hl : l < E.order then E.coeffs ⟨l, hl⟩ else 0) fun i _ ↦ ?_
  rw [Finset.sum_range]
  simpa using hE i

variable {K : Type*} [Field K] {f : K⟦X⟧}

/-- **Kronecker's criterion**: a power series over a field is rational if and only if the Hankel
determinants of its coefficients vanish from some size on. -/
theorem isRational_iff_eventually_hankelDet_eq_zero :
    f.IsRational ↔ ∀ᶠ n in atTop, hankelDet (fun k ↦ coeff k f) n = 0 := by
  refine ⟨IsRational.eventually_hankelDet_eq_zero, fun h ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨E, -, hE⟩ := exists_linearRecurrence_of_forall_hankelDet_eq_zero fun n hn ↦ hN n hn.le
  exact isRational_iff_exists_isSolution.2 ⟨E, hE⟩

/-- **Kronecker's criterion** for the shifted coefficients: a power series over a field is rational
if and only if the Hankel determinants of `fun k ↦ coeff (k + s) f` vanish from some size on. -/
theorem isRational_iff_eventually_hankelDet_add_eq_zero (s : ℕ) :
    f.IsRational ↔ ∀ᶠ n in atTop, hankelDet (fun k ↦ coeff (k + s) f) n = 0 := by
  rw [← isRational_mk_coeff_add_iff s, isRational_iff_eventually_hankelDet_eq_zero]
  simp only [coeff_mk]

end PowerSeries
