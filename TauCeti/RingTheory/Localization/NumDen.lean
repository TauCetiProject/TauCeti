/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.NumDen
-- Proof-only: uniqueness of the factorization as a square times a squarefree element.
import TauCeti.Algebra.Squarefree

/-!
# Denominators and square ratios in the fraction field of a unique factorization domain

Over a unique factorization domain `R` with fraction field `K`, Mathlib's `IsFractionRing.num` and
`IsFractionRing.den` write `x : K` as a fraction in lowest terms. This file records what `den`
measures: it is exactly the obstruction to `x` being integral, in the sense that scaling `x` by
`d : R` lands in the image of `R` **precisely** when `den x` divides `d`
(`IsFractionRing.den_dvd_iff_isInteger_mul`). The forward direction holds for any denominator; the
converse is where being in *lowest terms* matters, and it is the reason this is an `Iff` rather
than a one-way bound. Mathlib's `isUnit_den_iff` is the case `d = 1`: `den x` is a unit exactly
when `x` itself is integral.

That statement is in the `*`-form `algebraMap R K d * x` rather than the `•`-form `d • x` that
Mathlib's `isInteger_smul` uses. The two are equal (`Algebra.smul_def`), and the choice follows the
consumers: a denominator bound is applied with `d` a numeral, where `IsInteger R (4 * x)` needs no
rewriting and the `•`-form would need `algebraMap_smul` at every call site.

The file also records when a square in `K` relates two squarefree elements of `R`: if
`x ^ 2 * P = Q` with `P` and `Q` squarefree, then `x` has no denominator at all and is the image
of a unit of `R`. This is the uniqueness counterpart of Mathlib's
`IsFractionRing.exists_sq_mul_squarefree`, and it is used to compare squarefree polynomials that
differ by the square of a rational function.

## Main results

* `IsFractionRing.den_dvd_iff_isInteger_mul`: `den x ∣ d ↔ IsLocalization.IsInteger R (d * x)`.
* `IsFractionRing.exists_isUnit_algebraMap_eq_of_sq_mul_eq`: if `x² P = Q` for squarefree
  `P, Q ∈ R`, then `x` is the image of a unit of `R`.
-/

public section

namespace IsFractionRing

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **The reduced denominator is exactly the obstruction to integrality**: `d * x` lies in the
image of `R` if and only if `den x` divides `d`. -/
theorem den_dvd_iff_isInteger_mul {x : K} {d : R} :
    (den R x : R) ∣ d ↔ IsLocalization.IsInteger R (algebraMap R K d * x) := by
  have hx : x * algebraMap R K (den R x) = algebraMap R K (num R x) :=
    num_mul_den_eq_num_iff_eq.2 rfl
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e * num R x, ?_⟩, fun ⟨s, hs⟩ ↦ ?_⟩
  · rw [he, map_mul, map_mul, ← hx]
    ring
  -- `d * x = s` clears to `d * num x = den x * s`; coprimality of `num x` and `den x` finishes.
  refine (num_den_reduced R x).symm.dvd_of_dvd_mul_right ⟨s, IsFractionRing.injective R K ?_⟩
  rw [map_mul, map_mul, ← hx, hs]
  ring

/-- **A square ratio of squarefree elements is the square of a unit**: if `x ^ 2 * P = Q` in the
fraction field for squarefree `P, Q ∈ R`, then `x` is the image of a unit of `R`. This is the
uniqueness complementing Mathlib's `IsFractionRing.exists_sq_mul_squarefree`. -/
theorem exists_isUnit_algebraMap_eq_of_sq_mul_eq {P Q : R} (hP : Squarefree P)
    (hQ : Squarefree Q) {x : K} (h : x ^ 2 * algebraMap R K P = algebraMap R K Q) :
    ∃ v : R, IsUnit v ∧ algebraMap R K v = x := by
  -- Writing `x = n / d` gives `n ^ 2 P = d ^ 2 Q`, and the factorization as a square times a
  -- squarefree element is unique up to units, so `n` and `d` are associated.
  obtain ⟨n, d, hd, rfl⟩ := div_surjective (A := R) x
  have hd0 : algebraMap R K d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  have hnd : n ^ 2 * P = d ^ 2 * Q := IsFractionRing.injective R K (by
    rw [map_mul, map_mul, map_pow, map_pow, ← h, div_pow, ← mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero 2 hd0)])
  obtain ⟨⟨v, hv⟩, -⟩ := Squarefree.associated_of_associated_sq_mul hQ hP
    (nonZeroDivisors.ne_zero hd) (Associated.of_eq hnd.symm)
  refine ⟨v, v.isUnit, ?_⟩
  rw [← hv, map_mul, mul_div_cancel_left₀ _ hd0]

end IsFractionRing
