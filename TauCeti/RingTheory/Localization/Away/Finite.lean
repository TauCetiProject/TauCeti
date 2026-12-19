/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# When a localization away from an element is a finite module

Inverting a non-zero-divisor `r` of a commutative ring `R` gives a finite `R`-module exactly when
`r` is already a unit. In particular `R[X] / (r X - 1)`, which is a finitely presented
`R`-algebra, is not a finite `R`-module as soon as `r` is a non-zero-divisor that is not a unit:
for example `ℤ[1/2]` is not a finite `ℤ`-module.

## Main results

* `IsLocalization.Away.moduleFinite_iff_isUnit`: for a non-zero-divisor `r`, a localization of
  `R` away from `r` is a finite `R`-module if and only if `r` is a unit.
* `AdjoinRoot.moduleFinite_C_mul_X_sub_one_iff`: the same for `AdjoinRoot (C r * X - 1)`.

## References

* C. Xue, *Finiteness of cohomology groups of stacks of shtukas as modules over Hecke algebras,
  and applications*, Épijournal de Géométrie Algébrique 4 (2020), Section 8.2.
-/

public section

open Polynomial

namespace IsLocalization.Away

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- **A localization away from a non-zero-divisor is finite only for a unit.** If `r` is a
non-zero-divisor of `R`, then a localization `S` of `R` away from `r` is a finite `R`-module
if and only if `r` is a unit of `R`. The direction `IsUnit r → Module.Finite R S` does not use
that `r` is a non-zero-divisor, and for `r = 0` the other direction fails. -/
theorem moduleFinite_iff_isUnit (r : R) (hr : r ∈ nonZeroDivisors R) [IsLocalization.Away r S] :
    Module.Finite R S ↔ IsUnit r := by
  refine ⟨fun hfin => ?_, fun hu => ?_⟩
  · -- `1 / r` is integral over `R`; reverse its monic equation to get `1 + r * c = 0`
    obtain ⟨p, hpm, hp⟩ := IsIntegral.of_finite R (invSelf r : S)
    have hx : algebraMap R S r * invSelf r = 1 := mul_invSelf r
    let : Invertible (invSelf r : S) := ⟨algebraMap R S r, hx, by rw [mul_comm]; exact hx⟩
    have hinv : ⅟(invSelf r : S) = algebraMap R S r :=
      invOf_eq_right_inv (by rw [mul_comm]; exact hx)
    have h0 := (eval₂_reverse_eq_zero_iff (algebraMap R S) (invSelf r : S) p).2 hp
    rw [hinv, eval₂_at_apply] at h0
    have hle : Submonoid.powers r ≤ nonZeroDivisors R := Submonoid.powers_le.2 hr
    have h1 : p.reverse.eval r = 0 :=
      IsLocalization.injective S hle (h0.trans (map_zero (algebraMap R S)).symm)
    have h2 : r ∣ p.reverse.eval r - p.reverse.eval 0 := by
      simpa only [sub_zero] using sub_dvd_eval_sub r 0 p.reverse
    rw [h1, ← coeff_zero_eq_eval_zero, coeff_zero_reverse, hpm.leadingCoeff, zero_sub] at h2
    exact isUnit_of_dvd_one (dvd_neg.1 h2)
  · exact Module.Finite.equiv (IsLocalization.atUnit R S r hu).toLinearEquiv

end IsLocalization.Away

namespace AdjoinRoot

variable {R : Type*} [CommRing R]

/-- **Adjoining an inverse of a non-zero-divisor `r` gives a finite `R`-module only if `r` is a
unit.** The `R`-algebra `AdjoinRoot (C r * X - 1)` is finitely presented in any case. -/
theorem moduleFinite_C_mul_X_sub_one_iff (r : R) (hr : r ∈ nonZeroDivisors R) :
    Module.Finite R (AdjoinRoot (C r * X - 1)) ↔ IsUnit r := by
  have := IsLocalization.adjoin_inv r
  exact IsLocalization.Away.moduleFinite_iff_isUnit r hr

end AdjoinRoot
