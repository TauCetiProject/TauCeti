/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic

import Mathlib.RingTheory.Multiplicity
import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# Infinite-divisibility vanishing via `p`-adic Hausdorffness and multiplicity

Over a `(p)`-adically Hausdorff commutative ring `A₀`, if `ι : A₀ →+* B` sends `p` to a unit,
every element of `B` clears denominators by a power of `ι p` into `A₀`, powers of `ι x` descend
along `ι`, and every element of `A₀` divisible by all powers of `x` is divisible by `p`, then any
element of `B` divisible by every power of `ι x` vanishes
(`RingHom.eq_zero_of_forall_pow_dvd_of_isHausdorff`).

## Main results

* `RingHom.eq_zero_of_forall_pow_dvd_of_isHausdorff`: infinite-divisibility vanishing in `B` from
  `(p)`-adic Hausdorffness of `A₀` and finite `p`-multiplicity.

## References

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean`
  (`New.Period.BPlus.eq_zero_of_forall_pow_dvd`).
-/

public section

/-- Over a `(p)`-adically Hausdorff ring `A₀`, if `ι p` is a unit in `B`, every element of `B`
clears denominators by a power of `ι p` into `A₀`, powers of `ι x` descend along `ι`, and every
element of `A₀` divisible by all powers of `x` is divisible by `p`, then any element of `B`
divisible by every power of `ι x` vanishes. -/
theorem RingHom.eq_zero_of_forall_pow_dvd_of_isHausdorff {A₀ B : Type*} [CommRing A₀]
    [CommSemiring B] (ι : A₀ →+* B) {p x : A₀} [IsHausdorff (Ideal.span {p}) A₀] (hp : IsUnit (ι p))
    (hclear : ∀ y : B, ∃ (n : ℕ) (b : A₀), ι p ^ n * y = ι b)
    (hsep : ∀ c : A₀, (∀ m : ℕ, x ^ m ∣ c) → p ∣ c)
    (hdesc : ∀ (m : ℕ) (c : A₀), ι x ^ m ∣ ι c → x ^ m ∣ c) {y : B}
    (hy : ∀ m : ℕ, ι x ^ m ∣ y) : y = 0 := by
  by_contra hne
  obtain ⟨n, b, hb⟩ := hclear y
  have hbne : b ≠ 0 := by
    rintro rfl; exact hne ((hp.pow n).mul_right_eq_zero.mp (by simpa using hb))
  have hfin : FiniteMultiplicity p b := by
    by_contra hnf
    exact hbne (IsHausdorff.eq_zero_of_forall_pow_dvd p (FiniteMultiplicity.not_iff_forall.mp hnf))
  obtain ⟨c, hc, hpc⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  refine hpc (hsep c fun m ↦ hdesc m c ((hp.pow (multiplicity p b)).dvd_mul_left.mp ?_))
  rw [← map_pow ι p, ← map_mul, ← hc, ← hb]
  exact (hy m).mul_left _
