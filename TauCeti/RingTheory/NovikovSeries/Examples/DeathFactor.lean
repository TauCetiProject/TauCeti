/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NoncommRing

/-!
# The factor `1 + β e^A` of a death and its first-order truncations

When a pair of generators of a Novikov complex dies along a one-parameter family, the torsion and
the zeta function of the complex each change by a power of a principal unit `1 + b`, where `b` is
a series of strictly positive periods read off from the local differential of the pair; the
torsion factor is `(1 + b)^((-1)^(i+1))` and the zeta factor `(1 + b)^((-1)^i)`, so the two cancel
in their product (Hutchings, *Lecture notes on Morse homology*, §7.5). This file works out the
simplest case, a single monomial `b = β e^A` with `N A > 0`, and shows that this cancellation is
an identity of complete Novikov series that cannot be seen to first order.

* The inverse is the geometric series
  `(1 + β e^A)⁻¹ = ∑ₖ (-β)ᵏ e^(k • A) = 1 - β e^A + β² e^(2A) - ⋯`
  (`TauCeti.NovikovSeries.ringInverse_one_add_single`): its coefficient at `k • A` is `(-β)ᵏ`
  (`TauCeti.NovikovSeries.coeff_ringInverse_one_add_single_nsmul`), and it vanishes at every
  exponent that is not a multiple of `A`. These expansions are general facts about monomials of
  positive period, in `TauCeti/RingTheory/NovikovSeries/TopologicalRing.lean`.
* Over a `ℚ`-algebra the logarithm is
  `log (1 + β e^A) = ∑ₙ (-1)ⁿ βⁿ⁺¹ / (n + 1) e^((n + 1) • A) = β e^A - β² e^(2A) / 2 + ⋯`
  (`TauCeti.NovikovSeries.hasSum_log_one_add_single`,
  `TauCeti.NovikovSeries.coeff_log_one_add_single_succ_nsmul`, in
  `TauCeti/RingTheory/NovikovSeries/ExpLog.lean`).
* Below the period `2 N A`, the inverse agrees with `1 - β e^A`
  (`TauCeti.NovikovSeries.trunc_ringInverse_one_add_single`), while `1 + β e^A` has no higher
  term at all. These first-order truncations of the two factors multiply to
  `1 - β² e^(2A)` (`TauCeti.NovikovSeries.one_add_single_mul_one_sub_single`), which is not `1` as
  soon as `β² ≠ 0` (`TauCeti.NovikovSeries.one_add_single_mul_one_sub_single_ne_one`). So the
  factors of a death cancel only to all orders, and a first-order coefficient computation does not
  prove such a cancellation.

## Main results

* `TauCeti.NovikovSeries.trunc_ringInverse_one_add_single`: the first-order truncation of
  `(1 + β e^A)⁻¹` is `1 - β e^A`.
* `TauCeti.NovikovSeries.one_add_single_mul_one_sub_single` and
  `TauCeti.NovikovSeries.one_add_single_mul_one_sub_single_ne_one`: the first-order truncations
  multiply to `1 - β² e^(2A) ≠ 1`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §7.5 (Reidemeister torsion, periodic orbits and the zeta
  function).
* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory and Reidemeister torsion*,
  Geom. Topol. 3 (1999), Section 2.
-/

public section

noncomputable section

open Set

namespace TauCeti.NovikovSeries

section Ring

variable {R H : Type*} [Ring R] [AddMonoid H] {N : H →+ ℝ} {A : H}

/-- **The first-order truncation of `(1 + β e^A)⁻¹`**: below the period `2 N A`, the inverse of
`1 + β e^A` agrees with `1 - β e^A`. -/
theorem trunc_ringInverse_one_add_single (hA : 0 < N A) (β : R) :
    trunc (2 * N A) (Ring.inverse (1 + single A β : NovikovSeries R H N)) =
      trunc (2 * N A) (1 - single A β : NovikovSeries R H N) := by
  classical
  have hA0 : A ≠ 0 := fun h => hA.ne' (by rw [h, map_zero])
  ext h
  simp only [trunc_apply]
  split_ifs with hh
  · rw [coeff_sub, coeff_one]
    by_cases hr : h ∈ range fun k : ℕ => k • A
    · -- Below the period `2 N A`, the only multiples of `A` are `0` and `A` itself.
      obtain ⟨k, rfl⟩ := hr
      have hk : k < 2 := by
        rw [map_nsmul, nsmul_eq_mul] at hh
        exact_mod_cast lt_of_mul_lt_mul_right hh hA.le
      rw [coeff_ringInverse_one_add_single_nsmul hA]
      interval_cases k
      · simp [Ne.symm hA0]
      · simp [hA0]
    · have h0 : h ≠ 0 := fun e => hr ⟨0, by simp [e]⟩
      have h1 : h ≠ A := fun e => hr ⟨1, by simp [e]⟩
      simp [coeff_ringInverse_one_add_single_of_notMem hA β hr, h0, h1]
  · rfl

/-- The factor `1 + β e^A` and the first-order truncation `1 - β e^A` of its inverse multiply to
`1 - β² e^(2A)`. -/
theorem one_add_single_mul_one_sub_single (A : H) (β : R) :
    (1 + single A β : NovikovSeries R H N) * (1 - single A β) = 1 - single (2 • A) (β ^ 2) := by
  rw [← single_pow, sq]
  noncomm_ring

/-- **The first-order truncations of the factors of a death do not cancel**: as soon as
`β² ≠ 0`, the product of `1 + β e^A` with the first-order truncation `1 - β e^A` of its inverse is
not `1`. -/
theorem one_add_single_mul_one_sub_single_ne_one (A : H) {β : R} (hβ : β ^ 2 ≠ 0) :
    (1 + single A β : NovikovSeries R H N) * (1 - single A β) ≠ 1 := by
  rw [one_add_single_mul_one_sub_single, Ne, sub_eq_self, single_eq_zero_iff]
  exact hβ

end Ring

end TauCeti.NovikovSeries
