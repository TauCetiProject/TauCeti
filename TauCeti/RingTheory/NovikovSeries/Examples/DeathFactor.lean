/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.ExpLog

/-!
# The factor `1 + β e^A` of a death and its first-order truncations

When a pair of generators of a Novikov complex dies along a one-parameter family, the torsion and
the zeta function of the complex each change by a power of a principal unit `1 + b`, where `b` is
a series of strictly positive periods read off from the local differential of the pair; the
torsion factor is `(1 + b)^((-1)^(i+1))` and the zeta factor `(1 + b)^((-1)^i)`, so the two cancel
in their product (Hutchings, §7.5). This file works out the simplest case, a single monomial
`b = β e^A` with `N A > 0`, and shows that this cancellation is an identity of complete Novikov
series that cannot be seen to first order.

* The inverse is the geometric series
  `(1 + β e^A)⁻¹ = ∑ₖ (-β)ᵏ e^(k • A) = 1 - β e^A + β² e^(2A) - ⋯`
  (`TauCeti.NovikovSeries.ringInverse_one_add_single`): its coefficient at `k • A` is `(-β)ᵏ`
  (`TauCeti.NovikovSeries.coeff_ringInverse_one_add_single_nsmul`), and it vanishes at every
  exponent that is not a multiple of `A`.
* Over a `ℚ`-algebra the logarithm is
  `log (1 + β e^A) = ∑ₙ (-1)ⁿ βⁿ⁺¹ / (n + 1) e^((n + 1) • A) = β e^A - β² e^(2A) / 2 + ⋯`
  (`TauCeti.NovikovSeries.hasSum_log_one_add_single`,
  `TauCeti.NovikovSeries.coeff_log_one_add_single_succ_nsmul`).
* Below the period `2 N A`, the inverse agrees with `1 - β e^A`
  (`TauCeti.NovikovSeries.trunc_ringInverse_one_add_single`), while `1 + β e^A` has no higher
  term at all. These first-order truncations of the two factors multiply to
  `1 - β² e^(2A)` (`TauCeti.NovikovSeries.one_add_single_mul_one_sub_single`), which is not `1` as
  soon as `β² ≠ 0` (`TauCeti.NovikovSeries.one_add_single_mul_one_sub_single_ne_one`). So the
  factors of a death cancel only to all orders, and a first-order coefficient computation does not
  prove such a cancellation.

## Main results

* `TauCeti.NovikovSeries.ringInverse_one_add_single`: `(1 + β e^A)⁻¹ = ∑ₖ (-β)ᵏ e^(k • A)`.
* `TauCeti.NovikovSeries.coeff_ringInverse_one_add_single_nsmul` and
  `TauCeti.NovikovSeries.coeff_ringInverse_one_add_single_of_notMem`: its coefficients.
* `TauCeti.NovikovSeries.trunc_ringInverse_one_add_single`: its first-order truncation is
  `1 - β e^A`.
* `TauCeti.NovikovSeries.one_add_single_mul_one_sub_single` and
  `TauCeti.NovikovSeries.one_add_single_mul_one_sub_single_ne_one`: the first-order truncations
  multiply to `1 - β² e^(2A) ≠ 1`.
* `TauCeti.NovikovSeries.hasSum_log_one_add_single` and
  `TauCeti.NovikovSeries.coeff_log_one_add_single_succ_nsmul`: the logarithmic series of
  `1 + β e^A`.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  209–244, §7.5.
* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory and Reidemeister torsion*,
  Geom. Topol. 3 (1999), Section 2.
-/

public section

noncomputable section

open Function Set

namespace TauCeti.NovikovSeries

section Ring

variable {R H : Type*} [Ring R] [AddMonoid H] {N : H →+ ℝ} {A : H}

/-- The multiples of an exponent of positive period are pairwise distinct. -/
private theorem injective_nsmul_of_pos (hA : 0 < N A) : Injective fun k : ℕ => k • A := by
  intro k l hkl
  have h := congrArg N hkl
  simp only [map_nsmul, nsmul_eq_mul] at h
  exact Nat.cast_injective (mul_right_cancel₀ hA.ne' h)

/-- The monomials `(-β)ᵏ e^(k • A)` are summable for `N A > 0`. -/
private theorem summable_single_nsmul_neg_pow (hA : 0 < N A) (β : R) :
    Summable fun k : ℕ => (single (k • A) ((-β) ^ k) : NovikovSeries R H N) := by
  simpa only [single_pow] using (isTopologicallyNilpotent_single (N := N) hA (-β)).summable_pow

/-- **The inverse of `1 + β e^A`** is the geometric series `∑ₖ (-β)ᵏ e^(k • A)`, for `N A > 0`. -/
theorem ringInverse_one_add_single (hA : 0 < N A) (β : R) :
    Ring.inverse (1 + single A β : NovikovSeries R H N) =
      ∑' k : ℕ, single (k • A) ((-β) ^ k) := by
  have hu := isUnit_one_sub_single (N := N) hA (-β)
  have h := one_sub_single_mul_tsum (N := N) hA (-β)
  rw [single_neg, sub_neg_eq_add] at hu h
  simpa using (Ring.inverse_mul_eq_iff_eq_mul _ 1 _ hu).2 h.symm

/-- The coefficient of `(1 + β e^A)⁻¹` at `k • A` is `(-β)ᵏ`: the expansion
`(1 + β e^A)⁻¹ = 1 - β e^A + β² e^(2A) - ⋯`. -/
theorem coeff_ringInverse_one_add_single_nsmul (hA : 0 < N A) (β : R) (k : ℕ) :
    (Ring.inverse (1 + single A β : NovikovSeries R H N)).coeff (k • A) = (-β) ^ k := by
  rw [ringInverse_one_add_single hA]
  exact coeff_of_hasSum_single (injective_nsmul_of_pos hA)
    (summable_single_nsmul_neg_pow hA β).hasSum k

/-- The inverse of `1 + β e^A` vanishes at every exponent that is not a multiple of `A`. -/
theorem coeff_ringInverse_one_add_single_of_notMem (hA : 0 < N A) (β : R) {h : H}
    (hh : h ∉ range fun k : ℕ => k • A) :
    (Ring.inverse (1 + single A β : NovikovSeries R H N)).coeff h = 0 := by
  rw [ringInverse_one_add_single hA]
  exact coeff_tsum_eq_zero fun k => coeff_single_of_ne (fun e => hh ⟨k, e.symm⟩) _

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

section Log

variable {K H : Type*} [CommRing K] [Algebra ℚ K] [AddCommMonoid H] {N : H →+ ℝ} {A : H}

/-- **The logarithm of `1 + β e^A`**, for `N A > 0`, is the series
`∑ₙ (-1)ⁿ βⁿ⁺¹ / (n + 1) e^((n + 1) • A) = β e^A - β² e^(2A) / 2 + ⋯`. -/
theorem hasSum_log_one_add_single (hA : 0 < N A) (β : K) :
    HasSum (fun n : ℕ => (single ((n + 1) • A) ((-1) ^ n * (((n + 1 : ℕ) : ℚ)⁻¹ • β ^ (n + 1))) :
        NovikovSeries K H N))
      (NormedSpace.log (1 + single A β)) := by
  have ha : (⟨single A (-β), single_mem_nonnegSubring hA.le _⟩ : nonnegSubring K N) ∈
      posIdeal K N :=
    mem_posIdeal.2 fun h hh => coeff_single_of_ne (fun e => (e ▸ hh).not_gt hA) _
  have hlog := hasSum_log_one_sub ha
  -- Read the element `⟨single A (-β), _⟩` of the nonnegative subring as the series itself.
  dsimp only at hlog
  -- Each term `-(1 / (n + 1)) (-β e^A)ⁿ⁺¹` is the monomial `(-1)ⁿ βⁿ⁺¹ / (n + 1) e^((n + 1) • A)`.
  have hterm (n : ℕ) : -(((n + 1 : ℕ) : ℚ)⁻¹ • (single A (-β) : NovikovSeries K H N) ^ (n + 1)) =
      single ((n + 1) • A) ((-1) ^ n * (((n + 1 : ℕ) : ℚ)⁻¹ • β ^ (n + 1))) := by
    rw [single_pow, smul_single, ← single_neg]
    congr 1
    rw [Algebra.smul_def, Algebra.smul_def]
    ring
  have hone : (1 - single A (-β) : NovikovSeries K H N) = 1 + single A β := by
    rw [single_neg, sub_neg_eq_add]
  rwa [funext hterm, hone] at hlog

/-- The coefficient of `log (1 + β e^A)` at `(n + 1) • A` is `(-1)ⁿ βⁿ⁺¹ / (n + 1)`. -/
theorem coeff_log_one_add_single_succ_nsmul (hA : 0 < N A) (β : K) (n : ℕ) :
    (NormedSpace.log (1 + single A β : NovikovSeries K H N)).coeff ((n + 1) • A) =
      (-1) ^ n * (((n + 1 : ℕ) : ℚ)⁻¹ • β ^ (n + 1)) :=
  coeff_of_hasSum_single (g := fun n : ℕ => (n + 1) • A)
    ((injective_nsmul_of_pos (H := H) hA).comp (add_left_injective 1))
    (hasSum_log_one_add_single hA β) n

end Log

end TauCeti.NovikovSeries
