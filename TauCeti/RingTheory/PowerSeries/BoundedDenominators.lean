/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Power series with coefficientwise bounded denominators

Let `K` be an algebra over a commutative ring `D`, let `r ∈ D`, and let `c : Q → K⟦X⟧` be a family
of power series. It has *coefficientwise bounded denominators* if, for each `k`, one power of `r`
carries the coefficients of `X ^ k` in all the series `c x` into the image of `D`. The power may
depend on `k`, whereas `HahnSeries.HasBoundedDenominators` asks for one denominator for all
coefficients of one series.

## Main definitions

* `TauCeti.HasCoeffwiseBoundedDenominators`: coefficientwise bounded denominators.

## Main results

* `TauCeti.HasCoeffwiseBoundedDenominators.exists_forall_lt`: finitely many coefficients have a
  common bound.
* `TauCeti.hasCoeffwiseBoundedDenominators_map`: series over `D` have no denominators.
-/

public section

open PowerSeries

namespace TauCeti

variable {Q D K : Type*} [CommRing D] [CommRing K] [Algebra D K]

/-- A map `c : Q → K⟦X⟧` to the power series over a `D`-algebra `K` has denominators
*coefficientwise bounded* by `r : D` if for every `k` a single power of `r` carries the coefficients
of `X ^ k` in all the series `c x` into the image of `D`. The power may depend on `k`, whereas
`HahnSeries.HasBoundedDenominators` asks for one denominator for all coefficients of one series. -/
def HasCoeffwiseBoundedDenominators (r : D) (c : Q → K⟦X⟧) : Prop :=
  ∀ k, ∃ N : ℕ, ∀ x, algebraMap D K r ^ N * coeff k (c x) ∈ (algebraMap D K).range

theorem hasCoeffwiseBoundedDenominators_iff {r : D} {c : Q → K⟦X⟧} :
    HasCoeffwiseBoundedDenominators r c ↔
      ∀ k, ∃ N : ℕ, ∀ x, algebraMap D K r ^ N * coeff k (c x) ∈ (algebraMap D K).range :=
  (Iff.rfl)

/-- The coefficients of `X ^ k` for `k < n` have a common bound, and every larger exponent is again
a bound. -/
theorem HasCoeffwiseBoundedDenominators.exists_forall_lt {r : D} {c : Q → K⟦X⟧}
    (hc : HasCoeffwiseBoundedDenominators r c) (n : ℕ) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ k < n, ∀ x,
      algebraMap D K r ^ N * coeff k (c x) ∈ (algebraMap D K).range := by
  choose N hN using hc
  refine ⟨(Finset.range n).sup N, fun M hM k hk x ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le
    ((Finset.le_sup (f := N) (Finset.mem_range.2 hk)).trans hM)
  rw [add_comm, pow_add, mul_assoc, ← map_pow]
  exact mul_mem ⟨_, rfl⟩ (hN k x)

/-- The trivial deformation `D⟦X⟧` has no denominators. -/
theorem hasCoeffwiseBoundedDenominators_map (r : D) :
    HasCoeffwiseBoundedDenominators r (PowerSeries.map (algebraMap D K)) :=
  fun _ ↦ ⟨0, fun _ ↦ by simp⟩

end TauCeti
