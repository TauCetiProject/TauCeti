/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TateGauge.Basic

import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Smoothing

/-!
# Multiplicative seminorms below the Tate gauge

Let `A₀` be a subring of a commutative ring `A`, and let `ϖ` be a unit of `A` that lies in `A₀`,
such that a power of `ϖ` moves each element of `A` into `A₀`. If `ϖ⁻¹` does not lie in `A₀`, the
Tate gauge of `A₀` and `ϖ` does not vanish at `1`, so it bounds a multiplicative seminorm from
above. This produces real-valued multiplicative seminorms from subrings.

## Main results

* `TauCeti.Huber.exists_mulRingSeminorm_le_tateGauge`: under these hypotheses, for each base
  `a > 1`, a multiplicative ring seminorm lies below the Tate gauge.

## References

* S. Bosch, U. Güntzer, R. Remmert, *Non-Archimedean Analysis*, Springer, 1984, §1.3.2 and §1.3.3.
-/

public section

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] {A₀ : Subring A} {ϖ : Aˣ} {a : ℝ}

/-- Let `ϖ ∈ A₀`, let some power of `ϖ` move each element of `A` into `A₀`, and let `1 < a`. If
`ϖ⁻¹` does not lie in `A₀`, some multiplicative ring seminorm lies below the Tate gauge of `A₀` and
`ϖ` at base `a`. -/
theorem exists_mulRingSeminorm_le_tateGauge (hϖ : (ϖ : A) ∈ A₀)
    (hA : ∀ x : A, ∃ n : ℤ, ((ϖ ^ n : Aˣ) : A) * x ∈ A₀) (ha : 1 < a)
    (hinv : ((ϖ⁻¹ : Aˣ) : A) ∉ A₀) :
    ∃ p : MulRingSeminorm A, ∀ x, p x ≤ tateGauge A₀ ϖ a x := by
  have hone : tateSeminorm hϖ hA ha 1 ≠ 0 := fun h ↦ by
    rw [coe_tateSeminorm] at h
    have hmem := (tateGauge_eq_zero_iff_forall hϖ (hA 1) ha).mp h 1
    rw [mul_one, Nat.cast_one, zpow_neg_one] at hmem
    exact hinv hmem
  obtain ⟨p, hp⟩ := RingSeminorm.exists_mulRingSeminorm_le
    (tateSeminorm hϖ hA ha).isPowMul_smoothing
    (RingSeminorm.smoothing_eq_zero_iff.not.mpr (RingSeminorm.ne_zero_iff.mpr ⟨1, hone⟩))
  refine ⟨p, fun x ↦ ?_⟩
  rw [← coe_tateSeminorm hϖ hA ha]
  exact (hp x).trans ((tateSeminorm hϖ hA ha).smoothing_le_self x)

end TauCeti.Huber
