/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TateGauge.NormDatum

import TauCeti.Algebra.Group.Units.Hom
import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Smoothing
import TauCeti.RingTheory.Huber.PowerBounded.MulRingSeminorm

/-!
# Multiplicative seminorms below the Tate gauge

Let `A₀` be a subring of a commutative ring `A`, and let `ϖ` be a unit of `A` that lies in `A₀`,
such that a power of `ϖ` moves each element of `A` into `A₀`. If `ϖ⁻¹` does not lie in `A₀`, the
Tate gauge of `A₀` and `ϖ` does not vanish at `1`, so it bounds a multiplicative seminorm from
above. This produces real-valued multiplicative seminorms from subrings.

Conversely, for a norm datum of a Tate ring, every continuous multiplicative seminorm whose value at
the pseudouniformiser is the radius of the datum lies below the Tate norm.

## Main results

* `TauCeti.Huber.exists_mulRingSeminorm_le_tateGauge`: under these hypotheses, for each base
  `a > 1`, a multiplicative ring seminorm lies below the Tate gauge.
* `TauCeti.Huber.le_tateNorm`: a continuous multiplicative seminorm taking the radius of a norm
  datum on its pseudouniformiser is bounded by the norm of the datum.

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

/-- A continuous multiplicative seminorm whose value at the pseudouniformiser of a norm datum is
the radius of the datum is bounded by the norm of the datum. -/
theorem le_tateNorm [TopologicalSpace A] [IsTopologicalRing A] {F : Type*} [FunLike F A ℝ]
    [MulRingSeminormClass F A ℝ] (d : TateNormDatum A) {p : F} (hp : Continuous p)
    (hϖ : p d.pseudoUniformizer = d.radius) (x : A) : p x ≤ tateNorm d x := by
  refine le_of_forall_gt fun t ht ↦ ?_
  obtain ⟨n, hn, hnt⟩ := (tateNorm_lt_iff d).1 ht
  have h1 : p (((d.pseudoUniformizer ^ (-n) : Aˣ) : A) * x) ≤ 1 :=
    hp.apply_le_one_of_isPowerBounded d.isTopologicallyNilpotent_pseudoUniformizer
      (hϖ.trans_ne d.radius_pos.ne') (d.isBounded_ringOfDefinition.isPowerBounded_of_mem hn)
  refine lt_of_le_of_lt ?_ hnt
  calc p x = p ((d.pseudoUniformizer ^ n : Aˣ) : A) *
        p (((d.pseudoUniformizer ^ (-n) : Aˣ) : A) * x) := by
        rw [← map_mul, zpow_neg, Units.mul_inv_cancel_left]
    _ ≤ d.radius ^ n := by
        rw [map_units_zpow p, hϖ]
        exact mul_le_of_le_one_right (zpow_nonneg d.radius_pos.le n) h1

end TauCeti.Huber
