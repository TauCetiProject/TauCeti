/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Algebraic ratio descent for integral elements

Unit reflection and constant-term proportionality for elements integral over a base field `K ⊆ R`
inside a faithful `R`-algebra integral domain `L`.

## Main results

* `IsIntegral.isUnit_of_isIntegral_eq_mul`: unit reflection for a nonzero integral element
  `x = z * v`.
* `IsIntegral.mul_eq_of_isIntegral_of_mul_eq_add_mul`,
  `IsIntegral.ne_zero_of_isIntegral_of_mul_eq_add_mul`: constant-term proportionality and
  nonvanishing from `γ₀ = a * γ₁` and `p * γₗ = wₗ + z * uₗ`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Crystalline/FixedRatios.lean` (`isUnit_of_isIntegral_eq_mul`,
`mul_wittFq_eq_of_pow_mul_eq`, and `exists_wittFq_mul_eq_of_eq_mul`), generalized to arbitrary
commutative rings and integral domains.
-/

public section

namespace IsIntegral

section IntegralRatio

variable {K R L : Type*} [Field K] [CommRing R] [CommRing L] [IsDomain L]
  [Algebra K R] [Algebra R L] [Algebra K L] [IsScalarTower K R L] [FaithfulSMul R L]

/-- If a nonzero element `x` integral over a field `K ⊆ R` factors as `algebraMap R L z * v`
with `z : R` and `v : L` integral over `R`, then `z` is a unit of `R`. -/
theorem isUnit_of_isIntegral_eq_mul {x v : L} {z : R}
    (hx : IsIntegral K x) (hx₀ : x ≠ 0) (hv : IsIntegral R v)
    (hx_eq : x = algebraMap R L z * v) : IsUnit z := by
  let S : Subalgebra K L := (integralClosure R L).restrictScalars K
  have hxS : IsIntegral K (⟨x, hx.tower_top⟩ : S) :=
    (isIntegral_algHom_iff S.val Subtype.val_injective).mp hx
  obtain ⟨u, hu⟩ := (hxS.isUnit (mt (congrArg Subtype.val) hx₀)).exists_left_inv
  have : FaithfulSMul R (integralClosure R L) := .tower_bot R _ L
  refine .of_map (algebraMap R (integralClosure R L)) z
    (.of_mul_eq_one ⟨u.val * v, u.property.mul hv⟩ (Subtype.ext ?_))
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, OneMemClass.coe_one]
  rw [mul_left_comm, ← hx_eq]
  simpa using congrArg Subtype.val hu

/-- If `γ₀ = a * γ₁` in `L` and `p * γₗ = wₗ + z * uₗ` (`l = 0, 1`), with `a, w₀, w₁` integral
over `K ⊆ R` and `z` not a unit of `R`, then `a * w₁ = w₀`. -/
theorem mul_eq_of_isIntegral_of_mul_eq_add_mul {a w₀ w₁ : L} {p z γ₀ γ₁ u₀ u₁ : R}
    (ha : IsIntegral K a) (hw₀ : IsIntegral K w₀) (hw₁ : IsIntegral K w₁) (hz : ¬ IsUnit z)
    (hγ : algebraMap R L γ₀ = a * algebraMap R L γ₁)
    (h₀ : algebraMap R L (p * γ₀) = w₀ + algebraMap R L (z * u₀))
    (h₁ : algebraMap R L (p * γ₁) = w₁ + algebraMap R L (z * u₁)) :
    a * w₁ = w₀ := by
  by_contra h_ne
  have h_eq : a * w₁ - w₀ = algebraMap R L z * (algebraMap R L u₀ - algebraMap R L u₁ * a) := by
    have hp : algebraMap R L (p * γ₀) = a * algebraMap R L (p * γ₁) := by
      rw [map_mul, map_mul, hγ]; ring
    rw [h₀, h₁, map_mul, map_mul] at hp
    linear_combination -hp
  exact hz (isUnit_of_isIntegral_eq_mul ((ha.mul hw₁).sub hw₀) (sub_ne_zero.mpr h_ne)
    (isIntegral_algebraMap.sub (isIntegral_algebraMap.mul ha.tower_top)) h_eq)

/-- Under the hypotheses of `mul_eq_of_isIntegral_of_mul_eq_add_mul` with `w₀, w₁` from a
commutative semiring `W`, if `p` is a unit of `R` and `z` does not divide both `γ₀` and `γ₁`,
then `w₁ ≠ 0`. -/
theorem ne_zero_of_isIntegral_of_mul_eq_add_mul {W : Type*} [CommSemiring W]
    [Algebra W R] [Algebra W L] [IsScalarTower W R L]
    {a : L} {w₀ w₁ : W} {p z γ₀ γ₁ u₀ u₁ : R}
    (ha : IsIntegral K a) (hw₀ : IsIntegral K (algebraMap W L w₀))
    (hp : IsUnit p) (h_not_dvd : ¬ (z ∣ γ₀ ∧ z ∣ γ₁))
    (hγ : algebraMap R L γ₀ = a * algebraMap R L γ₁)
    (h₀ : p * γ₀ = algebraMap W R w₀ + z * u₀)
    (h₁ : p * γ₁ = algebraMap W R w₁ + z * u₁) :
    w₁ ≠ 0 := by
  intro hw₁_zero
  have hw₁ : IsIntegral K (algebraMap W L w₁) := by
    rw [hw₁_zero, map_zero]
    exact isIntegral_zero
  have h_aw : a * algebraMap W L w₁ = algebraMap W L w₀ :=
    mul_eq_of_isIntegral_of_mul_eq_add_mul ha hw₀ hw₁ (fun hu ↦ h_not_dvd ⟨hu.dvd, hu.dvd⟩) hγ
      (by simpa [IsScalarTower.algebraMap_apply W R L] using congrArg (algebraMap R L) h₀)
      (by simpa [IsScalarTower.algebraMap_apply W R L] using congrArg (algebraMap R L) h₁)
  have hw₀_L : algebraMap W L w₀ = 0 := by simpa [hw₁_zero] using h_aw.symm
  have hw₀_R : algebraMap W R w₀ = 0 :=
    FaithfulSMul.algebraMap_injective R L
      (by rw [← IsScalarTower.algebraMap_apply, hw₀_L, map_zero])
  rw [hw₀_R, zero_add] at h₀
  rw [hw₁_zero, map_zero, zero_add] at h₁
  exact h_not_dvd ⟨hp.dvd_mul_left.mp ⟨u₀, h₀⟩, hp.dvd_mul_left.mp ⟨u₁, h₁⟩⟩

end IntegralRatio

end IsIntegral
