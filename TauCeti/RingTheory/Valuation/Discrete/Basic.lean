/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Discrete.Basic
import TauCeti.Algebra.GroupWithZero.Range

/-!
# Basic facts about discrete valuations

A surjective valuation into a linearly ordered commutative group with zero whose units form a
nontrivial cyclic group (such as `ℤᵐ⁰`) is rank-one discrete
(`Valuation.IsRankOneDiscrete.of_surjective`).

For a `ℤᵐ⁰`-valued valuation with an element `t` of valuation `exp (-1)`, every nonzero element is
an integer power of `t` times an element of valuation one. So a map commuting with multiplication
by the powers of `t` and preserving the valuation ring does not increase valuations
(`Valuation.map_le_of_zpow_mul`).

## Main results

* `Valuation.IsRankOneDiscrete.of_surjective`: a surjective valuation into a linearly ordered
  commutative group with zero whose units form a nontrivial cyclic group is rank-one discrete.
* `Valuation.map_le_of_zpow_mul`: a map commuting with multiplication by the powers of an element
  of valuation `exp (-1)` and preserving the valuation ring does not increase valuations.
-/

public section

namespace Valuation

/-- A surjective valuation into a linearly ordered commutative group with zero whose units form a
nontrivial cyclic group (such as `ℤᵐ⁰`) is rank-one discrete. -/
theorem IsRankOneDiscrete.of_surjective {R Γ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ] [IsCyclic Γˣ] [Nontrivial Γˣ]
    {v : Valuation R Γ} (hv : Function.Surjective v) : v.IsRankOneDiscrete :=
  have := v.nontrivial_valueGroup_of_surjective hv
  .mk' v

open scoped WithZero in
/-- Let `t` have valuation `exp (-1)` for a `ℤᵐ⁰`-valued valuation `v`. A map which commutes with
multiplication by the integer powers of `t` and preserves the valuation ring does not increase
valuations: every nonzero element is such a power times an element of valuation one. -/
theorem map_le_of_zpow_mul {K : Type*} [DivisionRing K] (v : Valuation K ℤᵐ⁰) {t : K}
    (ht : v t = WithZero.exp (-1 : ℤ)) (f : K → K) (hf : ∀ (m : ℤ) b, f (t ^ m * b) = t ^ m * f b)
    (hf₁ : ∀ b, v b ≤ 1 → v (f b) ≤ 1) (a : K) : v (f a) ≤ v a := by
  by_cases ha : a = 0
  · -- `f 0 = t * f 0` and `t ≠ 1`, so `f 0 = 0`.
    have h₀ : f 0 = t * f 0 := by simpa using hf 1 0
    have ht₁ : t ≠ 1 := fun h ↦ by simp [h, ← WithZero.exp_zero] at ht
    have hf₀ : f 0 = 0 := by_contra fun h ↦ ht₁ ((mul_eq_right₀ h).mp h₀.symm)
    simp [ha, hf₀]
  -- Divide by a power of `t` with the same valuation as `a`.
  have hva : v a ≠ 0 := by simpa using ha
  let m := -WithZero.log (v a)
  have hm : v (t ^ m) = v a := by
    rw [map_zpow₀, ht, ← WithZero.exp_zsmul]
    simpa [m] using WithZero.exp_log hva
  have hne : t ^ m ≠ 0 := fun hz ↦ hva (by simpa [hz] using hm.symm)
  have hb : v ((t ^ m)⁻¹ * a) ≤ 1 := by rw [map_mul, map_inv₀, hm, inv_mul_cancel₀ hva]
  calc
    v (f a) = v (t ^ m) * v (f ((t ^ m)⁻¹ * a)) := by
      rw [← map_mul, ← hf, mul_inv_cancel_left₀ hne]
    _ ≤ v a := hm ▸ mul_le_of_le_one_right zero_le (hf₁ _ hb)

end Valuation
