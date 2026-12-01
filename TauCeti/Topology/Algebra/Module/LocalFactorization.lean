/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Uniqueness of the exponent of a local factorization

Let `z` be a point of a topological division ring `𝕜` that is not isolated, so that the punctured
neighbourhoods of `z` form a nontrivial filter. Off `z`, a function with values in a Hausdorff
space on which `𝕜` acts continuously can be written as `(w - z) ^ m • v w`, with `m : ℤ` and `v`
continuous and nonzero at `z`, for at most one `m`
(`ContinuousAt.eq_of_eventually_sub_zpow_smul_eq`, and its form for natural exponents
`ContinuousAt.eq_of_eventually_sub_pow_smul_eq`): off `z` the power can be cancelled. This is
the continuous-factor analogue of Mathlib's `AnalyticAt.unique_eventuallyEq_zpow_smul_ne_zero`,
which requires analytic factors. Two such factorizations of the same function also have the
same leading value `v z` (`ContinuousAt.eq_and_eq_of_eventuallyEq_sub_zpow_smul`).
-/

public section

open Filter Topology

variable {𝕜 E : Type*} [DivisionRing 𝕜] [TopologicalSpace 𝕜] [ContinuousSub 𝕜] [ContinuousMul 𝕜]
  [Zero E] [MulActionWithZero 𝕜 E] [TopologicalSpace E] [T2Space E] [ContinuousSMul 𝕜 E]

/-- The exponent `m : ℤ` of a local factorization `(w - z) ^ m • v w` off `z`, with `v` continuous
and nonzero at `z`, is unique. -/
theorem ContinuousAt.eq_of_eventually_sub_zpow_smul_eq {z : 𝕜} [(𝓝[≠] z).NeBot] {m n : ℤ}
    {u v : 𝕜 → E} (hu : ContinuousAt u z) (hu₀ : u z ≠ 0) (hv : ContinuousAt v z)
    (hv₀ : v z ≠ 0) (h : ∀ᶠ w in 𝓝[≠] z, (w - z) ^ m • u w = (w - z) ^ n • v w) : m = n := by
  wlog hmn : m < n generalizing m n u v
  · rcases (not_lt.mp hmn).eq_or_lt with h' | h'
    · exact h'.symm
    · exact (this hv hv₀ hu hu₀ (h.mono fun w hw ↦ hw.symm) h').symm
  exfalso
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k ≠ 0 ∧ n = m + k := ⟨(n - m).toNat, by omega, by omega⟩
  -- Off `z`, cancelling `(w - z) ^ m` gives `u w = (w - z) ^ k • v w`, which tends to `0`.
  have hlim : Tendsto (fun w ↦ (w - z) ^ k • v w) (𝓝[≠] z) (𝓝 (u z)) := by
    refine (hu.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [h, self_mem_nhdsWithin] with w hw hwz
    have hwz' : w - z ≠ 0 := sub_ne_zero.mpr hwz
    rwa [zpow_add₀ hwz', zpow_natCast, mul_smul,
      (IsUnit.mk0 _ (zpow_ne_zero m hwz')).smul_left_cancel] at hw
  have h0 : Tendsto (fun w ↦ (w - z) ^ k • v w) (𝓝[≠] z) (𝓝 0) := by
    have hc : ContinuousAt (fun w ↦ (w - z) ^ k • v w) z :=
      ((continuousAt_id.fun_sub continuousAt_const).pow _).smul hv
    simpa [zero_pow hk] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact hu₀ (tendsto_nhds_unique hlim h0)

/-- The exponent `m : ℕ` of a local factorization `(w - z) ^ m • v w` off `z`, with `v` continuous
and nonzero at `z`, is unique. -/
theorem ContinuousAt.eq_of_eventually_sub_pow_smul_eq {z : 𝕜} [(𝓝[≠] z).NeBot] {m n : ℕ}
    {u v : 𝕜 → E} (hu : ContinuousAt u z) (hu₀ : u z ≠ 0) (hv : ContinuousAt v z)
    (hv₀ : v z ≠ 0) (h : ∀ᶠ w in 𝓝[≠] z, (w - z) ^ m • u w = (w - z) ^ n • v w) : m = n :=
  Int.ofNat_inj.mp <| hu.eq_of_eventually_sub_zpow_smul_eq hu₀ hv hv₀ <| by
    simpa only [zpow_natCast] using h

/-- Two local factorizations `(z - a) ^ m • u z` and `(z - a) ^ n • v z` off `a` of the same
function, with `m n : ℤ` and `u` and `v` continuous and nonzero at `a`, have the same exponent and
the same leading value. -/
theorem ContinuousAt.eq_and_eq_of_eventuallyEq_sub_zpow_smul {a : 𝕜} [(𝓝[≠] a).NeBot]
    {f u v : 𝕜 → E} {m n : ℤ} (hu : ContinuousAt u a) (hv : ContinuousAt v a) (hu₀ : u a ≠ 0)
    (hv₀ : v a ≠ 0) (hfu : f =ᶠ[𝓝[≠] a] fun z ↦ (z - a) ^ m • u z)
    (hfv : f =ᶠ[𝓝[≠] a] fun z ↦ (z - a) ^ n • v z) :
    m = n ∧ u a = v a := by
  obtain rfl : m = n := hu.eq_of_eventually_sub_zpow_smul_eq hu₀ hv hv₀ (hfu.symm.trans hfv)
  refine ⟨rfl, tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] a)
    hu.continuousWithinAt hv.continuousWithinAt ?_⟩
  -- Off `a`, the common power `(z - a) ^ m` cancels.
  filter_upwards [self_mem_nhdsWithin, hfu.symm.trans hfv] with z hz heq
  exact (IsUnit.mk0 _ (zpow_ne_zero m (sub_ne_zero.mpr hz))).smul_left_cancel.mp heq
