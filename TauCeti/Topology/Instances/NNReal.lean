/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Topology, strict bounds near one, and continuous homomorphisms in `ℝ≥0`

A strict bound `c < a` persists for `c * C ^ n` when `C` is slightly greater than one. This
absorbs a small multiplicative loss in estimates with a fixed natural power.

For `0 < c`, the maps `t ↦ (c + t)⁻¹` and `t ↦ t * (c + t)⁻¹` are continuous on `ℝ≥0`
(`NNReal.continuous_inv_add`, `NNReal.continuous_mul_inv_add`).

The truncation `Real.toNNReal` maps `𝓝[>] 0` into `𝓝[≠] 0`
(`Real.tendsto_toNNReal_nhdsGT_zero_nhdsNE`), so a limit as a nonnegative scale `γ → 0` with
`γ ≠ 0` can be read off along a real parameter `y → 0⁺`.

A homomorphism from a group to `ℝ≥0` that is bounded on a subgroup is trivial there
(`MonoidHom.eq_one_of_mem_of_forall_le`); in particular a continuous homomorphism from a
topological group to `ℝ≥0` is trivial on every compact subgroup
(`MonoidHom.eq_one_of_mem_of_isCompact`).

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Filter
open scoped NNReal Topology

namespace NNReal

/-- A strict coefficient bound persists after multiplication by a fixed natural power of some
factor greater than one. -/
theorem exists_one_lt_mul_pow_lt (c : ℝ≥0) {a : ℝ≥0} (hca : c < a) (n : ℕ) :
    ∃ C : ℝ≥0, 1 < C ∧ c * C ^ n < a := by
  have hcont : ContinuousAt (fun C : ℝ≥0 ↦ c * C ^ n) 1 := by fun_prop
  have hnear : ∀ᶠ C in 𝓝 (1 : ℝ≥0), c * C ^ n < a :=
    hcont.eventually_lt_const (by simpa only [one_pow, mul_one] using hca)
  obtain ⟨C, hCa, hC⟩ :=
    ((hnear.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
      (f := 𝓝[>] (1 : ℝ≥0))
  exact ⟨C, hC, hCa⟩

/-- For a positive `c : ℝ≥0`, the shifted reciprocal `t ↦ (c + t)⁻¹` is continuous on `ℝ≥0`. -/
@[fun_prop]
theorem continuous_inv_add {c : ℝ≥0} (hc : 0 < c) :
    Continuous (fun t : ℝ≥0 ↦ (c + t)⁻¹) :=
  (continuous_const.add continuous_id).inv₀ fun t ↦ (add_pos_of_pos_of_nonneg hc t.property).ne'

/-- For a positive `c : ℝ≥0`, the bounded rational map `t ↦ t * (c + t)⁻¹` is continuous on
`ℝ≥0`. -/
@[fun_prop]
theorem continuous_mul_inv_add {c : ℝ≥0} (hc : 0 < c) :
    Continuous (fun t : ℝ≥0 ↦ t * (c + t)⁻¹) :=
  continuous_id.mul (continuous_inv_add hc)

end NNReal

/-- As `y → 0⁺` in `ℝ`, `y.toNNReal` tends to `0` in `ℝ≥0` while staying nonzero. -/
theorem Real.tendsto_toNNReal_nhdsGT_zero_nhdsNE :
    Tendsto Real.toNNReal (𝓝[>] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨(continuous_real_toNNReal.tendsto' 0 0 (by simp)).mono_left
    nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ hy ↦ (Real.toNNReal_pos.2 hy).ne'⟩

/-- A homomorphism `f : H →* ℝ≥0` that is bounded on a subgroup `K` is `1` on `K`: a value
`f k > 1` would have the unbounded powers `f (k ^ n)`, and `f k * f k⁻¹ = 1`. -/
theorem MonoidHom.eq_one_of_mem_of_forall_le {H : Type*} [Group H] (f : H →* ℝ≥0)
    {K : Subgroup H} {M : ℝ≥0} (hM : ∀ k ∈ K, f k ≤ M) {k : H} (hk : k ∈ K) : f k = 1 := by
  have h_le (x : H) (hx : x ∈ K) : f x ≤ 1 := by
    by_contra! h_gt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h_gt
    exact (hM _ (pow_mem hx n)).not_gt (by rwa [map_pow])
  refine le_antisymm (h_le k hk) ?_
  calc 1 = f k * f k⁻¹ := by rw [← map_mul, mul_inv_cancel, map_one]
    _ ≤ f k * 1 := by gcongr; exact h_le _ (inv_mem hk)
    _ = f k := mul_one _

/-- A continuous homomorphism `f : H →* ℝ≥0` is trivial on every compact subgroup: its image is
compact, hence bounded (`MonoidHom.eq_one_of_mem_of_forall_le`). -/
theorem MonoidHom.eq_one_of_mem_of_isCompact {H : Type*} [Group H] [TopologicalSpace H]
    (f : H →* ℝ≥0) (hf : Continuous f) {K : Subgroup H} (hK : IsCompact (K : Set H)) {k : H}
    (hk : k ∈ K) : f k = 1 := by
  obtain ⟨M, hM⟩ := (hK.image hf).isBounded.bddAbove
  exact f.eq_one_of_mem_of_forall_le (fun x hx ↦ hM ⟨x, hx, rfl⟩) hk
