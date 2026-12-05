/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Rat

/-!
# Topological division rings and fields

This file records basic facts about topological division rings and fields, and about ratios of
consecutive terms of sequences in a topological group with zero.

## Main results

* `DivisionRing.charZero_of_continuousSMul_rat`: a `T₁` topological division ring with
  continuous rational scalar multiplication has characteristic zero.
* `tendsto_add_two_div_of_tendsto_add_one_div`: if `g(n + 1) / g(n) → r` for an eventually
  nonzero sequence `g`, then `g(n + 2) / g(n) → r * r`.
-/

public section

namespace DivisionRing

/-- A `T₁` topological division ring with continuous rational scalar multiplication has
characteristic zero. -/
theorem charZero_of_continuousSMul_rat {𝕜 : Type*} [DivisionRing 𝕜] [TopologicalSpace 𝕜]
    [T1Space 𝕜] [ContinuousSMul ℚ 𝕜] : CharZero 𝕜 :=
  charZero_of_inj_zero fun m hm ↦ by
    by_contra hm0
    have hidx : Filter.Tendsto (fun n : ℕ ↦ ((m * n + 1 : ℕ) : ℚ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop.2 fun q ↦
        let ⟨N, hN⟩ := exists_nat_ge q
        Filter.eventually_atTop.2 ⟨N, fun n hn ↦ hN.trans <| Nat.cast_le.mpr <|
          hn.trans <| Nat.le_succ_of_le <| Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hm0)⟩
    have htend : Filter.Tendsto (fun n : ℕ ↦ (((m * n + 1 : ℕ) : ℚ)⁻¹) • (1 : 𝕜))
        Filter.atTop (nhds ((0 : ℚ) • (1 : 𝕜))) :=
      (tendsto_inv_atTop_zero.comp hidx).smul tendsto_const_nhds
    have hconst : ∀ n : ℕ, (((m * n + 1 : ℕ) : ℚ)⁻¹) • (1 : 𝕜) = 1 := fun n ↦ by
      rw [Rat.smul_def, Rat.cast_inv_nat]
      simp [hm]
    have hzero : (0 : ℚ) • (1 : 𝕜) = 0 := by simp [Rat.smul_def]
    simp only [hconst, hzero, tendsto_const_nhds_iff] at htend
    exact one_ne_zero htend

end DivisionRing

open Filter in
/-- If the ratios `g(n + 1) / g(n)` of an eventually nonzero sequence in a topological group with
zero tend to `r`, the ratios `g(n + 2) / g(n)` tend to `r * r`. -/
theorem tendsto_add_two_div_of_tendsto_add_one_div {G₀ : Type*} [GroupWithZero G₀]
    [TopologicalSpace G₀] [ContinuousMul G₀] {g : ℕ → G₀} {r : G₀} (hne : ∀ᶠ n in atTop, g n ≠ 0)
    (h : Tendsto (fun n => g (n + 1) / g n) atTop (nhds r)) :
    Tendsto (fun n => g (n + 2) / g n) atTop (nhds (r * r)) := by
  refine ((h.comp (tendsto_add_atTop_nat 1)).mul h).congr' ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hne] with n hn
  exact div_mul_div_cancel₀ hn
