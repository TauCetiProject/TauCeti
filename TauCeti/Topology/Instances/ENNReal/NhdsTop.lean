/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Finite values tending to `∞` in `ℝ≥0∞`

The filter `𝓝[<] ∞` on `ℝ≥0∞` describes finite values that tend to `∞`. It is the image of
`atTop` on `ℝ` under `ENNReal.ofReal`, and `atTop` is its preimage. This transfers limits at
infinity of real functions to `ℝ≥0∞`.

## Main results

* `ENNReal.comap_ofReal_nhdsLT_top`: `comap ENNReal.ofReal (𝓝[<] ∞) = atTop`.
* `ENNReal.map_ofReal_atTop`: `map ENNReal.ofReal atTop = 𝓝[<] ∞`.
* `ENNReal.tendsto_const_div_nhdsLT_top`: `a / z` tends to `0` as `z → ∞`, for `a ≠ ∞`.
* `ENNReal.tendsto_sub_div_self_nhdsLT_top`: `(z - a) / z` tends to `1` as `z → ∞`, for `a ≠ ∞`.

## Provenance

`ENNReal.tendsto_sub_div_self_nhdsLT_top` is adapted from Statlib
(https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/Divergence/FDiv/DivFunction/DerivAtTop.lean` by Rémy Degenne and Lorenzo Luccioli. That
file is adapted from testing-lower-bounds (https://github.com/RemyDegenne/testing-lower-bounds).
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace ENNReal

/-- With this instance, Mathlib's `ENNReal.nhdsLT_neBot` shows that `𝓝[<] ∞` is nontrivial. -/
instance neZero_top : NeZero (∞ : ℝ≥0∞) := ⟨top_ne_zero⟩

/-- A real `x` tends to `+∞` if and only if `ENNReal.ofReal x` tends to `∞` through finite values:
the filter `atTop` on `ℝ` is the preimage of `𝓝[<] ∞` under `ENNReal.ofReal`. -/
theorem comap_ofReal_nhdsLT_top : comap ENNReal.ofReal (𝓝[<] ∞) = atTop := by
  refine le_antisymm (fun t ht ↦ ?_) (tendsto_iff_comap.1 (tendsto_nhdsWithin_iff.2
    ⟨tendsto_ofReal_atTop, .of_forall fun _ ↦ ofReal_lt_top⟩))
  obtain ⟨c, hc⟩ := mem_atTop_sets.1 ht
  refine ⟨Ioi (ENNReal.ofReal (max c 0)), mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds ofReal_lt_top), fun x hx ↦ hc x ?_⟩
  have hx' : max c 0 < x := (ofReal_lt_ofReal_iff_of_nonneg (le_max_right _ _)).1 hx
  exact (le_max_left _ _).trans hx'.le

/-- The filter `𝓝[<] ∞` of left neighbourhoods of `∞` in `ℝ≥0∞` is the image under `ENNReal.ofReal`
of the filter `atTop` on `ℝ`. -/
theorem map_ofReal_atTop : map ENNReal.ofReal atTop = 𝓝[<] ∞ := by
  rw [← comap_ofReal_nhdsLT_top, map_comap_of_mem]
  exact mem_of_superset self_mem_nhdsWithin fun y hy ↦ ⟨y.toReal, ofReal_toReal (ne_of_lt hy)⟩

/-- For `a ≠ ∞`, `a / z` tends to `0` as `z → ∞` through finite values. -/
theorem tendsto_const_div_nhdsLT_top {a : ℝ≥0∞} (ha : a ≠ ∞) :
    Tendsto (fun z ↦ a / z) (𝓝[<] ∞) (𝓝 0) := by
  simpa using (Tendsto.const_div (tendsto_id (α := ℝ≥0∞) (x := 𝓝 ∞))
    (Or.inr ha)).mono_left nhdsWithin_le_nhds

/-- For `a ≠ ∞`, `(z - a) / z` tends to `1` as `z → ∞` through finite values. -/
theorem tendsto_sub_div_self_nhdsLT_top {a : ℝ≥0∞} (ha : a ≠ ∞) :
    Tendsto (fun z ↦ (z - a) / z) (𝓝[<] ∞) (𝓝 1) := by
  have hlim : Tendsto (fun z ↦ 1 - a / z) (𝓝[<] ∞) (𝓝 1) := by
    simpa using Tendsto.sub tendsto_const_nhds (tendsto_const_div_nhdsLT_top ha)
      (Or.inl one_ne_top)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_top] with z hz
  rw [ENNReal.sub_div fun _ _ ↦ hz.1.ne', ENNReal.div_self hz.1.ne' hz.2.ne]

end ENNReal
