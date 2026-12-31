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
`atTop` on `ℝ`, which transfers limits at infinity of real functions to `ℝ≥0∞`.

## Main results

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

instance nhdsLT_top_neBot : (𝓝[<] (∞ : ℝ≥0∞)).NeBot :=
  nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_top⟩

/-- The filter `𝓝[<] ∞` of left neighbourhoods of `∞` in `ℝ≥0∞` is the image under `ENNReal.ofReal`
of the filter `atTop` on `ℝ`. -/
theorem map_ofReal_atTop : map ENNReal.ofReal atTop = 𝓝[<] ∞ := by
  refine le_antisymm (tendsto_nhdsWithin_iff.2
    ⟨tendsto_ofReal_atTop, .of_forall fun _ ↦ ofReal_lt_top⟩) fun s hs ↦ ?_
  obtain ⟨a, ha⟩ := mem_atTop_sets.1 (mem_map.1 hs)
  filter_upwards [Ioo_mem_nhdsLT (ofReal_lt_top (r := a))] with y hy
  simpa [ofReal_toReal hy.2.ne] using
    ha y.toReal ((ofReal_le_iff_le_toReal hy.2.ne).1 hy.1.le)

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
