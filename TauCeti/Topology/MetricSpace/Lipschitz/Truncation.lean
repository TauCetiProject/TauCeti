/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# Lipschitz truncations of a singular map

Let `f` be a map which is locally Lipschitz off a closed set `{u ≤ 0}`, with local Lipschitz
constants `σ(x)` that may blow up along it. A family of *Lipschitz truncations* of `f`
(`TauCeti.IsLipschitzTruncation`) consists of maps `fₘ`, `m > 0`, which agree with `f` on `{m ≤ u}`
and whose local Lipschitz constants are at most `σ`, uniformly in `m`. An example is the family of
truncations of the retraction of `ℝⁿ` onto the skeleton of a cubical grid, which is singular along
the dual skeleton.

## Main declarations

* `TauCeti.IsLipschitzTruncation`: the maps `fs m`, `m > 0`, are Lipschitz truncations of `f`.
* `TauCeti.IsLipschitzTruncation.mono`: `u` may be decreased and `σ` increased.
* `TauCeti.IsLipschitzTruncation.exists_mem_nhdsSet_lipschitzOnWith`: every truncation is Lipschitz
  on a neighbourhood of a given compact set.
-/

public section

open Set
open scoped Topology NNReal ENNReal

namespace TauCeti

/-- `fs` is a family of **Lipschitz truncations** of a map `f`, which is singular where `u ≤ 0`:
for every `m > 0` the map `fs m` agrees with `f` on `{m ≤ u}`, and near every `x` it has every
Lipschitz constant above some `r ≤ σ x`. The bound `σ` does not depend on `m`; it may be infinite.
-/
structure IsLipschitzTruncation {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (u : X → ℝ) (σ : X → ℝ≥0∞) (f : X → Y) (fs : ℝ → X → Y) : Prop where
  /-- The function measuring the distance to the singular set is continuous. -/
  continuous_u : Continuous u
  /-- The truncation at `m` agrees with the map where `m ≤ u`. -/
  eqOn : ∀ m > 0, EqOn (fs m) f {x | m ≤ u x}
  /-- The local Lipschitz constants are bounded by `σ`, uniformly in `m`. -/
  exists_lipschitzOnWith : ∀ m > 0, ∀ x, ∃ r : ℝ≥0, (r : ℝ≥0∞) ≤ σ x ∧
    ∀ L : ℝ≥0, r < L → ∃ V ∈ 𝓝 x, LipschitzOnWith L (fs m) V

/-- The function measuring the distance to the singular set may be decreased, and the bound for the
local Lipschitz constants may be increased. -/
theorem IsLipschitzTruncation.mono {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {u u' : X → ℝ} {σ σ' : X → ℝ≥0∞} {f : X → Y} {fs : ℝ → X → Y}
    (h : IsLipschitzTruncation u σ f fs) (hu' : Continuous u') (hu : u' ≤ u) (hσ : σ ≤ σ') :
    IsLipschitzTruncation u' σ' f fs where
  continuous_u := hu'
  eqOn m hm := (h.eqOn m hm).mono fun x hx ↦ le_trans hx (hu x)
  exists_lipschitzOnWith m hm x :=
    let ⟨r, hr, hL⟩ := h.exists_lipschitzOnWith m hm x
    ⟨r, hr.trans (hσ x), hL⟩

/-- The truncations are Lipschitz near a compact set. -/
theorem IsLipschitzTruncation.exists_mem_nhdsSet_lipschitzOnWith {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {u : X → ℝ} {σ : X → ℝ≥0∞} {f : X → Y}
    {fs : ℝ → X → Y} (h : IsLipschitzTruncation u σ f fs) {m : ℝ} (hm : 0 < m) {K : Set X}
    (hK : IsCompact K) : ∃ L : ℝ≥0, ∃ U ∈ 𝓝ˢ K, LipschitzOnWith L (fs m) U :=
  hK.exists_mem_nhdsSet_lipschitzOnWith fun x _ ↦
    let ⟨r, _, hr⟩ := h.exists_lipschitzOnWith m hm x
    ⟨r + 1, hr _ (lt_add_one r)⟩

end TauCeti
