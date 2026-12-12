/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Algebra.Ring.Basic
import TauCeti.Algebra.Ring.Idempotent.Pair

/-!
# Nearby idempotents are conjugate by units close to `1`

Let `R` be a topological ring whose units form an open subspace (`IsOpenUnits R`), such as the
square matrices over a topological field. If idempotents `e y` tend to an idempotent `e₀` along a
filter, then the intertwiners `u = TauCeti.intertwiner e₀ (e y)`, equal to
`e y * e₀ + (1 - e y) * (1 - e₀)`, satisfy `u * e₀ = e y * u` (`IsIdempotentElem.intertwiner_mul`)
and tend to `1`, so they are eventually units in any given neighbourhood of `1` in `Rˣ`. Hence
`e y` is eventually conjugate to `e₀` by a unit close to `1`.

This is the local step showing that a locus cut out by the value of an idempotent-valued map is a
slice for a conjugation action.

## Main results

* `IsIdempotentElem.eventually_exists_semiconjBy`: idempotents tending to an idempotent `e₀` are
  eventually conjugate to `e₀` by units in any given neighbourhood of `1`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Adelic/TraceFormula/CoprimeFactors.lean`, declarations
`New.eventually_exists_semiconjBy_of_isIdempotentElem` (stated there for matrices over a complete
normed field) and `New.isOpenEmbedding_coe_generalLinearGroup`; the latter is replaced here by the
class `IsOpenUnits`.
-/

public section

open Filter Topology

namespace IsIdempotentElem

variable {R Y : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R] [IsOpenUnits R]
  {l : Filter Y} {e : Y → R} {e₀ : R}

/-- Let idempotents `e y` tend to an idempotent `e₀` along a filter, and let `U` be a neighbourhood
of `1` in `Rˣ`. Then eventually `u * e₀ = e y * u` for some `u ∈ U`. -/
theorem eventually_exists_semiconjBy (he₀ : IsIdempotentElem e₀) (h_lim : Tendsto e l (𝓝 e₀))
    (he : ∀ᶠ y in l, IsIdempotentElem (e y)) {U : Set Rˣ} (hU : U ∈ 𝓝 1) :
    ∀ᶠ y in l, ∃ u ∈ U, SemiconjBy (u : R) e₀ (e y) := by
  -- The intertwiner of `e₀` and `e y` carries `e₀` to `e y` and tends to `1`.
  have h_tendsto : Tendsto (fun y ↦ TauCeti.intertwiner e₀ (e y)) l (𝓝 ((1 : Rˣ) : R)) := by
    rw [Units.val_one, ← he₀.intertwiner_self]
    simp only [TauCeti.intertwiner_def]
    exact (h_lim.mul_const e₀).add ((h_lim.const_sub 1).mul_const (1 - e₀))
  filter_upwards [he, h_tendsto.eventually
    (IsOpenUnits.isOpenEmbedding_unitsVal.image_mem_nhds.2 hU)] with y hy ⟨u, hu, hu_val⟩
  exact ⟨u, hu, hu_val ▸ he₀.intertwiner_mul hy⟩

end IsIdempotentElem
