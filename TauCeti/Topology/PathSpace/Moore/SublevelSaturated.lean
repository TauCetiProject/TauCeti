/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Connected.SublevelSaturated
public import TauCeti.Topology.PathSpace.Moore

/-!
# Moore paths in a set saturated for the sublevels of a function

The points of a Moore path `γ` all lie in a subset `W` when `W` is saturated for the sublevels of a
function `f` (`TauCeti.IsSublevelSaturated`), `γ` starts in `W`, and `f` is at most `f γ.source`
along `γ`. In Morse theory this keeps the Moore paths of descending trajectories inside a sublevel,
or inside a union of path components of one.

## Main results

* `TauCeti.MoorePath.apply_mem_of_isSublevelSaturated`: a Moore path which does not rise above its
  source stays in every saturated set containing its source.
-/

public section

open scoped NNReal

namespace TauCeti

namespace MoorePath

variable {X : Type*} [TopologicalSpace X] {W : Set X}

/-- **A Moore path which does not rise above its source stays in every saturated set containing
its source**: if `f` is at most `f γ.source` along `γ`, and `W` is saturated for the sublevels of
`f`, then `γ` stays in `W` once it starts there. -/
theorem apply_mem_of_isSublevelSaturated {α : Type*} [Preorder α] {f : X → α}
    (hW : IsSublevelSaturated f W) {γ : MoorePath X} (hγ : γ.source ∈ W)
    (hf : ∀ t, f (γ t) ≤ f γ.source) (t : ℝ≥0) : γ t ∈ W :=
  hW.mem_of_joinedIn hγ (γ.joinedIn_source_apply hf t)

end MoorePath

end TauCeti
