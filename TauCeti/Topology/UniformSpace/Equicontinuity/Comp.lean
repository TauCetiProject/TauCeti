/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# Equicontinuous families composed on the right with a continuous map

Composing every member of a family on the right with one map `g : X → Y` keeps equicontinuity:
if the family is equicontinuous at `g x` and `g` is continuous at `x`, the composed family is
equicontinuous at `x` (`EquicontinuousAt.comp_continuousAt`), and an equicontinuous family composed
with a continuous map is equicontinuous (`Equicontinuous.comp_continuous`). Mathlib's
`Equicontinuous.comp` reindexes the family instead.
-/

public section

open Filter Topology

variable {ι X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y] [UniformSpace α]

/-- If a family `F` is equicontinuous at `g x` and `g` is continuous at `x`, then the family of
compositions `F i ∘ g` is equicontinuous at `x`. -/
theorem EquicontinuousAt.comp_continuousAt {F : ι → Y → α} {g : X → Y} {x : X}
    (hF : EquicontinuousAt F (g x)) (hg : ContinuousAt g x) :
    EquicontinuousAt (fun i ↦ F i ∘ g) x :=
  fun U hU ↦ hg.eventually (hF U hU)

/-- An equicontinuous family composed on the right with a continuous map is equicontinuous. -/
theorem Equicontinuous.comp_continuous {F : ι → Y → α} (hF : Equicontinuous F) {g : X → Y}
    (hg : Continuous g) : Equicontinuous fun i ↦ F i ∘ g :=
  fun x ↦ (hF (g x)).comp_continuousAt hg.continuousAt
