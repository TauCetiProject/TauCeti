/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Topology.CompactOpen

/-!
# Homotopic maps induce homotopic maps of mapping spaces

A map `f : X → Y` induces the map `C(B, X) → C(B, Y)`, `k ↦ f ∘ k`, of mapping spaces with the
compact-open topology (`ContinuousMap.compLeftContinuousMap`). A homotopy `H` from `f` to
`g` induces the homotopy `(t, k) ↦ H (t, ·) ∘ k` between the maps induced by `f` and by `g`. Nothing
is assumed about the spaces: the homotopy is continuous because `(t, k) ↦ (b ↦ (t, k b))` is
continuous.

## Main definitions

* `ContinuousMap.Homotopy.compLeftContinuousMap`: the homotopy between postcomposition with `f` and
  postcomposition with `g` induced by a homotopy from `f` to `g`.

## Main results

* `ContinuousMap.Homotopic.compLeftContinuousMap`: postcomposition with homotopic maps gives
  homotopic maps of mapping spaces.
-/

public section

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}

/-- **Postcomposition with homotopic maps.** A homotopy `H` from `f` to `g` induces the homotopy
`(t, k) ↦ H (t, ·) ∘ k` between postcomposition with `f` and postcomposition with `g` on the mapping
space `C(B, X)`. -/
def Homotopy.compLeftContinuousMap (H : f.Homotopy g) (B : Type*) [TopologicalSpace B] :
    (f.compLeftContinuousMap B).Homotopy (g.compLeftContinuousMap B) where
  toFun p := H.toContinuousMap.comp ((const B p.1).prodMk p.2)
  continuous_toFun := (continuous_postcomp _).comp continuous_prodMk_const
  map_zero_left k := by ext; simp
  map_one_left k := by ext; simp

/-- At time `t`, the homotopy `H.compLeftContinuousMap B` sends `k` to `b ↦ H (t, k b)`. -/
@[simp]
theorem Homotopy.compLeftContinuousMap_apply_apply (H : f.Homotopy g) {B : Type*}
    [TopologicalSpace B] (t : unitInterval) (k : C(B, X)) (b : B) :
    H.compLeftContinuousMap B (t, k) b = H (t, k b) :=
  (rfl)

/-- Postcomposition with homotopic maps gives homotopic maps of mapping spaces. -/
theorem Homotopic.compLeftContinuousMap (h : f.Homotopic g) (B : Type*) [TopologicalSpace B] :
    (f.compLeftContinuousMap B).Homotopic (g.compLeftContinuousMap B) :=
  h.map fun H ↦ H.compLeftContinuousMap B

end ContinuousMap
