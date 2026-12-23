/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Constancy on a set under precomposition with a continuous map

If a continuous map `e : W → X` carries `T` onto `S`, then a continuous map on `X` is constant on
`S` exactly when its precomposition with `e` is constant on `T`. This transports boundary
conditions on maps, for instance when comparing homotopy classes relative to corresponding
subspaces along a homeomorphism.
-/

public section

variable {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  {S : Set X} {T : Set W}

/-- If a continuous map `e` carries `T` onto `S`, then a map is constant on `S` exactly when its
precomposition with `e` is constant on `T`, with the same value. -/
theorem ContinuousMap.eqOn_const_iff_comp (e : C(W, X)) (hTS : e '' T = S) (f : C(X, Y)) (y : Y) :
    Set.EqOn f (fun _ ↦ y) S ↔ Set.EqOn (f.comp e) (fun _ ↦ y) T := by
  rw [← hTS, ← Set.eqOn_comp_right_iff]
  simp only [ContinuousMap.coe_comp, Function.comp_def]
