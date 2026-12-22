/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Constancy on a set under precomposition with a homeomorphism

A homeomorphism `e : W ≃ₜ X` carrying `T` onto `S` identifies the continuous maps on `X` that are
constant on `S` with those on `W` that are constant on `T`, by precomposition. This transports
boundary conditions on maps, for instance when comparing homotopy classes relative to
corresponding subspaces.
-/

public section

variable {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  {S : Set X} {T : Set W}

/-- If a homeomorphism carries `T` onto `S`, then a map is constant on `S` exactly when its
precomposition with the homeomorphism is constant on `T`, with the same value. -/
theorem Homeomorph.eqOn_const_iff_comp (e : W ≃ₜ X) (hTS : e '' T = S) (f : C(X, Y)) (y : Y) :
    Set.EqOn f (fun _ ↦ y) S ↔ Set.EqOn (f.comp e.toContinuousMap) (fun _ ↦ y) T := by
  rw [← hTS, ← Set.eqOn_comp_right_iff]
  simp only [ContinuousMap.coe_comp, Homeomorph.coe_toContinuousMap, Function.comp_def]
