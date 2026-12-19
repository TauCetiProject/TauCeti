/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Support

/-!
# Compact support of a bilinear map applied pointwise

A continuous bilinear map `L` applied pointwise to two functions, `x ↦ L (f x) (g x)`, vanishes
wherever `f` does, so it is compactly supported as soon as `f` is, whatever `g` is.

## Main results

* `HasCompactSupport.clm_apply_apply_right`: `x ↦ L (f x) (g x)` is compactly supported when `f`
  is.
-/

public section

/-- A continuous bilinear map applied pointwise, `x ↦ L (f x) (g x)`, is compactly supported when
its first factor `f` is. -/
theorem HasCompactSupport.clm_apply_apply_right {X 𝕜 M N P : Type*} [TopologicalSpace X]
    [NormedField 𝕜] [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [AddCommGroup N]
    [Module 𝕜 N] [TopologicalSpace N] [AddCommGroup P] [Module 𝕜 P] [TopologicalSpace P]
    [IsTopologicalAddGroup P] [ContinuousConstSMul 𝕜 P] {f : X → M} (hf : HasCompactSupport f)
    (L : M →L[𝕜] N →L[𝕜] P) (g : X → N) : HasCompactSupport fun x ↦ L (f x) (g x) :=
  hf.mono fun x hx hfx ↦ hx (by simp [hfx])
