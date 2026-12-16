/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Instances.AddCircle.Coe

/-!
# Paths of constant loops

A jointly continuous map on `Y × 𝕜`, `p`-periodic in the second variable, is a continuous path
`Y → C(AddCircle p, Z)` of loops (`AddCircle.liftCurry`). When the map does not depend on the
second variable, `(y, x) ↦ h y`, every loop of the path is constant: the loop at `y` is the
constant loop `ContinuousMap.const'` at `h y` (`AddCircle.liftCurry_comp_fst`), and so the path
converges to the constant loop at `z` wherever `h` converges to `z`
(`AddCircle.tendsto_liftCurry_comp_fst`). These are the loops of a cylinder `(s, t) ↦ γ(s)` that
does not depend on `t`, such as a time-independent Floer cylinder.

## Main results

* `AddCircle.liftCurry_comp_fst`: the loop at `y` of the path of loops of `(y, x) ↦ h y` is the
  constant loop at `h y`.
* `AddCircle.tendsto_liftCurry_comp_fst`: it tends to the constant loop at `z` where `h` tends to
  `z`.
-/

public section

open Filter Topology

namespace AddCircle

variable {𝕜 : Type*} [AddCommGroup 𝕜] [TopologicalSpace 𝕜] [SeparatelyContinuousAdd 𝕜] {p : 𝕜}
  {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {h : Y → Z}

/-- **A family not depending on the circle variable is a path of constant loops.** The loop at `y`
of the path of loops `liftCurry` of `(y, x) ↦ h y` is the constant loop `ContinuousMap.const'` at
`h y`. -/
theorem liftCurry_comp_fst (hg : Continuous fun z : Y × 𝕜 ↦ h z.1)
    (hper : ∀ y x, h (y, x + p).1 = h (y, x).1) (y : Y) :
    liftCurry (fun z : Y × 𝕜 ↦ h z.1) hg hper y = ContinuousMap.const' (h y) := by
  ext x
  induction x using QuotientAddGroup.induction_on
  simp

/-- If `h` tends to `z` along a filter, the path of constant loops of `(y, x) ↦ h y` tends to the
constant loop at `z`. -/
theorem tendsto_liftCurry_comp_fst (hg : Continuous fun z : Y × 𝕜 ↦ h z.1)
    (hper : ∀ y x, h (y, x + p).1 = h (y, x).1) {l : Filter Y} {z : Z} (hz : Tendsto h l (𝓝 z)) :
    Tendsto (liftCurry (fun z : Y × 𝕜 ↦ h z.1) hg hper) l (𝓝 (ContinuousMap.const' z)) := by
  rw [funext (liftCurry_comp_fst hg hper)]
  exact (ContinuousMap.const'.continuous.tendsto z).comp hz

end AddCircle
