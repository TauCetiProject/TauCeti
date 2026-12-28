/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.ZMultiples

/-!
# Displacement of paths in a real circle

The displacement is the signed difference of the endpoints of any real lift. For fixed
endpoints, it classifies paths up to homotopy relative to the endpoints. This keeps track
of full turns even for paths whose endpoints are distinct. The construction uses
`IsCoveringMap.liftPath` to lift the path after translating its starting point to zero.
-/

public section

open unitInterval

namespace Path

open AddCircle

variable {p : ℝ} {x y : AddCircle p}

private noncomputable def displacementLift (γ : Path x y) : C(I, ℝ) :=
  (isCoveringMap_coe p).liftPath ⟨fun t ↦ γ t - x, by fun_prop⟩ 0 (by simp)

private theorem displacementLift_zero (γ : Path x y) : displacementLift γ 0 = 0 :=
  IsCoveringMap.liftPath_zero ..

private theorem coe_displacementLift (γ : Path x y) (t : I) :
    (displacementLift γ t : AddCircle p) = γ t - x :=
  congrFun (IsCoveringMap.liftPath_lifts ..) t

/-- The signed endpoint displacement of a path in a real circle, measured in the covering line. -/
noncomputable def addCircleDisplacement (γ : Path x y) : ℝ :=
  displacementLift γ 1

/-- Subtracting the initial value from the final value of any real lift computes displacement. -/
theorem addCircleDisplacement_eq_sub (γ : Path x y) (u : C(I, ℝ))
    (hu : ∀ t, (u t : AddCircle p) = γ t) : addCircleDisplacement γ = u 1 - u 0 := by
  let v : C(I, ℝ) := ⟨fun t ↦ u t - u 0, by fun_prop⟩
  have heq : v = displacementLift γ := by
    refine ((isCoveringMap_coe p).eq_liftPath_iff' _).mpr ⟨?_, sub_self _⟩
    funext t
    simp [v, hu]
  exact (DFunLike.congr_fun heq 1).symm

/-- Displacement projects to the difference between the two endpoints. -/
@[simp] theorem coe_addCircleDisplacement (γ : Path x y) :
    (addCircleDisplacement γ : AddCircle p) = y - x := by
  rw [addCircleDisplacement, coe_displacementLift, γ.target]

/-- Each real representative of the endpoint difference is realized by a path. -/
theorem exists_addCircleDisplacement_eq {d : ℝ} (hd : (d : AddCircle p) = y - x) :
    ∃ γ : Path x y, addCircleDisplacement γ = d := by
  let u : C(I, ℝ) := ⟨fun t ↦ (t : ℝ) * d, by fun_prop⟩
  let γ : Path x y :=
    ⟨⟨fun t ↦ (u t : AddCircle p) + x, by fun_prop⟩, by simp [u], by simp [u, hd]⟩
  obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective x
  let v : C(I, ℝ) := ⟨fun t ↦ u t + x₀, by fun_prop⟩
  have hv (t : I) : (v t : AddCircle p) = γ t := by
    simpa [v, γ] using congrArg (fun z : AddCircle p ↦ (u t : AddCircle p) + z) hx₀
  refine ⟨γ, ?_⟩
  rw [addCircleDisplacement_eq_sub γ v hv]
  simp [v, u]

/-- At fixed endpoints, displacement is a complete invariant of path homotopy. -/
theorem addCircleDisplacement_eq_iff_homotopic (γ δ : Path x y) :
    addCircleDisplacement γ = addCircleDisplacement δ ↔ γ.Homotopic δ := by
  constructor
  · intro h
    let u : Path (0 : ℝ) (addCircleDisplacement γ) :=
      ⟨displacementLift γ, displacementLift_zero γ, rfl⟩
    let v : Path (0 : ℝ) (addCircleDisplacement γ) :=
      ⟨displacementLift δ, displacementLift_zero δ, h.symm⟩
    let project : C(ℝ, AddCircle p) := ⟨fun a ↦ (a : AddCircle p) + x, by fun_prop⟩
    have hu : (u.map project.continuous).toContinuousMap = γ.toContinuousMap := by
      ext t
      exact add_eq_of_eq_sub (coe_displacementLift γ t)
    have hv : (v.map project.continuous).toContinuousMap = δ.toContinuousMap := by
      ext t
      exact add_eq_of_eq_sub (coe_displacementLift δ t)
    rw [Path.Homotopic, Path.Homotopy, ← hu, ← hv]
    exact (SimplyConnectedSpace.paths_homotopic u v).map project
  · intro h
    let translate : C(AddCircle p, AddCircle p) := ⟨fun a ↦ a - x, by fun_prop⟩
    exact (isCoveringMap_coe p).liftPath_apply_one_eq_of_homotopicRel (h.map translate) 0
      (by simp [translate]) (by simp [translate])

end Path
