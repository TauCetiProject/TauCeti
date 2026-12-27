/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MappingSpace.Sphere.LoopFamily
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Detecting homotopy of based loop families on the circle

A family of based loops on a space `K` parametrized by `X` gives a map on `X × S¹`.
For a topological group this detects homotopy classes: even a free homotopy of the
circle maps can be translated back to a based one. This lets one compare differences
of lifts, which are based loop families, with free loops of classifiers.
-/

public section

open TauCeti unitInterval

variable {X K : Type*} [TopologicalSpace X] [TopologicalSpace K] {k : K}
  {α β : C(X, Path k k)}

/-- A homotopy through based loop families descends to a homotopy on `X × S¹`. -/
theorem ContinuousMap.Homotopic.loopFamilyCircleMap (h : α.Homotopic β) :
    (loopFamilyCircleMap (fun x ↦ α x) (Path.continuous_uncurry_iff.mpr α.continuous)).Homotopic
      (loopFamilyCircleMap (fun x ↦ β x) (Path.continuous_uncurry_iff.mpr β.continuous)) := by
  obtain ⟨H⟩ := h
  let F := TauCeti.loopFamilyCircleMap (fun p ↦ H p) (Path.continuous_uncurry_iff.mpr H.continuous)
  refine ⟨{ toFun p := F ((p.1, p.2.1), p.2.2)
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  all_goals
    rintro ⟨x, z⟩
    obtain ⟨t, rfl⟩ := circleLoop_surjective z
    simp [F]

/-- For loops in a topological group at any fixed basepoint, homotopy of the descended
circle maps is equivalent to homotopy through based loop families. -/
@[to_additive TauCeti.homotopic_loopFamilyCircleMap_iff_of_addGroup
  /-- For loops in an additive topological group at any fixed basepoint, homotopy of the
  descended circle maps is equivalent to homotopy through based loop families. -/]
theorem TauCeti.homotopic_loopFamilyCircleMap_iff [Group K] [IsTopologicalGroup K] :
    (loopFamilyCircleMap (fun x ↦ α x) (Path.continuous_uncurry_iff.mpr α.continuous)).Homotopic
      (loopFamilyCircleMap (fun x ↦ β x) (Path.continuous_uncurry_iff.mpr β.continuous)) ↔
      α.Homotopic β := by
  refine ⟨?_, fun h ↦ h.loopFamilyCircleMap⟩
  rintro ⟨H⟩
  -- At each stage multiply by the inverse of the value on the seam and translate back to k.
  let F (p : I × X) (t : I) := H (p.1, p.2, circleLoop (fun _ ↦ t))
  have he : circleLoop (fun _ ↦ 1) = circleLoop (fun _ ↦ 0) := by
    rw [(circleLoop_eq_east_iff _).mpr (by simp [Cube.boundary_fin_one_iff]),
      (circleLoop_eq_east_iff _).mpr (by simp [Cube.boundary_fin_one_iff])]
  refine ⟨{ toFun p := {
              toFun t := F p t * (F p 0)⁻¹ * k
              continuous_toFun := by unfold F; fun_prop
              source' := by simp
              target' := by simp [F, he] }
            continuous_toFun := Path.continuous_uncurry_iff.mp ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · simp only [Function.HasUncurry.uncurry, Path.coe_mk', ContinuousMap.coe_mk, F]
    fun_prop
  all_goals
    intro x
    ext t
    simp [F, Path.coe_mk']
