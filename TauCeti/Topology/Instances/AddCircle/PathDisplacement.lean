/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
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

private def displacementTranslate (x : AddCircle p) : C(AddCircle p, AddCircle p) :=
  ⟨fun a ↦ a - x, by fun_prop⟩

private noncomputable def displacementLift (γ : Path x y) : C(I, ℝ) :=
  (isCoveringMap_coe p).liftPath (γ.map (displacementTranslate x).continuous).toContinuousMap
    0 (by simp [displacementTranslate])

private theorem displacementLift_zero (γ : Path x y) : displacementLift γ 0 = 0 :=
  IsCoveringMap.liftPath_zero ..

private theorem coe_displacementLift (γ : Path x y) (t : I) :
    (displacementLift γ t : AddCircle p) = γ t - x := by
  calc
    (displacementLift γ t : AddCircle p) =
        (γ.map (displacementTranslate x).continuous).toContinuousMap t := by
      rw [displacementLift]
      exact congrFun (IsCoveringMap.liftPath_lifts ..) t
    _ = γ t - x := by
      rw [Path.coe_toContinuousMap, Path.map_coe, Function.comp_apply,
        displacementTranslate, ContinuousMap.coe_mk]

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
    rw [Path.coe_toContinuousMap, Path.map_coe, Function.comp_apply]
    simp [v, hu, displacementTranslate]
  exact (DFunLike.congr_fun heq 1).symm

/-- Displacement projects to the difference between the two endpoints. -/
@[simp] theorem coe_addCircleDisplacement (γ : Path x y) :
    (addCircleDisplacement γ : AddCircle p) = y - x := by
  rw [addCircleDisplacement, coe_displacementLift, γ.target]

/-- Each real representative of the endpoint difference is realized by a path. -/
theorem exists_addCircleDisplacement_eq {d : ℝ} (hd : (d : AddCircle p) = y - x) :
    ∃ γ : Path x y, addCircleDisplacement γ = d := by
  obtain ⟨x₀, hx₀ : (x₀ : AddCircle p) = x⟩ := QuotientAddGroup.mk_surjective x
  have hy : ((d + x₀ : ℝ) : AddCircle p) = y := by
    rw [AddCircle.coe_add, hx₀, hd, sub_add_cancel]
  let v := Path.segment x₀ (d + x₀)
  let γ := (v.map (QuotientAddGroup.continuous_mk (N := AddSubgroup.zmultiples p))).cast
    hx₀.symm hy.symm
  refine ⟨γ, ?_⟩
  rw [addCircleDisplacement_eq_sub γ v.toContinuousMap]
  · simp
  · intro t
    dsimp only [γ]
    rw [Path.coe_toContinuousMap, Path.cast_coe, Path.map_coe, Function.comp_apply]

private def displacementProject (x : AddCircle p) : C(ℝ, AddCircle p) :=
  ⟨fun a ↦ (a : AddCircle p) + x, by fun_prop⟩

private theorem exists_displacementLift_path (γ : Path x y) {d : ℝ}
    (hd : addCircleDisplacement γ = d) :
    ∃ (u : Path (0 : ℝ) d) (h₀ : x = displacementProject x 0)
      (h₁ : y = displacementProject x d),
      (u.map (displacementProject x).continuous).cast h₀ h₁ = γ := by
  have htarget : displacementLift γ 1 = d := by
    simpa only [addCircleDisplacement] using hd
  refine ⟨⟨displacementLift γ, displacementLift_zero γ, htarget⟩, ?_, ?_, ?_⟩
  · simp [displacementProject]
  · simp [displacementProject, ← hd]
  · ext t
    rw [Path.cast_coe, Path.map_coe, Function.comp_apply, displacementProject,
      ContinuousMap.coe_mk, Path.coe_mk', coe_displacementLift, sub_add_cancel]

/-- At fixed endpoints, displacement is a complete invariant of path homotopy. -/
theorem addCircleDisplacement_eq_iff_homotopic (γ δ : Path x y) :
    addCircleDisplacement γ = addCircleDisplacement δ ↔ γ.Homotopic δ := by
  constructor
  · intro h
    obtain ⟨u, h₀, h₁, hu⟩ := exists_displacementLift_path γ rfl
    obtain ⟨v, _, _, hv⟩ := exists_displacementLift_path δ h.symm
    rw [← hu, ← hv]
    exact ((SimplyConnectedSpace.paths_homotopic u v).map (displacementProject x)).pathCast h₀ h₁
  · intro h
    have hrel : (γ.map (displacementTranslate x).continuous).toContinuousMap.HomotopicRel
        (δ.map (displacementTranslate x).continuous).toContinuousMap {0, 1} := by
      -- A path homotopy is a homotopy of the underlying continuous maps relative to {0, 1}.
      obtain ⟨H⟩ := h.map (displacementTranslate x)
      exact ⟨H⟩
    simp only [addCircleDisplacement, displacementLift]
    exact (isCoveringMap_coe p).liftPath_apply_one_eq_of_homotopicRel hrel 0
      (by simp [displacementTranslate]) (by simp [displacementTranslate])

/-- The displacement of a constant path is zero. -/
@[simp] theorem addCircleDisplacement_refl (x : AddCircle p) :
    (Path.refl x).addCircleDisplacement = 0 := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective x
  rw [addCircleDisplacement_eq_sub _ (.const I a) (fun _ ↦ ha)]
  simp

/-- Displacements add under path concatenation. -/
@[simp] theorem addCircleDisplacement_trans {z : AddCircle p} (γ : Path x y) (δ : Path y z) :
    (γ.trans δ).addCircleDisplacement = γ.addCircleDisplacement + δ.addCircleDisplacement := by
  obtain ⟨a, ha : (a : AddCircle p) = x⟩ := QuotientAddGroup.mk_surjective x
  let cov := isCoveringMap_coe p
  let u := cov.liftPath γ.toContinuousMap a (γ.source.trans ha.symm)
  have hu (t : I) : (u t : AddCircle p) = γ t := congrFun (cov.liftPath_lifts ..) t
  let v := cov.liftPath δ.toContinuousMap (u 1) (δ.source.trans (γ.target ▸ hu 1).symm)
  have hv (t : I) : (v t : AddCircle p) = δ t := congrFun (cov.liftPath_lifts ..) t
  let w := cov.liftPath (γ.trans δ).toContinuousMap a ((γ.trans δ).source.trans ha.symm)
  have hw (t : I) : (w t : AddCircle p) = (γ.trans δ) t := congrFun (cov.liftPath_lifts ..) t
  have hw₁ : w 1 = v 1 := by
    simpa using DFunLike.congr_fun (cov.liftPath_trans ha.symm γ δ) 1
  rw [addCircleDisplacement_eq_sub _ w hw, addCircleDisplacement_eq_sub γ u hu,
    addCircleDisplacement_eq_sub δ v hv, hw₁,
    show w 0 = a from cov.liftPath_zero .., show u 0 = a from cov.liftPath_zero ..,
    show v 0 = u 1 from cov.liftPath_zero ..]
  ring

/-- Reversing a path negates its displacement. -/
@[simp] theorem addCircleDisplacement_symm (γ : Path x y) :
    γ.symm.addCircleDisplacement = -γ.addCircleDisplacement := by
  have h := (addCircleDisplacement_eq_iff_homotopic _ _).mpr (Homotopic.trans_symm γ)
  simpa only [addCircleDisplacement_trans, addCircleDisplacement_refl, add_eq_zero_iff_eq_neg']
    using h

end Path
