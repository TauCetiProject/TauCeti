/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Homotopy.Affine
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Affine homotopy into a convex subset

This file lifts Mathlib's `ContinuousMap.Homotopy.affine` to continuous maps taking values in a
convex subset `s` of a real topological vector space (`ContinuousMap.Homotopy.affineOfConvex`).
Every straight-line segment between points of `s` remains in `s`, so the affine homotopy takes
values in `s` and fixes every point where the two maps agree.

## Main declarations

* `ContinuousMap.Homotopy.affineOfConvex`: straight-line homotopy between two continuous maps into
  a convex set.
* `ContinuousMap.Homotopy.coe_affineOfConvex`: ambient formula for `affineOfConvex`.
* `ContinuousMap.Homotopy.affineOfConvex_eq_of_eq`: `affineOfConvex` is stationary where the two
  maps agree.
* `ContinuousMap.Homotopy.locallyLipschitz_affineOfConvex`: the convex straight-line homotopy
  of locally Lipschitz maps is locally Lipschitz into a normed space.
-/

public section

open scoped unitInterval

namespace ContinuousMap.Homotopy

variable {X E : Type*} [TopologicalSpace X]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module ℝ E] [ContinuousSMul ℝ E]

private theorem affine_mem_of_convex {s : Set E} (hs : Convex ℝ s) (f g : C(X, s))
    (p : I × X) :
    affine ((ContinuousMap.subtypeVal s).comp f)
      ((ContinuousMap.subtypeVal s).comp g) p ∈ s := by
  rw [affine_apply, ← Path.segment_apply]
  exact hs.segment_subset (f p.2).property (g p.2).property
    (Path.range_segment (f p.2 : E) (g p.2 : E) ▸ Set.mem_range_self p.1)

/-- The straight-line homotopy between two continuous maps into a convex subset `s` of a real
topological vector space. -/
def affineOfConvex {s : Set E} (hs : Convex ℝ s) (f g : C(X, s)) : f.Homotopy g where
  toFun p := ⟨affine ((ContinuousMap.subtypeVal s).comp f)
    ((ContinuousMap.subtypeVal s).comp g) p,
    affine_mem_of_convex hs f g p⟩
  continuous_toFun :=
    (affine ((ContinuousMap.subtypeVal s).comp f)
      ((ContinuousMap.subtypeVal s).comp g)).continuous.subtype_mk _
  map_zero_left x := Subtype.ext
    ((affine ((ContinuousMap.subtypeVal s).comp f)
      ((ContinuousMap.subtypeVal s).comp g)).apply_zero x)
  map_one_left x := Subtype.ext
    ((affine ((ContinuousMap.subtypeVal s).comp f)
      ((ContinuousMap.subtypeVal s).comp g)).apply_one x)

/-- Pointwise ambient value of `ContinuousMap.Homotopy.affineOfConvex`. -/
@[simp]
theorem coe_affineOfConvex {s : Set E} (hs : Convex ℝ s) (f g : C(X, s)) (p : I × X) :
    (affineOfConvex hs f g p : E) = AffineMap.lineMap (f p.2 : E) (g p.2 : E) (p.1 : ℝ) :=
  affine_apply _ _ p

/-- If two maps into a convex set agree at `x`, their straight-line homotopy fixes `f x` at all
times. -/
theorem affineOfConvex_eq_of_eq {s : Set E} (hs : Convex ℝ s) {f g : C(X, s)}
    (t : I) {x : X} (hx : f x = g x) :
    affineOfConvex hs f g (t, x) = f x := by
  ext
  simp [hx]

section NormedSpace

variable {Z F : Type*} [PseudoEMetricSpace Z] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The straight-line homotopy of locally Lipschitz maps to a normed space is locally Lipschitz. -/
theorem locallyLipschitz_affine {f g : C(Z, F)}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (affine f g) := by
  let m (p : ℝ × (F × F)) := (1 - p.1) • p.2.1 + p.1 • p.2.2
  have hm : ContDiff ℝ 1 m := by
    dsimp [m]
    fun_prop
  have ht : LocallyLipschitz (fun p : I × Z ↦ (p.1 : ℝ)) :=
    isometry_subtypeVal.lipschitzWith.locallyLipschitz.comp LipschitzWith.prod_fst.locallyLipschitz
  have hfg : LocallyLipschitz (fun p : I × Z ↦ (f p.2, g p.2)) :=
    (hf.comp LipschitzWith.prod_snd.locallyLipschitz).prodMk
      (hg.comp LipschitzWith.prod_snd.locallyLipschitz)
  have heq : (affine f g : I × Z → F) =
      m ∘ (fun p : I × Z ↦ ((p.1 : ℝ), f p.2, g p.2)) := by
    funext p
    simp only [affine_apply, AffineMap.lineMap_apply_module, Function.comp_apply, m]
  rw [heq]
  exact hm.locallyLipschitz.comp (ht.prodMk hfg)

/-- The straight-line homotopy preserves local Lipschitz bounds in a convex subtype. -/
theorem locallyLipschitz_affineOfConvex {s : Set F} (hs : Convex ℝ s)
    {f g : C(Z, s)} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (affineOfConvex hs f g) := by
  have hval : LocallyLipschitz ((↑) : s → F) :=
    isometry_subtypeVal.lipschitzWith.locallyLipschitz
  have h := locallyLipschitz_affine
    (f := (ContinuousMap.subtypeVal s).comp f) (g := (ContinuousMap.subtypeVal s).comp g)
    (hval.comp hf) (hval.comp hg)
  have heq : (fun p : I × Z ↦ (affineOfConvex hs f g p : F)) =
      affine ((ContinuousMap.subtypeVal s).comp f) ((ContinuousMap.subtypeVal s).comp g) := by
    funext p
    simp only [coe_affineOfConvex, affine_apply, ContinuousMap.comp_apply,
      ContinuousMap.subtypeVal_apply]
  rw [← heq] at h
  intro p
  obtain ⟨K, t, ht, hK⟩ := h p
  exact ⟨K, t, ht, fun x hx y hy ↦ hK hx hy⟩

end NormedSpace

end ContinuousMap.Homotopy
