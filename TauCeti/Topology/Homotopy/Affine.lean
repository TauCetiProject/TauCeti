/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Homotopy.Affine
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Affine homotopy into a convex subset

This file lifts Mathlib's `ContinuousMap.Homotopy.affine` to continuous maps taking values in a
convex subset `s` of a real topological vector space (`ContinuousMap.Homotopy.affineOfConvex`).
Every straight-line segment between points of `s` remains in `s`, so the affine homotopy takes
values in `s` and fixes every point where the two maps agree.

Into a normed space, the straight-line homotopy from `f` to `g` stays within `‖f x - g x‖` of
`g x` (`ContinuousMap.Homotopy.dist_affine_apply_right_le`). So it never takes the value `0` at a
point `x` where `f x` is closer to `g x` than `0` is
(`ContinuousMap.Homotopy.affine_apply_ne_zero_of_norm_sub_lt`): this is the homotopy behind
Rouché's principle.

A map `g` continuous on a set containing the segments from `V z` to `u z` carries the
straight-line homotopy to a homotopy from `g ∘ V` to `g ∘ u`
(`ContinuousOn.exists_homotopy_forall_apply_eq`), for instance for `g` the inverse of a chart.

## Main declarations

* `ContinuousMap.Homotopy.affineOfConvex`: straight-line homotopy between two continuous maps into
  a convex set.
* `ContinuousMap.Homotopy.coe_affineOfConvex`: ambient formula for `affineOfConvex`.
* `ContinuousMap.Homotopy.affineOfConvex_eq_of_eq`: `affineOfConvex` is stationary where the two
  maps agree.
* `ContinuousMap.Homotopy.locallyLipschitz_affineOfConvex`: the convex straight-line homotopy
  of locally Lipschitz maps is locally Lipschitz into a normed space.
* `ContinuousMap.Homotopy.affine_apply_ne_zero_of_norm_sub_lt`: the straight-line homotopy avoids
  `0` where `‖f x - g x‖ < ‖g x‖`.
* `ContinuousOn.exists_homotopy_forall_apply_eq`: the straight-line homotopy composed with a map
  continuous on a set containing the segments.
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

/-- **The straight-line homotopy through a parametrization.** Let `g` be continuous on a set `U`
that contains the segments from `V z` to `u z`. Then `(t, z) ↦ g (V z + t (u z - V z))` is a
homotopy from `g ∘ V` to `g ∘ u`. For `g` the inverse of an extended chart of a manifold, this is
the homotopy along segments in the chart between two maps close to each other. -/
theorem _root_.ContinuousOn.exists_homotopy_forall_apply_eq {M : Type*} [TopologicalSpace M]
    {g : E → M} {U : Set E} (hg : ContinuousOn g U) {V u : X → E} (hV : Continuous V)
    (hu : Continuous u) (hseg : ∀ z, ∀ t ∈ Set.Icc (0 : ℝ) 1, V z + t • (u z - V z) ∈ U)
    {φ ψ : C(X, M)} (hφ : ∀ z, φ z = g (V z)) (hψ : ∀ z, ψ z = g (u z)) :
    ∃ F : φ.Homotopy ψ, ∀ p : I × X, F p = g (V p.2 + (p.1 : ℝ) • (u p.2 - V p.2)) :=
  ⟨{ toFun := fun p ↦ g (V p.2 + (p.1 : ℝ) • (u p.2 - V p.2))
     continuous_toFun := hg.comp_continuous (by fun_prop) fun p ↦ hseg p.2 p.1 p.1.property
     map_zero_left := fun z ↦ by simp [hφ]
     map_one_left := fun z ↦ by simp [hψ] }, fun _ ↦ rfl⟩

section NormedSpace

variable {Z F : Type*} [PseudoEMetricSpace Z] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The straight-line homotopy from `f` to `g` stays within `dist (f x) (g x)` of `g x`. -/
theorem dist_affine_apply_right_le (f g : C(X, F)) (p : I × X) :
    dist (affine f g p) (g p.2) ≤ dist (f p.2) (g p.2) := by
  rw [affine_apply, dist_lineMap_right]
  refine mul_le_of_le_one_left dist_nonneg ?_
  rw [Real.norm_of_nonneg (sub_nonneg.2 p.1.property.2)]
  linarith [p.1.property.1]

/-- **The straight-line homotopy avoids the origin where `f` is close to `g`.** If
`‖f x - g x‖ < ‖g x‖`, the straight-line homotopy from `f` to `g` does not vanish at `x` at any
time. -/
theorem affine_apply_ne_zero_of_norm_sub_lt {f g : C(X, F)} {p : I × X}
    (h : ‖f p.2 - g p.2‖ < ‖g p.2‖) : affine f g p ≠ 0 := by
  intro h0
  have := dist_affine_apply_right_le f g p
  rw [h0, dist_zero_left, dist_eq_norm] at this
  exact this.not_gt h

/-- The straight-line homotopy of locally Lipschitz maps to a normed space is locally Lipschitz. -/
theorem locallyLipschitz_affine {f g : C(Z, F)}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (affine f g) := by
  have ht : LocallyLipschitz (fun p : I × Z ↦ (p.1 : ℝ)) :=
    isometry_subtypeVal.lipschitzWith.locallyLipschitz.comp LipschitzWith.prod_fst.locallyLipschitz
  have hx : LocallyLipschitz (Prod.snd : I × Z → Z) := LipschitzWith.prod_snd.locallyLipschitz
  have hf' := hf.comp hx
  have hg' := hg.comp hx
  have hm : ContDiff ℝ 1
      (fun p : F × F × ℝ ↦ AffineMap.lineMap p.1 p.2.1 p.2.2) :=
    AffineMap.contDiff_lineMap_uncurry
  have heq : (affine f g : I × Z → F) =
      (fun p : F × F × ℝ ↦ AffineMap.lineMap p.1 p.2.1 p.2.2) ∘
        (fun p : I × Z ↦ (f p.2, g p.2, (p.1 : ℝ))) :=
    funext (affine_apply f g)
  rw [heq]
  exact hm.locallyLipschitz.comp (hf'.prodMk (hg'.prodMk ht))

/-- The straight-line homotopy between two locally Lipschitz maps into a convex subset of a normed
space is locally Lipschitz. The local constants need not be those of the two maps. -/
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
  refine ⟨K, t, ht, lipschitzOnWith_iff_restrict.2 ?_⟩
  exact (isometry_subtypeVal.lipschitzWith_iff K).1 hK.to_restrict

end NormedSpace

end ContinuousMap.Homotopy
