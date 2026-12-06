/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PL.Map
public import Mathlib.Analysis.Calculus.FDeriv.Affine
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Metrizable.Basic

/-!
# Hausdorff dimension of piecewise-linear images

A finite piecewise-affine map does not increase Hausdorff dimension on its actual carrier,
which need not be convex. The same holds for a locally PL map on any real normed domain.
A carrier with finite Hausdorff dimension is separable, so its actual local affine
decompositions admit a countable subcover. Infinite Hausdorff dimension gives a trivial bound.
No compactness, second countability, finite ambient dimension or global Lipschitz bound is needed.
-/

public section

open Set Filter Topology
open MeasureTheory.Measure

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}

/-- A finite piecewise-affine map does not increase the dimension of its actual carrier,
even when that carrier is nonconvex. -/
theorem IsPiecewiseAffineOn.dimH_image_le (hf : IsPiecewiseAffineOn f s) :
    dimH (f '' s) ≤ dimH s := by
  obtain ⟨n, C, A, _, hcover, heq⟩ := isPiecewiseAffineOn_iff.mp hf
  have hsub : f '' s ⊆ ⋃ i, (A i) '' (s ∩ C i) := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨i, x, ⟨hx, hxi⟩, (heq i ⟨hx, hxi⟩).symm⟩
  calc
    dimH (f '' s) ≤ dimH (⋃ i, (A i) '' (s ∩ C i)) := dimH_mono hsub
    _ = ⨆ i, dimH ((A i) '' (s ∩ C i)) := dimH_iUnion _
    _ ≤ dimH s := iSup_le fun i =>
      (A i).differentiableOn.dimH_image_le.trans (dimH_mono inter_subset_left)

/-- A locally PL map does not increase Hausdorff dimension on its actual carrier.
Neither compactness, convexity nor second countability of the ambient spaces is required. -/
theorem IsPLOn.dimH_image_le (hf : IsPLOn f s) :
    dimH (f '' s) ≤ dimH s := by
  classical
  by_cases htop : dimH s = ⊤
  · rw [htop]
    exact le_top
  borelize E
  obtain ⟨d, hd, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_top_iff_ne_top.mpr htop)
  have hsep := isSeparable_of_hausdorffMeasure_ne_top
    ((hausdorffMeasure_of_dimH_lt hd).trans_ne ENNReal.zero_ne_top)
  letI : TopologicalSpace.SecondCountableTopology s := hsep.secondCountableTopology
  choose! V hV hpiece using isPLOn_iff.mp hf
  let U : s → Set s := fun x => Subtype.val ⁻¹' V x.val
  have hU : ∀ x : s, U x ∈ 𝓝 x := fun x =>
    preimage_coe_mem_nhds_subtype.mpr (hV x.val x.property)
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.countable_cover_nhds hU
  have hcover : s ⊆ ⋃ x ∈ T, s ∩ V x.val := by
    intro x hx
    have hmem : (⟨x, hx⟩ : s) ∈ ⋃ y ∈ T, U y := by
      rw [hTU]
      trivial
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hmem
    exact mem_iUnion₂.mpr ⟨y, hy, hx, hxy⟩
  calc
    dimH (f '' s) ≤ dimH (f '' (⋃ x ∈ T, s ∩ V x.val)) :=
      dimH_mono (image_mono hcover)
    _ = ⨆ x ∈ T, dimH (f '' (s ∩ V x.val)) := by
      simp_rw [image_iUnion]
      exact dimH_bUnion hTc _
    _ ≤ dimH s := iSup₂_le fun x _ =>
      ((hpiece x.val x.property).mono inter_subset_right).dimH_image_le.trans
        (dimH_mono inter_subset_left)

end TauCeti
