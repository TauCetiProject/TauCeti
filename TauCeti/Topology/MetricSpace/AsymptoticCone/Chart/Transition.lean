/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticCone.Topology
public import TauCeti.Analysis.Normed.Affine.Isometry.StrictConvex
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
import TauCeti.Topology.OpenPartialHomeomorph.EMetric

/-!
# Centered transitions of Euclidean cone charts

The transition between two isometric Euclidean cone charts is locally an affine
isometry. Its translation vanishes when both origins are moved to the radial
centers, since the transition also preserves the radius.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Function Set
open scoped Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [StrictConvexSpace ℝ F]

variable {X : Type*} [MetricSpace X] {p : X} (hc : RayComparison p)

/-- In coordinates centered at the radial centers, the change between isometric Euclidean
cone charts agrees locally with a linear isometry. -/
theorem exists_eventuallyEq_asymptoticCone_chart_trans_sub_center
    (A : OpenPartialHomeomorph E (AsymptoticCone p hc))
    (B : OpenPartialHomeomorph F (AsymptoticCone p hc))
    (hA : ∀ x ∈ A.source, ∀ y ∈ A.source, dist (A x) (A y) = dist x y)
    (hB : ∀ x ∈ B.source, ∀ y ∈ B.source, dist (B x) (B y) = dist x y)
    {a : E} {b : F}
    (ha : ∀ x ∈ A.source, (asymptoticConeRadius hc (A x) : ℝ) = ‖x - a‖)
    (hb : ∀ y ∈ B.source, (asymptoticConeRadius hc (B y) : ℝ) = ‖y - b‖)
    {x : E} (hx : x ∈ (A.trans B.symm).source) :
    ∃ L : E ≃ₗᵢ[ℝ] F,
      (fun y ↦ (A.trans B.symm) y - b) =ᶠ[𝓝 x] fun y ↦ L (y - a) := by
  let T := A.trans B.symm
  have hmem {y : E} (hy : y ∈ T.source) : y ∈ A.source ∧ A y ∈ B.target := by
    simpa only [T, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Set.mem_inter_iff, Set.mem_preimage] using hy
  obtain ⟨L, hL⟩ := exists_eventuallyEq_linearIsometry_add_of_mem_nhds
    (T.open_source.mem_nhds hx) (f := T)
    (fun _ hy _ hz ↦ A.dist_trans_symm_eq_of_dist_eq B hA hB hy hz)
  have hR : ∀ᶠ y in 𝓝 (T x), y - T x ∈ LinearMap.range L.toLinearMap :=
    (T.eventually_nhds _ hx).2 (hL.mono fun y hy ↦ ⟨y - x, by
      -- Expose the underlying linear map of the isometry before rewriting the local formula.
      change L (y - x) = T y - T x
      rw [hy, add_sub_cancel_right]⟩)
  have hR0 : (LinearMap.range L.toLinearMap : Set F) ∈ 𝓝 0 := by
    have ht : Tendsto (fun y : F ↦ y + T x) (𝓝 0) (𝓝 (T x)) := by
      have hcont : Continuous (fun y : F ↦ y + T x) := continuous_id.add continuous_const
      simpa only [zero_add] using (hcont.continuousAt (x := (0 : F))).tendsto
    filter_upwards [ht.eventually hR] with y hy
    simpa only [add_sub_cancel_right, SetLike.mem_coe] using hy
  have hsurj : Function.Surjective L := LinearMap.range_eq_top.mp
    ((LinearMap.range L.toLinearMap).eq_top_of_nonempty_interior'
      ⟨0, mem_interior_iff_mem_nhds.mpr hR0⟩)
  let d := L (a - x) + T x - b
  have hD : ∀ᶠ y in 𝓝 x, T y - b = L (y - a) + d := by
    filter_upwards [hL] with y hy
    rw [hy, ← sub_add_sub_cancel y a x, map_add]
    dsimp only [d]
    abel
  have hd : d = 0 := by
    apply L.toLinearMap.translation_eq_zero_of_eventually_norm_add_eq (c := a) (x := x)
    filter_upwards [hD, T.open_source.mem_nhds hx] with y hy hys
    rw [LinearIsometry.coe_toLinearMap, ← hy]
    dsimp only [T, OpenPartialHomeomorph.trans_apply]
    rw [← hb _ (B.map_target (hmem hys).2), B.right_inv (hmem hys).2, ha _ (hmem hys).1]
  refine ⟨LinearIsometryEquiv.ofSurjective L hsurj, ?_⟩
  filter_upwards [hD] with y hy
  simpa only [LinearIsometryEquiv.coe_ofSurjective, hd, add_zero] using hy

end TauCeti
