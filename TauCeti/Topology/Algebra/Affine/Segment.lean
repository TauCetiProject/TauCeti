/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Affine
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Segments in topological affine spaces

The points `AffineMap.lineMap p q t` of the line through `p` and `q` tend to `p` as `t` tends to
`0` (`AffineMap.tendsto_lineMap_zero`). In a real vector space, this also describes the inverse
images of a fixed point under homotheties of increasing ratio about `p`.

The endpoints of a closed segment avoiding a closed set in a topological real affine
space can be perturbed while keeping the segment disjoint from that set.

Adapted from `Mei/Geometry/Affine/Segment.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

open Set Filter Topology

/-- The points `lineMap p q t` tend to `p` as `t` tends to `0`. -/
theorem AffineMap.tendsto_lineMap_zero {R V P : Type*} [Ring R] [TopologicalSpace R]
    [AddCommGroup V] [Module R V] [TopologicalSpace V] [ContinuousSMul R V] [AddTorsor V P]
    [TopologicalSpace P] [IsTopologicalAddTorsor P] (p q : P) :
    Tendsto (fun t : R => lineMap p q t) (𝓝 0) (𝓝 p) := by
  simpa using (lineMap_continuous (R := R) (p := p) (q := q)).tendsto 0

/-- For sufficiently large ratios, the inverse image of `x₀` under the homothety centred at
`x` lies in the interior of `U`, and the homothety tends to `x₀` at that point. -/
theorem TauCeti.eventually_mem_nhds_and_tendsto_homothety {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [SeparatelyContinuousAdd E] [ContinuousSMul ℝ E]
    {x : E} (x₀ : E) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∀ᶠ T : ℝ in atTop, U ∈ 𝓝 (x + T⁻¹ • (x₀ - x)) ∧
      Tendsto (fun z ↦ x + T • (z - x)) (𝓝 (x + T⁻¹ • (x₀ - x))) (𝓝 x₀) := by
  have hy : Tendsto (fun T : ℝ ↦ x + T⁻¹ • (x₀ - x)) atTop (𝓝 x) := by
    simpa [Function.comp_def] using ((SeparatelyContinuousAdd.continuous_const_add (a := x)).tendsto
      ((0 : ℝ) • (x₀ - x))).comp
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (x₀ - x))
  filter_upwards [hy.eventually (eventually_eventually_nhds.2 hU), eventually_gt_atTop 0]
    with T hT hT0
  refine ⟨hT, ?_⟩
  have h : Continuous fun z ↦ x + T • (z - x) := by
    simp only [sub_eq_add_neg]
    fun_prop
  simpa [smul_smul, hT0.ne'] using h.tendsto (x + T⁻¹ • (x₀ - x))

/-- Avoiding a closed set along an entire closed segment is an open condition on its endpoints. -/
theorem IsClosed.isOpen_setOf_lineMap_notMem
    {V P : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousSMul ℝ V]
    [AddTorsor V P] [TopologicalSpace P] [IsTopologicalAddTorsor P] {S : Set P}
    (hS : IsClosed S) :
    IsOpen {p : P × P | ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap p.1 p.2 t ∉ S} := by
  let f (q : (P × P) × Icc (0 : ℝ) 1) := AffineMap.lineMap q.1.1 q.1.2 (q.2 : ℝ)
  have hc : Continuous f :=
    continuous_fst.fst.lineMap continuous_fst.snd (continuous_subtypeVal.comp continuous_snd)
  have hclosed := isClosedMap_fst_of_compactSpace _ (hS.preimage hc)
  convert hclosed.isOpen_compl using 1
  ext p
  simp [f, Set.mem_image, Prod.exists, not_exists]
