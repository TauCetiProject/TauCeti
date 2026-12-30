/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiberNorm
import TauCeti.Topology.Compactness.Compact

/-!
# Continuous fibre norms near the zero section

Let `ν` be a continuous fibre norm on a real vector bundle `E → B`
(`TauCeti.IsContinuousFiberNorm`), whose model fibre may be infinite-dimensional. This file reads
`ν` in a trivialization near a base point, for vectors of varying base points.

## Main results

* `TauCeti.IsContinuousFiberNorm.exists_eventually_norm_snd_le`: the fibre coordinate of a vector
  is bounded by a multiple of its length, locally uniformly in the base point.
* `TauCeti.IsContinuousFiberNorm.exists_pos_eventually_abs_sub_le`: vectors over nearby points whose
  fibre coordinates agree up to a small relative error have lengths that agree up to a small
  relative error.
* `TauCeti.IsContinuousFiberNorm.exists_pos_eventually_forall_le_mem` and
  `TauCeti.IsContinuousFiberNorm.exists_pos_forall_le_mem_of_isCompact`: a neighbourhood of the zero
  section contains all vectors of length at most some `r > 0`, near a base point and over a compact
  set of base points. For fibres that are normed spaces the corresponding results are in
  `TauCeti.Topology.VectorBundle.Radius`.
-/

public section

open Bundle Filter Set Topology

namespace TauCeti.IsContinuousFiberNorm

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {ν : ∀ b, Seminorm ℝ (E b)} (hν : IsContinuousFiberNorm F E ν)
include hν

/-- Near a base point `b` of a trivialization of the atlas, the norm of the fibre coordinate of a
vector is at most a constant multiple of its length. -/
theorem exists_eventually_norm_snd_le (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    {b : B} (hb : b ∈ e.baseSet) :
    ∃ C > 0, ∀ᶠ y in 𝓝 b, ∀ v : E y, ‖(e ⟨y, v⟩).2‖ ≤ C * ν y v := by
  obtain ⟨c, hc, _, h⟩ := hν.eventually_bounds e hb
  refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
  filter_upwards [h, e.open_baseSet.mem_nhds hb] with y hy hyb v
  have hv := (hy (e ⟨y, v⟩).2).1
  rw [e.symmL_apply hyb, e.symm_apply_apply_mk hyb] at hv
  rwa [inv_mul_eq_div, le_div_iff₀' hc]

/-- **Vectors with close fibre coordinates have close lengths.** For every `ε > 0` there is `η > 0`
such that, for vectors `v` and `w` over points near `b` whose fibre coordinates in a trivialization
of the atlas differ by at most `η` times the norm of that of `v`, the lengths of `v` and `w` differ
by at most `ε` times the length of `v`. -/
theorem exists_pos_eventually_abs_sub_le (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    {b : B} (hb : b ∈ e.baseSet) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ᶠ q : B × B in 𝓝 (b, b), ∀ (v : E q.1) (w : E q.2),
      ‖(e ⟨q.2, w⟩).2 - (e ⟨q.1, v⟩).2‖ ≤ η * ‖(e ⟨q.1, v⟩).2‖ →
        |ν q.2 w - ν q.1 v| ≤ ε * ν q.1 v := by
  obtain ⟨A, hA, hA'⟩ := hν.exists_eventually_norm_snd_le e hb
  obtain ⟨c, -, C, hC⟩ := hν.exists_bounds_of_mem e hb
  have hC' (x : F) : ν b (e.symmL ℝ b x) ≤ |C| * ‖x‖ :=
    (hC x).2.trans (by gcongr; exact le_abs_self C)
  -- The three errors are the variation of `ν` at `v` and at `w`, and `ν b` of the difference.
  obtain ⟨η, hη, hη1, hηε⟩ : ∃ η > 0, η ≤ 1 ∧ (3 + |C|) * η * A ≤ ε := by
    refine ⟨min 1 (ε / ((3 + |C|) * A)), by positivity, min_le_left _ _, ?_⟩
    calc (3 + |C|) * min 1 (ε / ((3 + |C|) * A)) * A
        ≤ (3 + |C|) * (ε / ((3 + |C|) * A)) * A := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp
  have hrep {y : B} (hy : y ∈ e.baseSet) (v : E y) : e.symmL ℝ y (e ⟨y, v⟩).2 = v := by
    rw [e.symmL_apply hy, e.symm_apply_apply_mk hy]
  have key := (hν.eventually_abs_sub_le_of_mem e hb hη).and (e.open_baseSet.mem_nhds hb)
  refine ⟨η, hη, ?_⟩
  rw [nhds_prod_eq]
  filter_upwards [(key.and hA').prod_mk key] with q ⟨⟨⟨h1, hq1⟩, hA1⟩, h2, hq2⟩ v w hvw
  have h1 := h1 (e ⟨q.1, v⟩).2
  have h2 := h2 (e ⟨q.2, w⟩).2
  have hA1 := hA1 v
  rw [hrep hq1] at h1
  rw [hrep hq2] at h2
  set x := (e ⟨q.1, v⟩).2
  set y := (e ⟨q.2, w⟩).2
  have hy : ‖y‖ ≤ 2 * ‖x‖ := by
    have : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := norm_le_norm_add_norm_sub' y x
    nlinarith [norm_nonneg x]
  have h3 : |ν b (e.symmL ℝ b y) - ν b (e.symmL ℝ b x)| ≤ |C| * (η * ‖x‖) := by
    refine (abs_sub_map_le_sub _ _ _).trans ?_
    rw [← map_sub]
    exact (hC' _).trans (by gcongr)
  have h4 : |ν q.2 w - ν q.1 v| ≤ (3 + |C|) * η * ‖x‖ := by
    have h2' : η * ‖y‖ ≤ η * (2 * ‖x‖) := by gcongr
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith
  calc |ν q.2 w - ν q.1 v| ≤ (3 + |C|) * η * (A * ν q.1 v) := h4.trans (by gcongr)
    _ = (3 + |C|) * η * A * ν q.1 v := by ring
    _ ≤ ε * ν q.1 v := by gcongr

/-- A neighbourhood of the zero vector over `b` contains all vectors of length at most some `r > 0`
over the base points near `b`. -/
theorem exists_pos_eventually_forall_le_mem {U : Set (TotalSpace F E)} {b : B}
    (hU : U ∈ 𝓝 (zeroSection F E b)) :
    ∃ r > 0, ∀ᶠ y in 𝓝 b, ∀ v : E y, ν y v ≤ r → (⟨y, v⟩ : TotalSpace F E) ∈ U := by
  set e := trivializationAt F E b
  have hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  have hs : zeroSection F E b ∈ e.source := e.mem_source.2 hb
  -- Read in the trivialization, `U` contains a product neighbourhood of `(b, 0)`.
  have hUe : ∀ᶠ p in 𝓝 (b, (0 : F)), e.toOpenPartialHomeomorph.symm p ∈ U := by
    have h := e.toOpenPartialHomeomorph.tendsto_symm hs
    rw [e.coe_coe, e.zeroSection ℝ hb] at h
    exact h hU
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 hUe
  obtain ⟨δ, hδ, hδW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hW
  obtain ⟨C, hC, h⟩ := hν.exists_eventually_norm_snd_le e hb
  refine ⟨δ / C, by positivity, ?_⟩
  filter_upwards [hV, h, e.open_baseSet.mem_nhds hb] with y hyV hy hyb v hv
  have hx : e ⟨y, v⟩ ∈ V ×ˢ W := by
    refine ⟨by rwa [e.coe_fst' hyb], hδW ?_⟩
    rw [mem_closedBall_zero_iff]
    exact (hy v).trans ((le_div_iff₀' hC).1 hv)
  have hmem : e.toOpenPartialHomeomorph.symm (e ⟨y, v⟩) ∈ U := hVW hx
  rwa [← e.coe_coe, e.toOpenPartialHomeomorph.left_inv (e.mem_source.2 hyb)] at hmem

/-- Over a compact set `K` of base points, a neighbourhood of the zero section contains all vectors
of length at most some `r > 0`. -/
theorem exists_pos_forall_le_mem_of_isCompact {U : Set (TotalSpace F E)} {K : Set B}
    (hK : IsCompact K) (hU : ∀ b ∈ K, U ∈ 𝓝 (zeroSection F E b)) :
    ∃ r > 0, ∀ b ∈ K, ∀ v : E b, ν b v ≤ r → (⟨b, v⟩ : TotalSpace F E) ∈ U := by
  obtain ⟨⟨r, hr⟩, h⟩ := hK.exists_forall_of_forall_exists_eventually (α := Ioi (0 : ℝ))
    (r := (· ≥ ·)) (p := fun r y ↦ ∀ v : E y, ν y v ≤ (r : ℝ) → (⟨y, v⟩ : TotalSpace F E) ∈ U)
    (fun _ _ hab _ hy v hv ↦ hy v (hv.trans hab)) fun b hb ↦ by
      obtain ⟨r, hr, h⟩ := hν.exists_pos_eventually_forall_le_mem (hU b hb)
      exact ⟨⟨r, hr⟩, nhdsWithin_le_nhds h⟩
  exact ⟨r, hr, h⟩

end TauCeti.IsContinuousFiberNorm
