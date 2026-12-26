/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Topology.MetricSpace.Holder

/-!
# From local to global Lipschitz bounds over compact sets

A map which is Lipschitz near every point of a compact set is Lipschitz, with a single constant, on
a neighbourhood of the set (`IsCompact.exists_mem_nhdsSet_lipschitzOnWith`). For a function of a
parameter `p` and a point `y`, this gives a Lipschitz constant in `y` on the compact set that is
uniform for `p` near a given parameter (`IsCompact.exists_eventually_lipschitzOnWith_prodMk`).
Mathlib's
`LocallyLipschitzOn.exists_lipschitzOnWith_of_compact` is the corresponding statement on the compact
set itself. It follows that a locally Lipschitz function with compact support is Lipschitz
(`LocallyLipschitz.exists_lipschitzWith_of_hasCompactSupport`).
-/

public section

open Metric Set
open scoped NNReal Topology

/-- A map which is Lipschitz on a neighbourhood of each point of a compact set `s` is Lipschitz on
a neighbourhood of `s`. -/
theorem IsCompact.exists_mem_nhdsSet_lipschitzOnWith {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {s : Set X} (hs : IsCompact s)
    (hf : ∀ x ∈ s, ∃ K : ℝ≥0, ∃ V ∈ 𝓝 x, LipschitzOnWith K f V) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝ˢ s, LipschitzOnWith K f U := by
  have hball (x : s) : ∃ r > 0, ∃ K : ℝ≥0, LipschitzOnWith K f (ball x r) :=
    let ⟨K, V, hV, hK⟩ := hf x x.property
    let ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
    ⟨r, hr, K, hK.mono hrV⟩
  choose r hr K hK using hball
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover (fun x : s ↦ ball (x : X) (r x))
    (fun _ ↦ isOpen_ball) fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr _)⟩
  -- `δ` is a Lebesgue number of the cover. If `p` is in the `δ / 2`-thickening of `s` and
  -- `dist p q < δ / 2`, then `p` and `q` are in the `δ`-ball about a point of `s`, hence in one
  -- ball of the cover.
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (c := fun i : t ↦ ball (i : X) (r i))
    hs (fun _ ↦ isOpen_ball) (by simpa only [iUnion_subtype] using ht)
  have hsub : thickening (δ / 2) s ⊆ ⋃ i ∈ t, ball (i : X) (r i) := fun p hp ↦ by
    obtain ⟨x, hx, hpx⟩ := mem_thickening_iff.1 hp
    obtain ⟨i, hi⟩ := hball x hx
    exact mem_iUnion₂.2 ⟨i, i.property, hi (mem_ball.2 (hpx.trans (half_lt_self hδ)))⟩
  have hbdd : Bornology.IsBounded (f '' thickening (δ / 2) s) := by
    refine Bornology.IsBounded.subset ?_ (image_mono hsub)
    rw [image_iUnion₂, Bornology.isBounded_biUnion_finset]
    exact fun i _ ↦ isBounded_image_iff.2 ⟨K i * diam (ball (i : X) (r i)), fun p hp q hq ↦
      ((hK i).dist_le_mul p hp q hq).trans
        (by gcongr; exact dist_le_diam_of_mem isBounded_ball hp hq)⟩
  obtain ⟨D, hD⟩ := isBounded_iff.1 hbdd
  refine ⟨_, _, isOpen_thickening.mem_nhdsSet.2 (self_subset_thickening (half_pos hδ) s),
    holderOnWith_one.1 (HolderOnWith.of_dist_lt_of_dist_le (K := t.sup K) (D := D.toNNReal)
      (δ := ⟨δ / 2, (half_pos hδ).le⟩) (NNReal.coe_pos.1 (half_pos hδ)) (fun p hp q _ hpq ↦ ?_)
      fun p hp q hq ↦ (hD (mem_image_of_mem f hp) (mem_image_of_mem f hq)).trans
        (Real.le_coe_toNNReal D))⟩
  obtain ⟨x, hx, hpx⟩ := mem_thickening_iff.1 hp
  obtain ⟨i, hi⟩ := hball x hx
  have hpq' : dist p q < δ / 2 := hpq
  have hqx : dist q x < δ := by linarith [dist_triangle_left q x p]
  rw [NNReal.coe_one, Real.rpow_one]
  exact ((hK i).weaken (Finset.le_sup i.property)).dist_le_mul p
    (hi (mem_ball.2 (hpx.trans (half_lt_self hδ)))) q (hi (mem_ball.2 hqx))

/-- A function `f (p, y)` which is Lipschitz near each point `(p₀, y)`, `y ∈ K`, for a compact set
`K`, is Lipschitz in `y ∈ K` with a constant that does not depend on `p`, for `p` near `p₀`. -/
theorem IsCompact.exists_eventually_lipschitzOnWith_prodMk {P Y Z : Type*} [PseudoMetricSpace P]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] {f : P × Y → Z} {p₀ : P} {K : Set Y}
    (hK : IsCompact K)
    (hf : ∀ y ∈ K, ∃ L : ℝ≥0, ∃ V ∈ 𝓝 (p₀, y), LipschitzOnWith L f V) :
    ∃ L : ℝ≥0, ∀ᶠ p in 𝓝 p₀, LipschitzOnWith L (fun y ↦ f (p, y)) K := by
  obtain ⟨L, U, hU, hL⟩ := (isCompact_singleton (x := p₀)).prod hK
    |>.exists_mem_nhdsSet_lipschitzOnWith (f := f) (by
      rintro ⟨p, y⟩ ⟨rfl, hy⟩
      exact hf y hy)
  refine ⟨L, ?_⟩
  have h : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K, (p, y) ∈ U :=
    hK.eventually_forall_of_forall_eventually fun y hy ↦
      mem_nhdsSet_iff_forall.1 hU (p₀, y) ⟨rfl, hy⟩
  filter_upwards [h] with p hp y hy y' hy'
  exact (hL (hp y hy) (hp y' hy')).trans_eq (by simp [Prod.edist_eq])

/-- A locally Lipschitz function with compact support is Lipschitz. -/
theorem LocallyLipschitz.exists_lipschitzWith_of_hasCompactSupport
    {X E : Type*} [PseudoMetricSpace X] [PseudoMetricSpace E] [Zero E] {f : X → E}
    (hf : LocallyLipschitz f) (hs : HasCompactSupport f) : ∃ K, LipschitzWith K f := by
  obtain ⟨K, U, hU, hK⟩ := hs.isCompact.exists_mem_nhdsSet_lipschitzOnWith fun x _ ↦ hf x
  obtain ⟨δ, hδ, hδU⟩ := hs.isCompact.exists_thickening_subset_open isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 hU)
  obtain ⟨C, hC⟩ := isBounded_range_iff.1 (hs.isCompact_range hf.continuous).isBounded
  have hclose {x y : X} (hx : x ∈ tsupport f) (hxy : dist x y < δ) :
      dist (f x) (f y) ≤ K * dist x y :=
    have hsub := (ball_subset_thickening hx δ).trans (hδU.trans interior_subset)
    hK.dist_le_mul x (hsub (mem_ball_self hδ)) y (hsub (mem_ball'.2 hxy))
  refine ⟨_, holderWith_one.1 (holderOnWith_univ.1 (HolderOnWith.of_dist_lt_of_dist_le (K := K)
    (D := C.toNNReal) (δ := ⟨δ, hδ.le⟩) (NNReal.coe_pos.1 hδ) (fun x _ y _ hxy ↦ ?_)
    fun x _ y _ ↦ (hC x y).trans (Real.le_coe_toNNReal C)))⟩
  rw [NNReal.coe_one, Real.rpow_one]
  by_cases hx : x ∈ tsupport f
  · exact hclose hx hxy
  by_cases hy : y ∈ tsupport f
  · simpa only [dist_comm] using hclose hy ((dist_comm y x).trans_lt hxy)
  · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy, dist_self]
    positivity
