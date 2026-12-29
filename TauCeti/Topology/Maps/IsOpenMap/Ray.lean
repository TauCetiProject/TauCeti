/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.Maps.IsOpenMap

/-!
# Rays that exhaust the neighbourhoods of their points

Let `G` be a continuous injective map of a ray `(a, ∞)` into a Hausdorff space. If, for every large
`R`, the points near `G R` are all of the form `G R'` with `|R' - R| ≤ 1`, then the images of these
compact intervals are neighbourhoods, and `G` is an open embedding of a shorter ray `(b, ∞)`
(`Continuous.exists_isOpenEmbedding_comp_inclusion_Ioi`). The points near `G R` are described by
conditions `P R`, so that the same conditions also show that every point satisfying `P R` for large
`R` is `G R'` with `R'` as large as required.

This is the topological part of the statement that a family glued from a broken solution of the
Floer equation is one end of a moduli space, for broken connecting trajectories
(`TauCeti.SymplecticForm.exists_isOpenEmbedding_connectingModuliSpace`) and for broken PSS planes
(`TauCeti.SymplecticForm.exists_isOpenEmbedding_floerPlaneSpace`).
-/

public section

open Filter Function Set Topology

/-- **A ray that exhausts the neighbourhoods of its points is an open embedding far out.** Let `G`
be a continuous injective map of the ray `(a, ∞)` into a Hausdorff space `Z`, and `P R` conditions
on the points of `Z` which, for every large `R`, hold near `G R`. Suppose that for every large `R`
every point satisfying `P R` is `G R'` for some `R'` with `|R' - R| ≤ 1`. Then for some `b ≥ a` the
restriction of `G` to the ray `(b, ∞)` is an open embedding, and for every `r` and every large `R`,
every point satisfying `P R` is `G R'` for some `R' > r` in `(b, ∞)`. -/
theorem Continuous.exists_isOpenEmbedding_comp_inclusion_Ioi {Z : Type*} [TopologicalSpace Z]
    [T2Space Z] {a : ℝ} {G : Ioi a → Z} (hG : Continuous G) (hinj : Injective G)
    {P : ℝ → Z → Prop} (hP : ∀ᶠ R : Ioi a in atTop, ∀ᶠ w in 𝓝 (G R), P R w)
    (hnear : ∀ᶠ R in atTop, ∀ w, P R w → ∃ R' : Ioi a, |(R' : ℝ) - R| ≤ 1 ∧ G R' = w) :
    ∃ (b : ℝ) (hab : a ≤ b), IsOpenEmbedding (G ∘ inclusion (Ioi_subset_Ioi hab)) ∧
      Tendsto (inclusion (Ioi_subset_Ioi hab)) atTop atTop ∧
      ∀ r : ℝ, ∀ᶠ R in atTop, ∀ w, P R w →
        ∃ R' : Ioi b, r < R' ∧ G (inclusion (Ioi_subset_Ioi hab) R') = w := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 hP
  obtain ⟨ρ, hρ⟩ := eventually_atTop.1 hnear
  set b := max (a + 1) (max ρ (R₁ : ℝ))
  obtain ⟨hab, hρb, hR₁b⟩ : a + 1 ≤ b ∧ ρ ≤ b ∧ (R₁ : ℝ) ≤ b := by simp [b]
  have hab' : a ≤ b := by linarith
  refine ⟨b, hab', hG.isOpenEmbedding_comp_of_isCompact_image_mem_nhds hinj
      (.of_comp _ isOpen_Ioi.isOpenEmbedding_subtypeVal isOpen_Ioi.isOpenEmbedding_subtypeVal)
      (fun R ↦ ⟨Subtype.val ⁻¹' Icc (R - 1) (R + 1), ?_, ?_⟩),
    tendsto_Ioi_atTop.2 (tendsto_comp_val_Ioi_atTop.2 tendsto_id), fun r ↦ ?_⟩
  · -- The parameters within `1` of `R` form a compact subset of the ray.
    refine (IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 isCompact_Icc
    rw [Subtype.range_coe]
    exact fun r hr ↦ show a < r by linarith [hr.1, mem_Ioi.1 R.property]
  · -- Their images form a neighbourhood of `G R`.
    filter_upwards [hR₁ _ (Subtype.coe_le_coe.1 (hR₁b.trans R.property.le))] with w hw
    obtain ⟨R', hR', h⟩ := hρ R (hρb.trans R.property.le) w hw
    obtain ⟨h₁, h₂⟩ := abs_le.1 hR'
    exact ⟨R', ⟨by linarith, by linarith⟩, h⟩
  · filter_upwards [eventually_ge_atTop (max b r + 2)] with R hR w hw
    obtain ⟨hb, hr⟩ := max_le_iff.1 (le_sub_iff_add_le.2 hR)
    obtain ⟨R', hR', h⟩ := hρ R (by linarith) w hw
    obtain ⟨h₁, -⟩ := abs_le.1 hR'
    exact ⟨⟨R', show b < R' by linarith⟩, show r < (R' : ℝ) by linarith, h⟩
