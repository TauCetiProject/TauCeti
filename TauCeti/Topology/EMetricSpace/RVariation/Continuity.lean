/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Snowflaking
public import TauCeti.Topology.EMetricSpace.RVariation.Interval

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Continuity of variation in the endpoints

For a continuous path with finite variation of positive exponent, the variation on a
subinterval is continuous in its two endpoints. Each partition gives a continuous lower bound
by clamping its nodes to the moving interval. Lower semicontinuity and superadditivity show that
the adjacent interval already accounts for arbitrarily close to the full powered variation, so
the variation on a shrinking interval tends to zero. Subadditivity then controls changes at
both endpoints.
For exponents below one, the powered variation is ordinary variation in the snowflake metric.

See Friz–Victoir, *Multidimensional Stochastic Processes as Rough Paths*, Proposition 5.8.
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {α E : Type*} [LinearOrder α] [PseudoEMetricSpace E] {p : ℝ≥0} {f : α → E}

/-- For exponents at most one, the powered variation is the total variation of the path
in Mathlib's snowflake metric. -/
theorem eVariationOn_toSnowflaking_comp (hp : 0 < (p : ℝ)) (hp₁ : (p : ℝ) ≤ 1) (s : Set α) :
    eVariationOn ((Metric.Snowflaking.toSnowflaking :
      E ≃ Metric.Snowflaking E (p : ℝ) hp hp₁) ∘ f) s =
        rEVariationOn (p : ℝ≥0∞) f s ^ (p : ℝ) := by
  rw [rEVariationOn_rpow_eq_iSup (NNReal.coe_pos.mp hp), eVariationOn]
  simp only [Function.comp_apply, Metric.Snowflaking.edist_toSnowflaking_toSnowflaking]

variable [TopologicalSpace α] [OrderClosedTopology α] {a b : α}

/-- For a continuous path, variation is lower semicontinuous in the two endpoints of a
subinterval, even when it can take the value `⊤`. -/
theorem lowerSemicontinuousOn_rEVariationOn_Icc (hp : 0 < p) (hf : ContinuousOn f (Icc a b)) :
    LowerSemicontinuousOn (fun x : α × α ↦ rEVariationOn (p : ℝ≥0∞) f (Icc x.1 x.2))
      {x | x ∈ Icc a b ×ˢ Icc a b ∧ x.1 ≤ x.2} := by
  have hp₀ : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  intro x hx C hC
  have h := not_le_of_gt hC
  rw [rEVariationOn_le_iff hp₀ ENNReal.coe_ne_top] at h
  push Not at h
  obtain ⟨n, u, hu, hus, hsum⟩ := h
  -- Move this fixed partition to nearby intervals by clamping each of its nodes.
  let v (y : α × α) (i : ℕ) := max y.1 (min y.2 (u i))
  have hv (i : ℕ) : v x i = u i := by
    simp only [v, min_eq_right (hus i).2, max_eq_right (hus i).1]
  have hmem (y : α × α) (hy : y ∈ Icc a b ×ˢ Icc a b ∧ y.1 ≤ y.2) (i : ℕ) :
      v y i ∈ Icc y.1 y.2 :=
    ⟨le_max_left _ _, max_le hy.2 (min_le_left _ _)⟩
  have hcont (i : ℕ) : ContinuousOn (fun y ↦ f (v y i))
      {y : α × α | y ∈ Icc a b ×ˢ Icc a b ∧ y.1 ≤ y.2} :=
    hf.comp (continuous_fst.max (continuous_snd.min continuous_const)).continuousOn
      (fun y hy ↦ Icc_subset_Icc hy.1.1.1 hy.1.2.2 (hmem y hy i))
  have hsumLimit := tendsto_finsetSum (Finset.range n) fun i _ ↦
    ((hcont (i + 1) x hx).edist (hcont i x hx)).ennrpow_const (p : ℝ)
  have ht := hsumLimit.ennrpow_const (p : ℝ)⁻¹
  simp only [hv] at ht
  have hnear := ht.eventually_const_lt (by simpa only [ENNReal.coe_toReal] using hsum)
  filter_upwards [hnear, self_mem_nhdsWithin] with y hy hy'
  exact hy.trans_le (rEVariationOn.sum_le hp₀ ENNReal.coe_ne_top f n
    (fun _ _ hij ↦ max_le_max_left _ (min_le_min_left _ (hu hij))) (hmem y hy'))

private theorem tendsto_rEVariationOn_Icc_left (hp : 0 < p)
    {s t : α} (hf : ContinuousOn f (Icc s t)) :
    Tendsto (fun x ↦ rEVariationOn (p : ℝ≥0∞) f (Icc x t)) (𝓝[Icc s t] s)
      (𝓝 (rEVariationOn (p : ℝ≥0∞) f (Icc s t))) := by
  by_cases hst : s ≤ t
  swap
  · simp [Icc_eq_empty hst]
  have hmap : Tendsto (fun x : α ↦ (x, t)) (𝓝[Icc s t] s)
      (𝓝[{x : α × α | x ∈ Icc s t ×ˢ Icc s t ∧ x.1 ≤ x.2}] (s, t)) :=
    (continuous_id.prodMk continuous_const).continuousWithinAt.tendsto_nhdsWithin
      (fun _ hx ↦ ⟨⟨hx, right_mem_Icc.mpr hst⟩, hx.2⟩)
  refine tendsto_order.2 ⟨fun C hC ↦ hmap.eventually
    (lowerSemicontinuousOn_rEVariationOn_Icc hp hf (s, t)
      ⟨⟨left_mem_Icc.mpr hst, right_mem_Icc.mpr hst⟩, hst⟩ C hC), ?_⟩
  intro C hC
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (rEVariationOn.mono _ _ (Icc_subset_Icc_left hx.1)).trans_lt hC

private theorem tendsto_rEVariationOn_Icc_right (hp : 0 < p)
    {s t : α} (hf : ContinuousOn f (Icc s t)) :
    Tendsto (fun x ↦ rEVariationOn (p : ℝ≥0∞) f (Icc s x)) (𝓝[Icc s t] t)
      (𝓝 (rEVariationOn (p : ℝ≥0∞) f (Icc s t))) := by
  by_cases hst : s ≤ t
  swap
  · simp [Icc_eq_empty hst]
  have hmap : Tendsto (fun x : α ↦ (s, x)) (𝓝[Icc s t] t)
      (𝓝[{x : α × α | x ∈ Icc s t ×ˢ Icc s t ∧ x.1 ≤ x.2}] (s, t)) :=
    (continuous_const.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin
      (fun _ hx ↦ ⟨⟨left_mem_Icc.mpr hst, hx⟩, hx.1⟩)
  refine tendsto_order.2 ⟨fun C hC ↦ hmap.eventually
    (lowerSemicontinuousOn_rEVariationOn_Icc hp hf (s, t)
      ⟨⟨left_mem_Icc.mpr hst, right_mem_Icc.mpr hst⟩, hst⟩ C hC), ?_⟩
  intro C hC
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (rEVariationOn.mono _ _ (Icc_subset_Icc_right hx.2)).trans_lt hC

private theorem tendsto_rEVariationOn_Icc_self (hp : 0 < p)
    {s t : α} (hf : ContinuousOn f (Icc s t))
    (hfin : rEVariationOn (p : ℝ≥0∞) f (Icc s t) ≠ ⊤) :
    Tendsto (fun x ↦ rEVariationOn (p : ℝ≥0∞) f (Icc s x)) (𝓝[Icc s t] s) (𝓝 0) ∧
      Tendsto (fun x ↦ rEVariationOn (p : ℝ≥0∞) f (Icc x t)) (𝓝[Icc s t] t) (𝓝 0) := by
  have hp' : 0 < (p : ℝ) := hp
  let V := rEVariationOn (p : ℝ≥0∞) f (Icc s t) ^ (p : ℝ)
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp'.le hfin
  have hleft := (ENNReal.continuous_sub_left hV).tendsto V |>.comp
    ((tendsto_rEVariationOn_Icc_left hp hf).ennrpow_const (p : ℝ))
  have hright := (ENNReal.continuous_sub_left hV).tendsto V |>.comp
    ((tendsto_rEVariationOn_Icc_right hp hf).ennrpow_const (p : ℝ))
  rw [tsub_self] at hleft hright
  constructor
  · have h := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hleft
        (Eventually.of_forall fun _ ↦ bot_le) (by
          filter_upwards [self_mem_nhdsWithin] with x hx
          have h := rEVariationOn.rpow_Icc_add_rpow_Icc_le hp f hx.1 hx.2
          exact ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top hV (le_add_self.trans h)) h)
    simpa [← ENNReal.rpow_mul, hp'.ne', ENNReal.zero_rpow_of_pos (inv_pos.mpr hp')] using
      h.ennrpow_const (p : ℝ)⁻¹
  · have h := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright
        (Eventually.of_forall fun _ ↦ bot_le) (by
          filter_upwards [self_mem_nhdsWithin] with x hx
          have h := rEVariationOn.rpow_Icc_add_rpow_Icc_le hp f hx.1 hx.2
          exact ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top hV (le_self_add.trans h)) h)
    simpa [← ENNReal.rpow_mul, hp'.ne', ENNReal.zero_rpow_of_pos (inv_pos.mpr hp')] using
      h.ennrpow_const (p : ℝ)⁻¹

/-- For a continuous path of finite variation, the variation between a fixed point and a
moving endpoint tends to zero as the moving endpoint tends to the fixed point. -/
theorem tendsto_rEVariationOn_uIcc_self (hp : 0 < p) (hf : ContinuousOn f (Icc a b))
    (hfin : rEVariationOn (p : ℝ≥0∞) f (Icc a b) ≠ ⊤) {s : α} (hs : s ∈ Icc a b) :
    Tendsto (fun x ↦ rEVariationOn (p : ℝ≥0∞) f (uIcc x s)) (𝓝[Icc a b] s) (𝓝 0) := by
  have hmin : Tendsto (fun x ↦ min x s) (𝓝[Icc a b] s) (𝓝[Icc a s] s) := by
    have hc : Continuous (fun x ↦ min x s) := continuous_id.min continuous_const
    have h := hc.continuousWithinAt.tendsto_nhdsWithin (s := Icc a b) (x := s) (t := Icc a s)
      (fun _ hx ↦ ⟨le_min hx.1 hs.1, min_le_right _ _⟩)
    rwa [min_self] at h
  have hmax : Tendsto (fun x ↦ max x s) (𝓝[Icc a b] s) (𝓝[Icc s b] s) := by
    have hc : Continuous (fun x ↦ max x s) := continuous_id.max continuous_const
    have h := hc.continuousWithinAt.tendsto_nhdsWithin (s := Icc a b) (x := s) (t := Icc s b)
      (fun _ hx ↦ ⟨le_max_right _ _, max_le hx.2 hs.2⟩)
    rwa [max_self] at h
  have hsub {s t : α} (h : Icc s t ⊆ Icc a b) :=
    tendsto_rEVariationOn_Icc_self hp (hf.mono h)
      (ne_top_of_le_ne_top hfin (rEVariationOn.mono _ _ h))
  have hl := (hsub (Icc_subset_Icc_right hs.2)).2.comp hmin
  have hr := (hsub (Icc_subset_Icc_left hs.1)).1.comp hmax
  have hsum (x : α) : rEVariationOn (p : ℝ≥0∞) f (uIcc x s) =
      rEVariationOn (p : ℝ≥0∞) f (Icc (min x s) s) +
        rEVariationOn (p : ℝ≥0∞) f (Icc s (max x s)) := by
    rcases le_total x s with h | h
    · simp [uIcc_of_le h, min_eq_left h, max_eq_right h]
    · simp [uIcc_of_ge h, min_eq_right h, max_eq_left h]
  simpa only [Function.comp_apply, hsum, zero_add] using hl.add hr

private theorem continuousOn_rEVariationOn_Icc_of_one_le (hp : 1 ≤ p)
    (hf : ContinuousOn f (Icc a b))
    (hfin : rEVariationOn (p : ℝ≥0∞) f (Icc a b) ≠ ⊤) :
    ContinuousOn (fun x : α × α ↦ rEVariationOn (p : ℝ≥0∞) f (Icc x.1 x.2))
      {x | x ∈ Icc a b ×ˢ Icc a b ∧ x.1 ≤ x.2} := by
  intro x hx
  refine tendsto_order.2 ⟨lowerSemicontinuousOn_rEVariationOn_Icc (zero_lt_one.trans_le hp)
    hf x hx, ?_⟩
  have hfstMap : Tendsto Prod.fst
      (𝓝[{y : α × α | y ∈ Icc a b ×ˢ Icc a b ∧ y.1 ≤ y.2}] x) (𝓝[Icc a b] x.1) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun _ hy ↦ hy.1.1
  have hsndMap : Tendsto Prod.snd
      (𝓝[{y : α × α | y ∈ Icc a b ×ˢ Icc a b ∧ y.1 ≤ y.2}] x) (𝓝[Icc a b] x.2) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin fun _ hy ↦ hy.1.2
  have hp₀ := zero_lt_one.trans_le hp
  have hfst := (tendsto_rEVariationOn_uIcc_self hp₀ hf hfin hx.1.1).comp hfstMap
  have hsnd := (tendsto_rEVariationOn_uIcc_self hp₀ hf hfin hx.1.2).comp hsndMap
  intro C hC
  have ht := (hfst.add (tendsto_const_nhds (x := rEVariationOn (p : ℝ≥0∞) f (Icc x.1 x.2)))).add
    hsnd
  rw [zero_add, add_zero] at ht
  filter_upwards [ht.eventually_lt_const hC] with y hy
  -- Enlarge the moving interval to contain both sets of endpoints, then split at the fixed ones.
  have h₁ := rEVariationOn.Icc_le_add_Icc hp f (min y.1 x.1) x.1 (max y.2 x.2)
  have h₂ := rEVariationOn.Icc_le_add_Icc hp f x.1 x.2 (max y.2 x.2)
  have hleft := rEVariationOn.mono (p : ℝ≥0∞) f
    (Icc_subset_Icc_right (le_max_right y.1 x.1) :
      Icc (min y.1 x.1) x.1 ⊆ uIcc y.1 x.1)
  have hright := rEVariationOn.mono (p : ℝ≥0∞) f
    (Icc_subset_Icc_left (min_le_right y.2 x.2) :
      Icc x.2 (max y.2 x.2) ⊆ uIcc y.2 x.2)
  have hbound := (rEVariationOn.mono _ _ (Icc_subset_Icc (min_le_left y.1 x.1)
    (le_max_left y.2 x.2))).trans (h₁.trans (add_le_add hleft
      (h₂.trans (add_le_add le_rfl hright))))
  exact hbound.trans_lt (by simpa only [Function.comp_apply, add_assoc, uIcc] using hy)

/-- The variation of a continuous path of finite variation is jointly continuous in the
endpoints of its subintervals. -/
theorem continuousOn_rEVariationOn_Icc (hp : 0 < p) (hf : ContinuousOn f (Icc a b))
    (hfin : rEVariationOn (p : ℝ≥0∞) f (Icc a b) ≠ ⊤) :
    ContinuousOn (fun x : α × α ↦ rEVariationOn (p : ℝ≥0∞) f (Icc x.1 x.2))
      {x | x ∈ Icc a b ×ˢ Icc a b ∧ x.1 ≤ x.2} := by
  rcases le_total 1 p with hp₁ | hp₁
  · exact continuousOn_rEVariationOn_Icc_of_one_le hp₁ hf hfin
  have hp' : 0 < (p : ℝ) := hp
  have hp₁' : (p : ℝ) ≤ 1 := hp₁
  let g := (Metric.Snowflaking.toSnowflaking : E ≃ Metric.Snowflaking E (p : ℝ) hp' hp₁') ∘ f
  have hg : ContinuousOn g (Icc a b) :=
    Metric.Snowflaking.continuous_toSnowflaking.comp_continuousOn hf
  have hvar (s : Set α) : rEVariationOn 1 g s = rEVariationOn (p : ℝ≥0∞) f s ^ (p : ℝ) := by
    rw [rEVariationOn_one]
    exact eVariationOn_toSnowflaking_comp hp' hp₁' s
  have hfin' : rEVariationOn 1 g (Icc a b) ≠ ⊤ := by
    rw [hvar]
    exact ENNReal.rpow_ne_top_of_nonneg hp'.le hfin
  have h := continuousOn_rEVariationOn_Icc_of_one_le (p := 1) le_rfl hg hfin'
  simp only [ENNReal.coe_one, hvar] at h
  intro x hx
  simpa only [ContinuousWithinAt, ENNReal.rpow_rpow_inv hp'.ne'] using
    (h x hx).ennrpow_const (p : ℝ)⁻¹

end TauCeti
