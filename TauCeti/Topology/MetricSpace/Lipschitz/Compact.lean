/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Algebra.Group.Subgroup.Pointwise.Set
import TauCeti.Topology.MetricSpace.Holder

/-!
# From local to global Lipschitz bounds over compact sets

A map which is Lipschitz near every point of a compact set is Lipschitz, with a single constant, on
a neighbourhood of the set (`IsCompact.exists_mem_nhdsSet_lipschitzOnWith`), for instance on a
closed thickening of it (`IsCompact.exists_lipschitzOnWith_cthickening`). For a function of a
parameter `p` and a point `y`, this gives a Lipschitz constant in `y` on the compact set that is
uniform for `p` near a given parameter (`IsCompact.exists_eventually_lipschitzOnWith_prodMk`).
Mathlib's
`LocallyLipschitzOn.exists_lipschitzOnWith_of_compact` is the corresponding statement on the compact
set itself. It follows that a locally Lipschitz function with compact support is Lipschitz
(`LocallyLipschitz.exists_lipschitzWith_of_hasCompactSupport`).

The support need only be compact modulo a group `Λ` of periods. A `Λ`-periodic function which is
supported in the translates `Λ + K` of a compact set `K` and continuous on `K` is bounded
(`IsCompact.exists_norm_le_of_periodic`), and a locally Lipschitz function on a slab `[a, b] × E`
which is `Λ`-periodic in space and supported in `Λ + K` at each time is Lipschitz
(`LocallyLipschitzOn.exists_lipschitzOnWith_of_periodic`).
-/

public section

open Function Metric Set
open scoped NNReal Pointwise Topology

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
      fun p hp q hq _ ↦ (hD (mem_image_of_mem f hp) (mem_image_of_mem f hq)).trans
        (Real.le_coe_toNNReal D))⟩
  obtain ⟨x, hx, hpx⟩ := mem_thickening_iff.1 hp
  obtain ⟨i, hi⟩ := hball x hx
  have hpq' : dist p q < δ / 2 := hpq
  have hqx : dist q x < δ := by linarith [dist_triangle_left q x p]
  rw [NNReal.coe_one, Real.rpow_one]
  exact ((hK i).weaken (Finset.le_sup i.property)).dist_le_mul p
    (hi (mem_ball.2 (hpx.trans (half_lt_self hδ)))) q (hi (mem_ball.2 hqx))

/-- A map which is Lipschitz on a neighbourhood of each point of a compact set `s` is Lipschitz on
some closed thickening of `s`. -/
theorem IsCompact.exists_lipschitzOnWith_cthickening {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {s : Set X} (hs : IsCompact s)
    (hf : ∀ x ∈ s, ∃ K : ℝ≥0, ∃ V ∈ 𝓝 x, LipschitzOnWith K f V) :
    ∃ K : ℝ≥0, ∃ δ > 0, LipschitzOnWith K f (cthickening δ s) := by
  obtain ⟨K, U, hU, hK⟩ := hs.exists_mem_nhdsSet_lipschitzOnWith hf
  obtain ⟨δ, hδ, hsub⟩ := (hasBasis_nhdsSet_cthickening hs).mem_iff.mp hU
  exact ⟨K, δ, hδ, hK.mono hsub⟩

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
    fun x _ y _ _ ↦ (hC x y).trans (Real.le_coe_toNNReal C)))⟩
  rw [NNReal.coe_one, Real.rpow_one]
  by_cases hx : x ∈ tsupport f
  · exact hclose hx hxy
  by_cases hy : y ∈ tsupport f
  · simpa only [dist_comm] using hclose hy ((dist_comm y x).trans_lt hxy)
  · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy, dist_self]
    positivity

/-! ### Periodic functions supported in the translates of a compact set -/

section Periodic

variable {E V : Type*} [NormedAddCommGroup V] {K : Set E}

/-- A periodic function which is supported in the translates `Λ + K` of a compact set `K` by its
periods, and continuous on `K`, is bounded. -/
theorem IsCompact.exists_norm_le_of_periodic [AddCommGroup E] [TopologicalSpace E]
    {Λ : AddSubgroup E} (hK : IsCompact K) {f : E → V} (hf : ContinuousOn f K)
    (hper : ∀ ℓ ∈ Λ, Periodic f ℓ) (hsupp : support f ⊆ (Λ : Set E) + K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : f x = 0
  · simp [hx]
  · obtain ⟨ℓ, hℓ, hk⟩ := AddSubgroup.mem_coe_add_iff.1 (hsupp hx)
    rw [← (hper ℓ hℓ).sub_eq x]
    exact (hM _ hk).trans (le_max_left _ _)

/-- A function on a slab `[a, b] × E` which is periodic in space, supported in the translates
`Λ + K` of a compact set `K` by its periods at each time, and continuous on `[a, b] × K`, is
bounded on the slab. -/
theorem IsCompact.exists_norm_le_of_periodic_slab [AddCommGroup E] [TopologicalSpace E]
    {Λ : AddSubgroup E} (hK : IsCompact K) {a b : ℝ} {f : ℝ × E → V}
    (hf : ContinuousOn f (Icc a b ×ˢ K))
    (hper : ∀ ℓ ∈ Λ, ∀ t ∈ Icc a b, ∀ x, f (t, x + ℓ) = f (t, x))
    (hsupp : ∀ t ∈ Icc a b, support (fun x ↦ f (t, x)) ⊆ (Λ : Set E) + K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ x, ‖f (t, x)‖ ≤ M := by
  -- Extended by zero, `f` is periodic under `0 × Λ` and supported in the translates of
  -- `[a, b] × K`.
  obtain ⟨M, hM0, hM⟩ := (isCompact_Icc.prod hK).exists_norm_le_of_periodic
    (Λ := (⊥ : AddSubgroup ℝ).prod Λ) (f := (Icc a b ×ˢ univ).indicator f)
    (hf.congr fun p hp ↦ indicator_of_mem (mem_prod.2 ⟨hp.1, mem_univ _⟩) f) (by
      rintro ⟨s, ℓ⟩ ⟨hs, hℓ⟩ ⟨t, x⟩
      obtain rfl : s = 0 := AddSubgroup.mem_bot.1 hs
      by_cases ht : t ∈ Icc a b
      · simpa [indicator, ht.1, ht.2] using hper ℓ hℓ t ht x
      · simp [indicator, mem_prod, ht, -mem_Icc]) (by
      rintro ⟨t, x⟩ hx
      have ht : t ∈ Icc a b := (mem_of_indicator_ne_zero hx).1
      have hne : f (t, x) ≠ 0 := by
        rwa [mem_support, indicator_of_mem (mem_prod.2 ⟨ht, mem_univ _⟩)] at hx
      obtain ⟨ℓ, hℓ, hk⟩ := AddSubgroup.mem_coe_add_iff.1 (hsupp t ht hne)
      exact AddSubgroup.mem_coe_add_iff.2 ⟨(0, ℓ),
        AddSubgroup.mem_prod.2 ⟨AddSubgroup.mem_bot.2 rfl, hℓ⟩, by simpa using ht, hk⟩)
  refine ⟨M, hM0, fun t ht x ↦ ?_⟩
  have htx : (t, x) ∈ Icc a b ×ˢ (univ : Set E) := ⟨ht, mem_univ x⟩
  simpa only [indicator_of_mem htx] using hM (t, x)

/-- On a slab `[a, b] × E` a locally Lipschitz function which is `Λ`-periodic in space and whose
support lies in the translates by `Λ` of a compact set is Lipschitz. -/
theorem LocallyLipschitzOn.exists_lipschitzOnWith_of_periodic [NormedAddCommGroup E] [ProperSpace E]
    {Λ : AddSubgroup E} {a b : ℝ} {f : ℝ × E → V} (hf : LocallyLipschitzOn (Icc a b ×ˢ univ) f)
    (hper : ∀ ℓ ∈ Λ, ∀ t ∈ Icc a b, ∀ x, f (t, x + ℓ) = f (t, x)) (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc a b, support (fun x ↦ f (t, x)) ⊆ (Λ : Set E) + K) :
    ∃ C, LipschitzOnWith C f (Icc a b ×ˢ univ) := by
  obtain ⟨M, hM0, hM⟩ := hK.exists_norm_le_of_periodic_slab
    (hf.continuousOn.mono (prod_mono_right (subset_univ K))) hper hsupp
  obtain ⟨C, hC⟩ := (hf.mono (prod_mono_right (subset_univ _))).exists_lipschitzOnWith_of_compact
    (isCompact_Icc.prod (hK.cthickening (r := 1)))
  -- The bound at two points, the first of which has its space component in `Λ + K`: translate
  -- that component to `K`, and use the Lipschitz bound near `K` or the bound of `f`.
  have key : ∀ p ∈ Icc a b ×ˢ (univ : Set E), ∀ q ∈ Icc a b ×ˢ (univ : Set E),
      p.2 ∈ (Λ : Set E) + K → dist (f p) (f q) ≤ max (C : ℝ) (2 * M) * dist p q := by
    rintro ⟨s, x⟩ ⟨hs, -⟩ ⟨t, y⟩ ⟨ht, -⟩ hx
    obtain ⟨ℓ, hℓ, hk⟩ := AddSubgroup.mem_coe_add_iff.1 hx
    rcases le_or_gt (dist (s, x) (t, y)) 1 with h1 | h1
    · have hd : dist (s, x - ℓ) (t, y - ℓ) = dist (s, x) (t, y) := by
        simp [Prod.dist_eq]
      have hy : y - ℓ ∈ cthickening 1 K := by
        refine mem_cthickening_of_dist_le _ (x - ℓ) _ _ hk ?_
        rw [dist_sub_right, dist_comm]
        exact (le_max_right _ _).trans h1
      have := hC.dist_le_mul (s, x - ℓ) ⟨hs, self_subset_cthickening K hk⟩ (t, y - ℓ) ⟨ht, hy⟩
      rw [← hper ℓ hℓ s hs, ← hper ℓ hℓ t ht, sub_add_cancel, sub_add_cancel, hd] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    · calc dist (f (s, x)) (f (t, y)) ≤ ‖f (s, x)‖ + ‖f (t, y)‖ := dist_le_norm_add_norm _ _
        _ ≤ 2 * M := by linarith [hM s hs x, hM t ht y]
        _ ≤ 2 * M * dist (s, x) (t, y) := le_mul_of_one_le_right (by positivity) h1.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  refine ⟨(max (C : ℝ) (2 * M)).toNNReal, LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
  rw [Real.coe_toNNReal _ (le_max_of_le_left C.coe_nonneg)]
  by_cases hp' : p.2 ∈ (Λ : Set E) + K
  · exact key p hp q hq hp'
  by_cases hq' : q.2 ∈ (Λ : Set E) + K
  · rw [dist_comm, dist_comm p]
    exact key q hq p hp hq'
  · have h0 (r : ℝ × E) (hr : r ∈ Icc a b ×ˢ (univ : Set E)) (hr' : r.2 ∉ (Λ : Set E) + K) :
        f r = 0 := by
      by_contra h
      exact hr' (hsupp r.1 hr.1 h)
    rw [h0 p hp hp', h0 q hq hq', dist_self]
    exact mul_nonneg (le_max_of_le_left C.coe_nonneg) dist_nonneg

end Periodic
