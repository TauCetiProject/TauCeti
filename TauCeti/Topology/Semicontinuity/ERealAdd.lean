/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Topology.Instances.EReal

/-!
# Sums of lower semicontinuous extended-real functions: convergence and penalties

Facts about sums that involve lower semicontinuous functions with values in `[-∞, ∞]`.

* `LowerSemicontinuousAt.tendsto_of_tendsto_add`: if `f` and `g` are lower semicontinuous at `x`,
  `g x` is finite, and the values of `f + g` along `u → x` tend to `f x + g x`, then the values of
  `f` tend to `f x`: they cannot jump up, since the values of `g` cannot jump down.
* `LowerSemicontinuousAt.tendsto_of_eventually_le_add`: if `f` is lower semicontinuous at `x`,
  `a → x`, and the values of `f` along `a` are at most `g + η` with `g → f x` and real `η → 0`, then
  they tend to `f x`.
* `LowerSemicontinuousOn.exists_forall_mem_of_add_coe_mul_le`: the penalty method. If on a compact
  set the points with `d = 0` and `f ≤ c` lie in the open set `U`, then so do all points with
  `f + r d ≤ c`, for a sufficiently large penalty parameter `r`. In particular minimizers of
  `f + r d` satisfy the constraint `d = 0` approximately.
-/

public section

open Filter Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- Let `f` and `g` be lower semicontinuous at `x`, with `g x` finite. If `u` tends to `x` and
`f (u i) + g (u i)` tends to `f x + g x`, then `f (u i)` tends to `f x`. -/
theorem LowerSemicontinuousAt.tendsto_of_tendsto_add {ι : Type*} {l : Filter ι} {f g : X → EReal}
    {x : X} (hf : LowerSemicontinuousAt f x) (hg : LowerSemicontinuousAt g x) (hgb : g x ≠ ⊥)
    (hgt : g x ≠ ⊤) {u : ι → X} (hu : Tendsto u l (𝓝 x))
    (h : Tendsto (fun i ↦ f (u i) + g (u i)) l (𝓝 (f x + g x))) :
    Tendsto (fun i ↦ f (u i)) l (𝓝 (f x)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ hu.eventually (hf a ha), fun a ha ↦ ?_⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, (β : EReal) = g x := ⟨_, EReal.coe_toReal hgt hgb⟩
  obtain ⟨t, hαt, hta⟩ := EReal.exists_between_coe_real ha
  obtain ⟨s, hαs, hst⟩ := EReal.exists_between_coe_real hαt
  rw [EReal.coe_lt_coe_iff] at hst
  have h1 : ∀ᶠ i in l, f (u i) + g (u i) < (s : EReal) + β :=
    h.eventually_lt_const (hβ ▸ EReal.add_lt_add_right_coe hαs β)
  have h2 : ∀ᶠ i in l, ((β - (t - s) : ℝ) : EReal) < g (u i) :=
    hu.eventually (hg _ ((EReal.coe_lt_coe_iff.2 (by linarith)).trans_eq hβ))
  filter_upwards [h1, h2] with i hi1 hi2
  refine lt_of_not_ge fun hle ↦ hi1.not_ge ?_
  calc (s : EReal) + β = (t : EReal) + ((β - (t - s) : ℝ) : EReal) := by
        rw [← EReal.coe_add, ← EReal.coe_add]
        congr 1
        ring
    _ ≤ f (u i) + g (u i) := add_le_add (hta.le.trans hle) hi2.le

/-- Let `f` be lower semicontinuous at `x` and let `a` tend to `x`. If `f (a i) ≤ g i + η i`
eventually, where `g` tends to `f x` and the real numbers `η i` tend to `0`, then `f (a i)` tends to
`f x`. -/
theorem LowerSemicontinuousAt.tendsto_of_eventually_le_add {ι : Type*} {l : Filter ι}
    {f : X → EReal} {x : X} (hf : LowerSemicontinuousAt f x) {a : ι → X} (ha : Tendsto a l (𝓝 x))
    {g : ι → EReal} (hg : Tendsto g l (𝓝 (f x))) {η : ι → ℝ} (hη : Tendsto η l (𝓝 0))
    (h : ∀ᶠ i in l, f (a i) ≤ g i + (η i : EReal)) : Tendsto (fun i ↦ f (a i)) l (𝓝 (f x)) := by
  have h1 : Tendsto (fun i ↦ g i + (η i : EReal)) l (𝓝 (f x)) := by
    simpa [Function.comp_def] using (EReal.continuousAt_add (p := (f x, ((0 : ℝ) : EReal)))
      (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).tendsto.comp
        (hg.prodMk_nhds ((continuous_coe_real_ereal.tendsto 0).comp hη))
  exact tendsto_order.2 ⟨fun r hr ↦ ha.eventually (hf r hr),
    fun r hr ↦ (h1.eventually_lt_const hr).mp (h.mono fun i hi hlt ↦ hi.trans_lt hlt)⟩

/-- **The penalty method.** Let `f` be lower semicontinuous and never `⊥` on the compact set `K`,
let `d ≥ 0` be a continuous real function on `K`, and let the open set `U` contain the points of `K`
with `d x = 0` and `f x ≤ c`, for a real `c`. Then for some `r > 0` it contains all points of `K`
with `f x + r * d x ≤ c`. -/
theorem LowerSemicontinuousOn.exists_forall_mem_of_add_coe_mul_le {K U : Set X} {f : X → EReal}
    {d : X → ℝ} {c : ℝ} (hf : LowerSemicontinuousOn f K) (hK : IsCompact K)
    (hbot : ∀ x ∈ K, f x ≠ ⊥) (hd : ContinuousOn d K) (hd0 : ∀ x ∈ K, 0 ≤ d x) (hU : IsOpen U)
    (h : ∀ x ∈ K, d x = 0 → f x ≤ c → x ∈ U) :
    ∃ r > 0, ∀ x ∈ K, f x + ((r * d x : ℝ) : EReal) ≤ c → x ∈ U := by
  have hK' : IsCompact ((K ∩ f ⁻¹' Iic c) \ U) := (hf.isCompact_inter_preimage_Iic hK _).diff hU
  obtain ⟨m, hm⟩ := hf.exists_forall_coe_le hK hbot
  rcases ((K ∩ f ⁻¹' Iic c) \ U).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx hxc ↦ by_contra fun hxU ↦ ?_⟩
    have : f x ≤ c := (le_add_of_nonneg_right
      (EReal.coe_nonneg.2 (mul_nonneg one_pos.le (hd0 x hx)))).trans hxc
    exact he.subset ⟨⟨hx, this⟩, hxU⟩
  obtain ⟨x₀, ⟨⟨hx₀, hx₀c⟩, hx₀U⟩, hmin⟩ :=
    hK'.exists_isMinOn hne (hd.mono (sdiff_subset.trans inter_subset_left))
  have hδ : 0 < d x₀ := (hd0 x₀ hx₀).lt_of_ne' fun h0 ↦ hx₀U (h x₀ hx₀ h0 hx₀c)
  have hmc : m ≤ c := EReal.coe_le_coe_iff.1 ((hm x₀ hx₀).trans hx₀c)
  have hr : 0 < (c - m) / d x₀ + 1 := by have := sub_nonneg.2 hmc; positivity
  refine ⟨(c - m) / d x₀ + 1, hr, fun x hx hxc ↦ by_contra fun hxU ↦ ?_⟩
  have hfx : f x ≤ c :=
    (le_add_of_nonneg_right (EReal.coe_nonneg.2 (mul_nonneg hr.le (hd0 x hx)))).trans hxc
  have h1 := mul_le_mul_of_nonneg_left (isMinOn_iff.1 hmin x ⟨⟨hx, hfx⟩, hxU⟩) hr.le
  have h2 := EReal.coe_le_coe_iff.1 ((EReal.coe_add _ _).le.trans
    ((add_le_add_left (hm x hx) _).trans hxc))
  have h3 : ((c - m) / d x₀ + 1) * d x₀ = c - m + d x₀ := by field_simp
  linarith
