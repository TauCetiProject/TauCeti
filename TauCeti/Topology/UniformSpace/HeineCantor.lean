/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.Compact

/-!
# Uniform convergence of jointly continuous families on compact sets

Mathlib's `Continuous.tendstoUniformly` says that a jointly continuous family `Φ : α → β → γ`
tends uniformly to `Φ q` as the parameter tends to `q`, when `α` is weakly locally compact and `β`
is compact. On a compact subset `k` of `β`, no hypothesis on the parameter space is needed:
`Continuous.tendstoUniformlyOn_of_tendsto` follows from the transverse uniform continuity
`IsCompact.mem_uniformity_of_prod`. This applies, for instance, to parameters in an infinite
product such as `ℕ → ℂ`, which is not locally compact.

Joint continuity is only needed along the limiting fibre: if `Φ` is jointly continuous at every
point of `{q} × k`, then `Φ p` tends to `Φ q` uniformly on `k` as `p` tends to `q`
(`IsCompact.tendstoUniformlyOn_of_continuousAt`). Nothing is assumed about `Φ` at other parameters.

In metric form, a function `f` of `(p, y)` that is continuous at the points `(p, x p)` of a graph
over a compact set `K` is uniformly continuous there: `f (p, y)` is close to `f (p, x p)` whenever
`p ∈ K` and `y` is close to `x p`, uniformly in `p` (`IsCompact.exists_pos_forall_dist_lt`).

## Main results

* `Continuous.tendstoUniformlyOn_of_tendsto`: uniform convergence on compact sets along any
  convergent parameter family, for a jointly continuous family.
* `IsCompact.tendstoUniformlyOn_of_continuousAt`: uniform convergence on a compact set as the
  parameter tends to `q`, for a family jointly continuous at every point of the fibre over `q`.
* `IsCompact.exists_pos_forall_dist_lt`: uniform continuity in the fibre direction at a graph over
  a compact set.
* `IsCompact.tendstoUniformlyOn_of_continuousOn`: for a family jointly continuous on `s × k`,
  uniform convergence on the compact set `k` as the parameter tends to `q` within `s`.
* `IsCompact.eventually_forall_dist_lt_of_continuousOn`: for a family jointly continuous on
  `s × k`, closeness within any `δ > 0` on the compact set `k` near a parameter in `s`.
* `ContinuousOn.exists_dist_lt_uniformOn_right`: a single modulus for a jointly continuous
  family on a product of compact sets, uniform in the second variable.
-/

public section

open Filter Set Topology Uniformity

namespace Continuous

/-- A jointly continuous family `Φ` converges uniformly on a compact set `k` to `Φ q` along any
parameter family `p` tending to `q`. -/
theorem tendstoUniformlyOn_of_tendsto {α β γ ι : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [UniformSpace γ] {Φ : α → β → γ} (hΦ : Continuous (Function.uncurry Φ))
    {k : Set β} (hk : IsCompact k) {L : Filter ι} {p : ι → α} {q : α} (hp : Tendsto p L (𝓝 q)) :
    TendstoUniformlyOn (fun i => Φ (p i)) (Φ q) L k := by
  intro u hu
  obtain ⟨v, hv, hvu⟩ := hk.mem_uniformity_of_prod hΦ.continuousOn (mem_univ q)
    (symm_le_uniformity hu)
  rw [nhdsWithin_univ] at hv
  filter_upwards [hp hv] with i hi x hx
  exact hvu (p i) hi x hx

end Continuous

namespace IsCompact

/-- A family `Φ` converges uniformly on a compact set `k` to `Φ q` as the parameter tends to `q`,
as soon as it is jointly continuous at every point of `{q} × k`. -/
theorem tendstoUniformlyOn_of_continuousAt {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [UniformSpace γ] {Φ : α → β → γ} {k : Set β} (hk : IsCompact k) {q : α}
    (hΦ : ∀ x ∈ k, ContinuousAt (Function.uncurry Φ) (q, x)) :
    TendstoUniformlyOn Φ (Φ q) (𝓝 q) k := by
  intro u hu
  obtain ⟨v, hv, hvsymm, hvu⟩ := comp_symm_of_uniformity hu
  refine hk.eventually_forall_of_forall_eventually fun x hx ↦ ?_
  have hq : ContinuousAt (fun z : α × β ↦ Φ q z.2) (q, x) :=
    (hΦ x hx).comp (f := fun z : α × β ↦ (q, z.2)) (x := (q, x))
      (continuousAt_const.prodMk continuousAt_snd)
  filter_upwards [hq (mem_nhds_left _ hv), hΦ x hx (mem_nhds_left _ hv)] with z h₁ h₂
  exact hvu (SetRel.prodMk_mem_comp (hvsymm h₁) h₂)

/-- **Uniform continuity at a graph over a compact set.** Let `x` be continuous on a compact set
`K`, and let `f` be continuous at every point `(p, x p)` with `p ∈ K`. For every `ε > 0` there is
`δ > 0` such that `f (p, y)` is within `ε` of `f (p, x p)` for every `p ∈ K` and every `y` within
`δ` of `x p`. -/
theorem exists_pos_forall_dist_lt {α β γ : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    [PseudoMetricSpace γ] {K : Set α} (hK : IsCompact K) {x : α → β} (hx : ContinuousOn x K)
    {f : α × β → γ} (hf : ∀ p ∈ K, ContinuousAt f (p, x p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ K, ∀ y, dist y (x p) < δ → dist (f (p, y)) (f (p, x p)) < ε := by
  have hQ : IsCompact ((fun p ↦ (p, x p)) '' K) :=
    hK.image_of_continuousOn ((continuousOn_id' K).prodMk hx)
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.1 (hQ.uniformContinuousAt_of_continuousAt f
    (by rintro _ ⟨p, hp, rfl⟩; exact hf p hp) (Metric.dist_mem_uniformity hε))
  refine ⟨δ, hδ, fun p hp y hy ↦ ?_⟩
  have hd : dist (p, x p) (p, y) < δ := by
    rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
  rw [dist_comm]
  exact h hd (mem_image_of_mem _ hp)

/-- A family `f` jointly continuous on `s × k`, with `k` compact, converges uniformly on `k` to
`f q` as the parameter tends to `q` within `s`. -/
theorem tendstoUniformlyOn_of_continuousOn {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [UniformSpace γ] {f : α → β → γ} {s : Set α} {k : Set β}
    (hk : IsCompact k) (hf : ContinuousOn (Function.uncurry f) (s ×ˢ k)) {q : α} (hq : q ∈ s) :
    TendstoUniformlyOn f (f q) (𝓝[s] q) k := fun u hu ↦ by
  obtain ⟨v, hv, hvu⟩ := hk.mem_uniformity_of_prod hf hq (symm_le_uniformity hu)
  filter_upwards [hv] with p hp x hx using hvu p hp x hx

/-- **Uniform closeness near a parameter on a compact set.** Let `f` be jointly continuous on
`s × k` with `k` compact. For every `δ > 0`, the functions `f p` with `p ∈ s` near `q ∈ s` are
within `δ` of `f q` at every point of `k`. -/
theorem eventually_forall_dist_lt_of_continuousOn {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [PseudoMetricSpace γ] {f : α → β → γ} {s : Set α} {k : Set β}
    (hk : IsCompact k) (hf : ContinuousOn (Function.uncurry f) (s ×ˢ k)) {q : α} (hq : q ∈ s)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝[s] q, ∀ x ∈ k, dist (f p x) (f q x) < δ := by
  simpa only [dist_comm] using
    Metric.tendstoUniformlyOn_iff.1 (hk.tendstoUniformlyOn_of_continuousOn hf hq) δ hδ

end IsCompact

/-- If `f` is jointly continuous on a compact product, one modulus bounds its variation in the
first variable at every point of the second compact set. -/
theorem ContinuousOn.exists_dist_lt_uniformOn_right
    {D X Y : Type*} [PseudoMetricSpace D] [TopologicalSpace X] [PseudoMetricSpace Y]
    {s : Set D} {K : Set X} {f : D × X → Y} (hf : ContinuousOn f (s ×ˢ K))
    (hs : IsCompact s) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ s, ∀ u ∈ s, ∀ x ∈ K, dist t u < δ → dist (f (t, x)) (f (u, x)) < ε := by
  let U (q : D) : Set D := {t | ∀ x ∈ K, dist (f (t, x)) (f (q, x)) < ε / 2}
  have hU (q : D) (hq : q ∈ s) : U q ∈ 𝓝[s] q :=
    hK.eventually_forall_dist_lt_of_continuousOn (f := fun t x ↦ f (t, x)) hf hq (half_pos hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.uniformity_basis_dist.lebesgue_number_lemma_nhdsWithin'
    (U := fun q _ ↦ U q) hs hU
  refine ⟨δ, hδ, fun t ht u hu x hx htu ↦ ?_⟩
  obtain ⟨q, hq⟩ := hball t ht
  have ht' : t ∈ U q := hq ⟨show dist t t < δ by simpa only [dist_self] using hδ, ht⟩
  have hu' : u ∈ U q := hq ⟨show dist u t < δ by rwa [dist_comm], hu⟩
  calc
    _ ≤ dist (f (t, x)) (f (q, x)) + dist (f (u, x)) (f (q, x)) :=
      dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (ht' x hx) (hu' x hx)
    _ = ε := add_halves ε
