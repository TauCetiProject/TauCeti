/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# Uniform neighbourhoods of maps converging at both ends of a strip

Let `f` be continuous on a strip `ℝ × K`, with `K` compact, and converge uniformly on `K` as the
first variable tends to `-∞` and to `+∞`. The strip is not compact, but an open condition satisfied
by `f` and by its limits is satisfied by all maps in a uniform neighbourhood of `f`
(`TauCeti.exists_pos_forall_mem_of_isOpen_of_tendstoUniformlyOn`). The condition may involve the
value of `f` itself and a parameter in a compact set.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

/-- **Tube lemma for maps converging at both ends.** Let `f` be continuous on `ℝ × K`, with `K`
compact, and converge to `gm` and `gp` as `s → -∞` and `s → ∞`, uniformly on `K`. Let `I` be a
compact set of parameters. If an open set `U` contains `(t, y, y)` for all `t ∈ I` and all values
`y` on `K` of `f`, `gm` and `gp`, then there is `δ > 0` such that `U` contains
`(t, f (s, x), k)` for all `t ∈ I`, `x ∈ K` and all `k` within `δ` of `f (s, x)`. -/
theorem exists_pos_forall_mem_of_isOpen_of_tendstoUniformlyOn {X Y E : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace E] {K : Set X} (hK : IsCompact K) {f : ℝ × X → E}
    (hf : ContinuousOn f (univ ×ˢ K)) {gm gp : X → E}
    (hm : TendstoUniformlyOn (fun s x ↦ f (s, x)) gm atBot K)
    (hp : TendstoUniformlyOn (fun s x ↦ f (s, x)) gp atTop K) {U : Set (Y × E × E)}
    (hU : IsOpen U) {I : Set Y} (hI : IsCompact I)
    (hfU : ∀ t ∈ I, ∀ s, ∀ x ∈ K, (t, f (s, x), f (s, x)) ∈ U)
    (hmU : ∀ t ∈ I, ∀ x ∈ K, (t, gm x, gm x) ∈ U) (hpU : ∀ t ∈ I, ∀ x ∈ K, (t, gp x, gp x) ∈ U) :
    ∃ δ > 0, ∀ t ∈ I, ∀ s, ∀ x ∈ K, ∀ k, dist k (f (s, x)) < δ → (t, f (s, x), k) ∈ U := by
  have hd : Continuous fun q : Y × E ↦ (q.1, q.2, q.2) := by fun_prop
  -- The limits are continuous, as uniform limits of the continuous slices of `f`.
  have hslice : ∀ s, ContinuousOn (fun x ↦ f (s, x)) K := fun s ↦
    hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨mem_univ _, hx⟩
  have hgm : ContinuousOn gm K := hm.continuousOn (.of_forall hslice)
  have hgp : ContinuousOn gp K := hp.continuousOn (.of_forall hslice)
  -- Near the values on a compact set of a continuous map, all of which satisfy the condition.
  have key {Z : Type _} [TopologicalSpace Z] {A : Set Z} (hA : IsCompact A) {g : Z → E}
      (hg : ContinuousOn g A) (hgU : ∀ t ∈ I, ∀ z ∈ A, (t, g z, g z) ∈ U) :
      ∃ δ > 0, ∀ t ∈ I, ∀ z ∈ A, ∀ y k, dist y (g z) < δ → dist k (g z) < δ → (t, y, k) ∈ U := by
    obtain ⟨δ, hδ, h⟩ := ((hI.prod (hA.image_of_continuousOn hg)).image hd)
      |>.exists_thickening_subset_open hU <| by
        rintro _ ⟨⟨t, _⟩, ⟨ht, z, hz, rfl⟩, rfl⟩
        exact hgU t ht z hz
    refine ⟨δ, hδ, fun t ht z hz y k hy hk ↦ h (mem_thickening_iff.2
      ⟨(t, g z, g z), ⟨(t, g z), ⟨ht, mem_image_of_mem g hz⟩, rfl⟩, ?_⟩)⟩
    rw [Prod.dist_eq, Prod.dist_eq, dist_self]
    exact max_lt hδ (max_lt hy hk)
  obtain ⟨δ₁, hδ₁, h₁⟩ := key hK hgm hmU
  obtain ⟨δ₂, hδ₂, h₂⟩ := key hK hgp hpU
  obtain ⟨S₁, hS₁⟩ := hm.exists_forall_dist_lt_atBot (ε := δ₁ / 2) (by positivity)
  obtain ⟨S₂, hS₂⟩ := hp.exists_forall_dist_lt_atTop (ε := δ₂ / 2) (by positivity)
  obtain ⟨δ₃, hδ₃, h₃⟩ := key ((isCompact_Icc (a := -S₁) (b := S₂)).prod hK)
    (hf.mono (prod_mono (subset_univ _) subset_rfl)) fun t ht z hz ↦ hfU t ht z.1 z.2 hz.2
  refine ⟨min (min (δ₁ / 2) (δ₂ / 2)) δ₃, by positivity, fun t ht s x hx k hk ↦ ?_⟩
  obtain ⟨hk₁₂, hk₃⟩ := lt_min_iff.1 hk
  obtain ⟨hk₁, hk₂⟩ := lt_min_iff.1 hk₁₂
  rcases lt_or_ge s (-S₁) with hs | hs
  · have h := hS₁ s hs x hx
    rw [dist_comm] at h
    exact h₁ t ht x hx _ _ (by linarith) (by linarith [dist_triangle k (f (s, x)) (gm x)])
  rcases lt_or_ge S₂ s with hs' | hs'
  · have h := hS₂ s hs' x hx
    rw [dist_comm] at h
    exact h₂ t ht x hx _ _ (by linarith) (by linarith [dist_triangle k (f (s, x)) (gp x)])
  · exact h₃ t ht (s, x) ⟨⟨hs, hs'⟩, hx⟩ _ _ (by rwa [dist_self]) hk₃

end TauCeti
