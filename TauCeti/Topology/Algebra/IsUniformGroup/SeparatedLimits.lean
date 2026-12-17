/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Prod
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Limits of sums with independent indices

In a complete uniform additive commutative group, convergence of `u a + v b` as the
indices tend independently to nontrivial filters forces both summands to converge.
This separates the two ends of an ordered series indexed by the integers.
-/

public section

open Filter Topology

/-- If a sum with independent indices converges in a complete uniform additive commutative
group, both summands converge and their limits add to the given limit. -/
theorem Filter.Tendsto.exists_tendsto_add_prod {α β G : Type*} [AddCommGroup G] [UniformSpace G]
    [IsUniformAddGroup G] [CompleteSpace G] {l : Filter α} {k : Filter β} [NeBot l] [NeBot k]
    {u : α → G} {v : β → G} {w : G}
    (h : Tendsto (fun p : α × β ↦ u p.1 + v p.2) (l ×ˢ k) (𝓝 w)) :
    ∃ x y, Tendsto u l (𝓝 x) ∧ Tendsto v k (𝓝 y) ∧ x + y = w := by
  have hu : Cauchy (map u l) := by
    have hd := (h.comp ((tendsto_snd.comp tendsto_fst).prodMk tendsto_snd)).sub
      (h.comp ((tendsto_fst.comp tendsto_fst).prodMk tendsto_snd))
    simp only [Function.comp_apply, add_sub_add_right_eq_sub, sub_self] at hd
    rw [cauchy_map_iff', uniformity_eq_comap_nhds_zero G, tendsto_comap_iff,
      ← map_fst_prod (l ×ˢ l) k]
    exact tendsto_map'_iff.2 hd
  obtain ⟨x, hx⟩ := cauchy_map_iff_exists_tendsto.1 hu
  have hv : Tendsto v k (𝓝 (w - x)) := by
    have hv' := h.sub (hx.comp tendsto_fst)
    simp only [Function.comp_apply, add_sub_cancel_left] at hv'
    rw [← map_snd_prod l k]
    exact tendsto_map'_iff.2 hv'
  exact ⟨x, w - x, hx, hv, add_sub_cancel x w⟩
