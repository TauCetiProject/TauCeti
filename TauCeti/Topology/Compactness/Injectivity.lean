/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Topology.SeparatedMap

/-!
# Compactness and local injectivity

For a map continuous on a compact set with Hausdorff target, local injectivity in the
relative topology makes the distinct equal-image pairs compact. This supplies the compact
collision set used to attain a first collision radius.

In a family of maps `x ↦ φ (p, x)` indexed by `p`, local injectivity of the map
`(p, x) ↦ (p, φ (p, x))` together with injectivity of one slice on a compact set `L` gives
injectivity on `L` of the nearby slices: near the diagonal of `L × L` local injectivity separates
the points, away from it continuity does, and compactness of `L × L` makes this uniform. The same
argument applies to any compact set of pairs in place of `L × L`, and to families of maps indexed by
any filter which converge jointly in the point.

## Main results

* `IsCompact.isCompact_setOf_apply_eq_and_ne`: compactness of distinct equal-image pairs
  after restriction to a compact set.
* `IsCompact.eventually_forall_eq_of_tendsto`: if the maps `u i` converge to `u₀` along a filter,
  jointly in the point, and the only pairs in a compact set `Q ⊆ M × M` with equal images under
  `u₀` are diagonal pairs near which the coincidences of the `u i` are diagonal, the same holds for
  the `u i` with `i` near the filter.
* `IsCompact.eventually_forall_eq_of_injOn_fst_prodMk`: if the only pairs in a compact set
  `Q ⊆ M × M` with equal images under one slice are diagonal pairs where
  `(p, x) ↦ (p, φ (p, x))` is locally injective, the same holds for the nearby slices.
* `TauCeti.eventually_injOn_of_injOn_fst_prodMk`: injectivity on a compact set persists near a
  slice where `φ : P × M → N` is continuous and `(p, x) ↦ (p, φ (p, x))` is locally injective.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 1.36.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Set Filter
open scoped Topology

namespace IsCompact

/-- For a map continuous on a compact set and locally injective in its relative topology,
the distinct equal-image pairs in that set form a compact set. The target is Hausdorff. -/
theorem isCompact_setOf_apply_eq_and_ne
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
    {K : Set E} (hK : IsCompact K) {f : E → X} (hf : ContinuousOn f K)
    (hinj : ∀ x ∈ K, ∃ U ∈ 𝓝[K] x, InjOn f U) :
    IsCompact {z : E × E | z.1 ∈ K ∧ z.2 ∈ K ∧ f z.1 = f z.2 ∧ z.1 ≠ z.2} := by
  have hc : Continuous (K.domRestrict f) := continuousOn_iff_continuous_domRestrict.mp hf
  have hi : IsLocallyInjective (K.domRestrict f) := by
    rw [isLocallyInjective_iff_nhds]
    intro x
    obtain ⟨U, hU, hUi⟩ := hinj x x.property
    exact ⟨Subtype.val ⁻¹' U, preimage_coe_mem_nhds_subtype.mpr hU,
      fun _ hv _ hw he ↦ Subtype.ext (hUi hv hw he)⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcompact := (hi.isClosed_setOf_apply_eq_and_ne hc).isCompact.image
    (continuous_subtypeVal.prodMap continuous_subtypeVal)
  convert hcompact using 1
  ext z
  constructor
  · rintro ⟨hv, hw, he, hne⟩
    exact ⟨(⟨z.1, hv⟩, ⟨z.2, hw⟩),
      ⟨he, fun h ↦ hne (congrArg Subtype.val h)⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.1.property, w.2.property, hw.1,
      fun h ↦ hw.2 (Subtype.ext h)⟩

end IsCompact

namespace TauCeti

open Function

/-- **Coincidences do not appear in convergent families away from old ones.** Let `u i : M → N`,
with `N` Hausdorff, be maps indexed by a filter `l`, and let `Q` be a compact set of pairs such that
`u i x'` converges to `u₀ x` as `i` tends to `l` and `x'` to `x`, for both components `x` of every
pair of `Q`. Suppose that every `(x, y) ∈ Q` with `u₀ x = u₀ y` is a diagonal pair near which the
coincidences of the `u i` are diagonal: for `i` near `l` and `(x', y')` near `(x, y)`,
`u i x' = u i y'` implies `x' = y'`. Then for `i` near `l` every `(x, y) ∈ Q` with `u i x = u i y`
is diagonal. -/
theorem _root_.IsCompact.eventually_forall_eq_of_tendsto {ι M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [T2Space N] {l : Filter ι} {u : ι → M → N} {u₀ : M → N}
    {Q : Set (M × M)} (hQ : IsCompact Q)
    (hu : ∀ q ∈ Q, Tendsto (fun z : ι × M ↦ u z.1 z.2) (l ×ˢ 𝓝 q.1) (𝓝 (u₀ q.1)) ∧
      Tendsto (fun z : ι × M ↦ u z.1 z.2) (l ×ˢ 𝓝 q.2) (𝓝 (u₀ q.2)))
    (h₀ : ∀ q ∈ Q, u₀ q.1 = u₀ q.2 → q.1 = q.2 ∧
      ∀ᶠ z : ι × (M × M) in l ×ˢ 𝓝 q, u z.1 z.2.1 = u z.1 z.2.2 → z.2.1 = z.2.2) :
    ∀ᶠ i in l, ∀ q ∈ Q, u i q.1 = u i q.2 → q.1 = q.2 := by
  -- Near a coincidence of `u₀` use the hypothesis; elsewhere use convergence. Then use
  -- compactness.
  have h : {z : ι × (M × M) | u z.1 z.2.1 = u z.1 z.2.2 → z.2.1 = z.2.2} ∈ l ×ˢ 𝓝ˢ Q := by
    refine hQ.mem_prod_nhdsSet_of_forall fun ⟨x, y⟩ hq ↦ ?_
    by_cases hxy : u₀ x = u₀ y
    · exact (h₀ _ hq hxy).2
    have hx := (hu _ hq).1.comp (tendsto_id.prodMap (continuousAt_fst (p := (x, y))).tendsto)
    have hy := (hu _ hq).2.comp (tendsto_id.prodMap (continuousAt_snd (p := (x, y))).tendsto)
    filter_upwards [(hx.prodMk_nhds hy).eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds hxy)] with z hz heq
    exact absurd heq hz
  exact (Eventually.curry h).mono fun i hi q hq ↦ hi.self_of_nhdsSet q hq

/-- **Coincidences do not appear in families away from old ones.** Let `φ : P × M → N`, with `N`
Hausdorff, and let `Q` be a compact set of pairs such that `φ` is continuous at `(p₀, x)` and
`(p₀, y)` for every `(x, y) ∈ Q`. Suppose that every `(x, y) ∈ Q` with `φ (p₀, x) = φ (p₀, y)` is a
diagonal pair `x = y` such that `(p, x) ↦ (p, φ (p, x))` is injective on a neighbourhood of
`(p₀, x)`. Then for `p` near `p₀` every `(x, y) ∈ Q` with `φ (p, x) = φ (p, y)` is diagonal. -/
theorem _root_.IsCompact.eventually_forall_eq_of_injOn_fst_prodMk {P M N : Type*}
    [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace N] [T2Space N] {φ : P × M → N}
    {p₀ : P} {Q : Set (M × M)} (hQ : IsCompact Q)
    (hφc : ∀ q ∈ Q, ContinuousAt φ (p₀, q.1) ∧ ContinuousAt φ (p₀, q.2))
    (h₀ : ∀ q ∈ Q, φ (p₀, q.1) = φ (p₀, q.2) →
      q.1 = q.2 ∧ ∃ t ∈ 𝓝 (p₀, q.1), InjOn (fun z : P × M ↦ (z.1, φ z)) t) :
    ∀ᶠ p in 𝓝 p₀, ∀ q ∈ Q, φ (p, q.1) = φ (p, q.2) → q.1 = q.2 := by
  -- This is the family `p ↦ φ (p, ·)` over the filter `𝓝 p₀`, where `𝓝 p₀ ×ˢ 𝓝 x = 𝓝 (p₀, x)`.
  refine hQ.eventually_forall_eq_of_tendsto (u := fun p x ↦ φ (p, x)) (u₀ := fun x ↦ φ (p₀, x))
    (fun q hq ↦ ?_) fun ⟨x, y⟩ hq h ↦ ?_
  · rw [← nhds_prod_eq, ← nhds_prod_eq]
    exact hφc q hq
  obtain ⟨rfl : x = y, t, ht, htinj⟩ := h₀ _ hq h
  refine ⟨rfl, ?_⟩
  rw [← nhds_prod_eq]
  have h₁ : Tendsto (fun z : P × (M × M) ↦ (z.1, z.2.1)) (𝓝 (p₀, (x, x))) (𝓝 (p₀, x)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto (p₀, (x, x))
  have h₂ : Tendsto (fun z : P × (M × M) ↦ (z.1, z.2.2)) (𝓝 (p₀, (x, x))) (𝓝 (p₀, x)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto (p₀, (x, x))
  filter_upwards [h₁ ht, h₂ ht] with z hz₁ hz₂ heq
  exact congrArg Prod.snd (htinj hz₁ hz₂ (Prod.ext rfl heq))

/-- **Injectivity on a compact set persists in families.** Let `φ : P × M → N`, with `N`
Hausdorff, be continuous at every point of `{p₀} × L` for a compact set `L ⊆ M`, and let
`(p, x) ↦ (p, φ (p, x))` be injective on a neighbourhood of every such point. If the slice
`x ↦ φ (p₀, x)` is injective on `L`, then so is every slice `x ↦ φ (p, x)` for `p` near `p₀`. -/
theorem eventually_injOn_of_injOn_fst_prodMk {P M N : Type*} [TopologicalSpace P]
    [TopologicalSpace M] [TopologicalSpace N] [T2Space N] {φ : P × M → N} {p₀ : P} {L : Set M}
    (hL : IsCompact L) (hφc : ∀ x ∈ L, ContinuousAt φ (p₀, x))
    (hloc : ∀ x ∈ L, ∃ t ∈ 𝓝 (p₀, x), InjOn (fun z : P × M ↦ (z.1, φ z)) t)
    (hinj : InjOn (fun x ↦ φ (p₀, x)) L) :
    ∀ᶠ p in 𝓝 p₀, InjOn (fun x ↦ φ (p, x)) L :=
  ((hL.prod hL).eventually_forall_eq_of_injOn_fst_prodMk
    (fun _ hq ↦ ⟨hφc _ hq.1, hφc _ hq.2⟩)
    fun _ hq h ↦ ⟨hinj hq.1 hq.2 h, hloc _ hq.1⟩).mono
      fun _ hp x hx y hy hxy ↦ hp (x, y) ⟨hx, hy⟩ hxy

end TauCeti
