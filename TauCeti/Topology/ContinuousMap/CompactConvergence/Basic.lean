/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Families of maps for compact convergence

For a topological space `X` and a uniform space `E`, the continuous maps `C(X, E)` carry the
uniformity of compact convergence (`ContinuousMap.compactConvergenceUniformSpace`). This file
shows that a totally bounded family of continuous maps takes totally bounded sets of values on
each compact subset of `X`. For a seminormed group target this bounds the norms of the whole
family on each compact set at once, which is how relatively compact families of continuous maps
are shown to be locally bounded.

The proof adapts the finite-cover argument behind Mathlib's `TotallyBounded.isBounded` to compact
convergence: finitely many maps approximate the whole family uniformly on `K`, and each of them
has a compact, hence totally bounded, image of `K`.

In the other direction, a family of maps `X → E` that depends locally uniformly on its
parameter on a set `s ⊆ X` gives a continuous family of restrictions in `C(s, E)`.

## Main results

* `TotallyBounded.biUnion_image`: if `A ⊆ C(X, E)` is totally bounded and
  `K ⊆ X` is compact, then the set `⋃ g ∈ A, g '' K` of all values on `K` is totally bounded.
* `ContinuousMap.continuous_of_forall_tendstoLocallyUniformlyOn`: a family of maps whose
  restrictions to `s` are continuous, and which depends locally uniformly on its parameter on `s`,
  is continuous as a family in `C(s, E)`.
* `ContinuousMap.exists_tendsto_of_tendstoLocallyUniformlyOn`: if maps whose restrictions to `s` are
  continuous converge locally uniformly on `s`, their restrictions converge in `C(s, E)`.
-/

public section

open Set Topology Uniformity

namespace TotallyBounded

variable {X E : Type*} [TopologicalSpace X] [UniformSpace E]

/-- The values on a compact set `K` of a totally bounded family `A` of continuous maps, for the
uniformity of compact convergence, form a totally bounded set. -/
theorem biUnion_image {A : Set C(X, E)} (hA : TotallyBounded A) {K : Set X}
    (hK : IsCompact K) : TotallyBounded (⋃ g ∈ A, g '' K) := by
  intro V hV
  obtain ⟨W, hW, hWV⟩ := comp_mem_uniformity_sets hV
  -- Finitely many maps `g ∈ t` approximate every member of `A` within `W`, uniformly on `K`.
  obtain ⟨t, ht, hAt⟩ :=
    ContinuousMap.hasBasis_compactConvergenceUniformity.totallyBounded_iff.mp hA (K, W) ⟨hK, hW⟩
  -- Their values on `K` form a compact, hence totally bounded, set.
  obtain ⟨s, hs, hts⟩ :=
    (ht.isCompact_biUnion fun g _ => hK.image g.continuous).totallyBounded W hW
  refine ⟨s, hs, iUnion₂_subset fun f hf => ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨g, hg, hfg⟩ := mem_iUnion₂.mp (hAt hf)
  obtain ⟨y, hy, hgy⟩ := mem_iUnion₂.mp (hts (mem_biUnion hg (mem_image_of_mem g hx)))
  exact mem_biUnion hy (hWV (SetRel.prodMk_mem_comp (hfg x hx) hgy))

end TotallyBounded

/-- **Locally uniform dependence on a parameter gives a continuous family of maps.** Let the maps
`F a ∈ C(s, E)` be the restrictions to a set `s ⊆ X` of maps `g a : X → E`, for `a` in a topological
space `A`. If `g a' → g a` locally uniformly on `s` as `a' → a`, for every `a`, then `F` is
continuous for the topology of compact convergence. -/
theorem ContinuousMap.continuous_of_forall_tendstoLocallyUniformlyOn {A X E : Type*}
    [TopologicalSpace A] [TopologicalSpace X] [UniformSpace E] {s : Set X} {F : A → C(s, E)}
    {g : A → X → E} (hF : ∀ a (x : s), F a x = g a x)
    (hg : ∀ a, TendstoLocallyUniformlyOn g (g a) (𝓝 a) s) : Continuous F :=
  continuous_iff_continuousAt.2 fun a ↦ tendsto_of_tendstoLocallyUniformly <|
    ((tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.1 (hg a)).congr
      fun a' x ↦ (hF a' x).symm).congr_right fun x ↦ (hF a x).symm

/-- **Locally uniform limits on a set as limits of continuous maps.** Let `f k ∈ C(s, E)` be the
restrictions to `s` of maps `w k : X → E` which converge to `v` locally uniformly on `s`. Then the
restriction of `v` to `s` is continuous, and the `f k` converge to it for compact convergence. -/
theorem ContinuousMap.exists_tendsto_of_tendstoLocallyUniformlyOn {X E ι : Type*}
    [TopologicalSpace X] [UniformSpace E] {s : Set X} {l : Filter ι} [l.NeBot] {f : ι → C(s, E)}
    {w : ι → X → E} (hfw : ∀ k (x : s), f k x = w k x) {v : X → E}
    (h : TendstoLocallyUniformlyOn w v l s) :
    ∃ g : C(s, E), (∀ x : s, g x = v x) ∧ Filter.Tendsto f l (𝓝 g) := by
  have h' : TendstoLocallyUniformly (fun k x ↦ f k x) (v ∘ ((↑) : s → X)) l :=
    (tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.1 h).congr
      fun k x ↦ (hfw k x).symm
  exact ⟨⟨_, h'.continuous (.of_forall fun k ↦ (f k).continuous)⟩, fun _ ↦ rfl,
    tendsto_of_tendstoLocallyUniformly h'⟩
