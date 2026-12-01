/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import TauCeti.Topology.UniformSpace.Compact

/-!
# Equicontinuity: tails, compact injections and chart pullbacks

Equicontinuity at a point is insensitive to finitely many members of a family, provided each of
them is continuous there (`equicontinuousAt_finite`). For a sequence `F : ℕ → X → α` this means
that equicontinuity at `x₀` of a tail `n ↦ F (n + N)` and continuity at `x₀` of the first `N`
members give equicontinuity at `x₀` of the whole sequence
(`TauCeti.equicontinuousAt_of_equicontinuousAt_add`). Local arguments often control a sequence
only from some index on, with the index depending on the point; this lemma assembles such local
control into equicontinuity of the original sequence.

Equicontinuity within a neighbourhood of `x₀` is equicontinuity at `x₀`
(`EquicontinuousWithinAt.equicontinuousAt`), as for continuity.

`EquicontinuousOn.of_injOn_comp` transfers equicontinuity through a continuous map injective
on a common compact image, using that such a map is uniformly inducing on the image
(`Continuous.isUniformInducing_of_injective`). Equicontinuity of maps read in the target
coordinates of an open partial homeomorphism pulls back to the corresponding part of its source
(`OpenPartialHomeomorph.equicontinuousOn_source_inter_preimage`).
-/

public section

open Filter Function Set Topology

variable {ι X α : Type*} [TopologicalSpace X] [UniformSpace α]

/-- A family equicontinuous at `x₀` within a neighbourhood of `x₀` is equicontinuous at `x₀`. -/
theorem EquicontinuousWithinAt.equicontinuousAt {F : ι → X → α} {S : Set X} {x₀ : X}
    (hF : EquicontinuousWithinAt F S x₀) (hS : S ∈ 𝓝 x₀) : EquicontinuousAt F x₀ := by
  rwa [EquicontinuousWithinAt, nhdsWithin_eq_nhds.2 hS] at hF

/-- Equicontinuity of a family composed with a continuous map injective on its common
compact image implies equicontinuity of the original family. -/
theorem EquicontinuousOn.of_injOn_comp {β : Type*} [UniformSpace β] [T2Space β]
    {u : ι → X → α} {f : α → β} {s : Set X} {K : Set α}
    (he : EquicontinuousOn (fun i ↦ f ∘ u i) s)
    (hK : IsCompact K) (hf : ContinuousOn f K) (hfi : InjOn f K)
    (hKmap : ∀ i, MapsTo (u i) s K) : EquicontinuousOn u s := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hf' : IsUniformInducing (f ∘ (Subtype.val : K → α)) :=
    hf.domRestrict.isUniformInducing_of_injective hfi.injective
  let uK (i : ι) (x : s) : K := ⟨u i x, hKmap i x.property⟩
  have hcomp : (fun i ↦ (f ∘ Subtype.val) ∘ uK i) = s.domRestrict ∘ (fun i ↦ f ∘ u i) := rfl
  have huK := hf'.equicontinuous_iff.2
    (hcomp ▸ (equicontinuous_restrict_iff (fun i ↦ f ∘ u i)).2 he)
  exact (equicontinuous_restrict_iff u).1 ((isUniformInducing_val K).equicontinuous_iff.1 huK)

/-- Pull equicontinuity of maps in chart coordinates back to the corresponding part
of the source of an open partial homeomorphism. -/
theorem OpenPartialHomeomorph.equicontinuousOn_source_inter_preimage {Y : Type*}
    [TopologicalSpace Y] (q : OpenPartialHomeomorph X Y) {u : ι → X → α} {W : Set Y}
    (he : EquicontinuousOn (fun i ↦ u i ∘ q.symm) W) :
    EquicontinuousOn u (q.source ∩ q ⁻¹' W) := by
  intro x hx R hR
  have h := he (q x) hx.2 R hR
  have hq := ((q.continuousOn.mono inter_subset_left) x hx).tendsto_nhdsWithin
    (show MapsTo q (q.source ∩ q ⁻¹' W) W from fun _ hy ↦ hy.2)
  filter_upwards [hq.eventually h, self_mem_nhdsWithin] with y hy hy' i
  simpa only [Function.comp_apply, q.left_inv hx.1, q.left_inv hy'.1] using hy i

namespace TauCeti

/-- A sequence of functions is equicontinuous at `x₀` if one of its tails `n ↦ F (n + N)` is,
and its first `N` members are continuous at `x₀`. -/
theorem equicontinuousAt_of_equicontinuousAt_add {F : ℕ → X → α} {x₀ : X} (N : ℕ)
    (hF : EquicontinuousAt (fun n ↦ F (n + N)) x₀) (hc : ∀ n < N, ContinuousAt (F n) x₀) :
    EquicontinuousAt F x₀ := by
  intro U hU
  have hfin : EquicontinuousAt (fun n : Fin N ↦ F n) x₀ :=
    equicontinuousAt_finite.2 fun n ↦ hc n n.isLt
  filter_upwards [hF U hU, hfin U hU] with x htail hhead n
  rcases lt_or_ge n N with hn | hn
  · exact hhead ⟨n, hn⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact htail k

end TauCeti
