/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Compact images under upper hemicontinuous correspondences

A correspondence `f : α → Set β` that is upper hemicontinuous on a compact set `K` and has compact
values there maps `K` to a compact set: `⋃ x ∈ K, f x` is compact
(`IsCompact.biUnion_of_upperHemicontinuousOn`). This is the set-valued analogue of
`IsCompact.image_of_continuousOn`; for a single-valued `f` the hypotheses say that `f` is
continuous on `K` (`upperHemicontinuousOn_singleton_iff`). No separation axiom is needed.

It is how parameter families of problems without uniqueness are handled: if the solution set of
each problem is compact and depends upper hemicontinuously on the parameter, then the solutions of
all the problems with parameters in a compact set form a compact set.

## References

* C. D. Aliprantis, K. C. Border, *Infinite Dimensional Analysis*, 3rd ed., Springer, 2006,
  Lemma 17.8.
-/

public section

open Set Filter Topology

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

/-- **The image of a compact set under an upper hemicontinuous correspondence with compact values
is compact.** If `f` is upper hemicontinuous on the compact set `K` and every `f x`, `x ∈ K`, is
compact, then `⋃ x ∈ K, f x` is compact. -/
theorem IsCompact.biUnion_of_upperHemicontinuousOn {f : α → Set β} {K : Set α}
    (hK : IsCompact K) (hf : UpperHemicontinuousOn f K) (hfK : ∀ x ∈ K, IsCompact (f x)) :
    IsCompact (⋃ x ∈ K, f x) := by
  classical
  refine isCompact_of_finite_subcover fun U hUo hKU => ?_
  -- Each value `f x` is covered by finitely many of the open sets.
  choose! t ht using fun x hx =>
    (hfK x hx).elim_finite_subcover U hUo ((subset_biUnion_of_mem hx).trans hKU)
  -- By upper hemicontinuity, so is every value `f x'` for `x'` near `x` in `K`, and finitely many
  -- such neighbourhoods cover `K`.
  obtain ⟨s, -, hKs⟩ := hK.elim_nhdsWithin_subcover (fun x => {x' | f x' ⊆ ⋃ i ∈ t x, U i})
    fun x hx => hf.forall_isOpen x hx _ (isOpen_biUnion fun i _ => hUo i) (ht x hx)
  refine ⟨s.biUnion t, iUnion₂_subset fun x hx y hy => ?_⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hKs hx)
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (hxz hy)
  exact mem_iUnion₂.2 ⟨i, Finset.mem_biUnion.2 ⟨z, hz, hi⟩, hyi⟩
