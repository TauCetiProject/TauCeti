/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.AlexandrovDiscrete

/-!
# Avoiding finitely many points, and dense sets near non-isolated points

In a `T1Space` the complement of a point is open (Mathlib's `isOpen_ne`). Intersecting finitely
many such complements and pulling back along a continuous map shows that the points where a
continuous map into a `T1Space` avoids finitely many given values form an open set
(`TauCeti.isOpen_forall_ne`). For instance, the real coordinates of the complex plane minus
finitely many points form an open subset of `ℝ × ℝ`.

Mathlib's `Dense.infinite` shows that a dense set in an infinite `T1Space` is infinite. This file
also gives the local version: a dense set meets every neighbourhood of a non-isolated point in
infinitely many points (`Dense.infinite_inter_of_mem_nhds`). For instance, a dense set of regular
values of a map to `ℂ` contains any number of values close to a given one.

Near a point `x` of a `T1Space`, no value is taken more often than `x` by a map on a finite set
(`Finset.eventually_card_filter_eq_le`): the other values form a finite, hence closed, set
avoiding `x`. For instance, near a knot of a knot sequence, no point is a knot of higher
multiplicity.

In a `T₁` space, if the neighbourhood filter of a set `C` is countably
generated, any basis of this filter contains a decreasing sequence that forms a basis and has
intersection `C` (`Filter.HasBasis.exists_antitone_iInter_eq`). If the sublevel sets `{f < ε}` of
a function `f` form a neighbourhood basis of a point of a `T₁` space, then `f` is positive outside
that point if its values are linearly ordered (`Filter.HasBasis.eq_of_apply_nonpos`).

In a compact `T₀` space every point specializes to a closed point
(`TauCeti.exists_specializes_isClosed_singleton`).

Finally, a disjoint union of `T₁` spaces is `T₁` (`Sum.t1Space`): each summand is a closed
embedding, so it carries the closed points of the summands to closed points.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- The points where a continuous map into a `T1Space` avoids finitely many values `c i` form an
open set. -/
theorem isOpen_forall_ne {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    [Finite ι] {f : X → Y} (hf : Continuous f) {c : ι → Y} :
    IsOpen {x : X | ∀ i, f x ≠ c i} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun _ ↦ isOpen_ne.preimage hf

/-- Every point of a compact `T₀` space specializes to a closed point. -/
theorem exists_specializes_isClosed_singleton {X : Type*} [TopologicalSpace X] [T0Space X]
    [CompactSpace X] (x : X) : ∃ y : X, x ⤳ y ∧ IsClosed ({y} : Set X) := by
  obtain ⟨y, hy, hcl⟩ := isClosed_closure.exists_closed_singleton
    ⟨x, subset_closure (mem_singleton x)⟩
  exact ⟨y, specializes_iff_mem_closure.mpr hy, hcl⟩

end TauCeti

/-- A dense set meets every neighbourhood of a non-isolated point of a `T1Space` in infinitely many
points. -/
theorem Dense.infinite_inter_of_mem_nhds {X : Type*} [TopologicalSpace X] [T1Space X]
    {s t : Set X} (hs : Dense s) {x : X} [(𝓝[≠] x).NeBot] (ht : t ∈ 𝓝 x) : (s ∩ t).Infinite := by
  intro hfin
  obtain ⟨y, hy⟩ := ((infinite_of_mem_nhds x (interior_mem_nhds.2 ht)).sdiff hfin).nonempty
  obtain ⟨z, hz, hzs⟩ := hs.inter_open_nonempty _ (isOpen_interior.sdiff hfin.isClosed) ⟨y, hy⟩
  exact hz.2 ⟨hzs, interior_subset hz.1⟩

open Finset in
/-- Near a point `x` of a `T1Space`, no value is taken more often than `x` by `f` on the finite
set `s`: the values of `f` on `s` other than `x` form a closed set avoiding `x`. -/
theorem Finset.eventually_card_filter_eq_le {ι X : Type*} [TopologicalSpace X] [T1Space X]
    [DecidableEq X] (s : Finset ι) (f : ι → X) (x : X) :
    ∀ᶠ y in 𝓝 x, #{j ∈ s | f j = y} ≤ #{j ∈ s | f j = x} := by
  have hx : x ∉ (({j ∈ s | f j ≠ x}.image f : Finset X) : Set X) := by simp
  filter_upwards [(Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds hx] with y hy
  rcases eq_or_ne y x with rfl | hne
  · exact le_rfl
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun j hj hjy => hy ?_)]
    · exact Nat.zero_le _
    · exact mem_image.2 ⟨j, mem_filter.2 ⟨hj, hjy ▸ hne⟩, hjy⟩

/-- In a `T₁` space, suppose the neighbourhood filter of `C` is countably generated.
From any basis `K` of this filter with predicate `p`, one can select a decreasing basis
`K (D n)` whose indices satisfy `p` and whose intersection is `C`. -/
theorem Filter.HasBasis.exists_antitone_iInter_eq {E ι : Type*} [TopologicalSpace E] [T1Space E]
    {C : Set E} [(𝓝ˢ C).IsCountablyGenerated] {p : ι → Prop} {K : ι → Set E}
    (hB : (𝓝ˢ C).HasBasis p K) :
    ∃ D : ℕ → ι, (𝓝ˢ C).HasAntitoneBasis (K ∘ D) ∧ (∀ n, p (D n)) ∧ ⋂ n, K (D n) = C := by
  obtain ⟨D, hD, hanti⟩ := hB.exists_antitone_subbasis
  refine ⟨D, hanti, hD, ?_⟩
  -- In a `T₁` space the kernel `nhdsKer C` of the neighbourhood filter of `C` is `C`.
  simpa only [iInter_true] using hanti.ker.symm.trans (nhdsKer_eq_of_t1Space C)

/-- If the sets `{f < ε}` with `ε > 0` form a neighbourhood basis of a point `x₀` of a `T₁` space,
then `f x ≤ 0` holds at most for `x = x₀`. -/
theorem Filter.HasBasis.eq_of_apply_nonpos {X α : Type*} [TopologicalSpace X] [T1Space X]
    [Zero α] [Preorder α] {f : X → α} {x₀ x : X}
    (hf : (𝓝 x₀).HasBasis (fun ε : α ↦ 0 < ε) fun ε ↦ {x | f x < ε}) (hx : f x ≤ 0) : x = x₀ :=
  (hf.specializes_iff.2 fun _ hε ↦ hx.trans_lt hε).eq

/-- A disjoint union of `T₁` spaces is `T₁`: the inclusions of the summands are closed maps, so
they send points to closed points. -/
instance Sum.t1Space {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T1Space X]
    [T1Space Y] : T1Space (X ⊕ Y) :=
  ⟨fun
    | .inl a => by simpa using isClosedMap_inl _ (isClosed_singleton (x := a))
    | .inr b => by simpa using isClosedMap_inr _ (isClosed_singleton (x := b))⟩
