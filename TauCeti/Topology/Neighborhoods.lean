/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Continuous
public import Mathlib.Topology.Neighborhoods
public import Mathlib.Topology.Order
import Mathlib.Order.Filter.Finite

/-!
# Neighbourhoods of finite sets and finite intersections of neighbourhoods

Let `ν : Set α → ℕ∞` be monotone, zero on `∅` and subadditive, `ν (A ∪ B) ≤ ν A + ν B`, such as
an index in the sense of Lusternik and Schnirelmann. If every point of a set `K` has a
neighbourhood of index at most `1`, then `K` has an open neighbourhood whose index is at most the
number of points of `K` (`Set.exists_isOpen_superset_le_encard`): for finite `K`, take the union
of the interiors of those neighbourhoods; for infinite `K`, take `univ`.

Points close enough to `w` lie in a neighbourhood `U` of `w` and are carried by finitely many maps
continuous at `w` into given neighbourhoods of the images of `w`
(`TauCeti.inter_iInter_preimage_mem_nhds`).

If, for `t` near a filter `l`, the points `v'` with `P t v'`, `v' ∈ Nv` and `Φ t v' ∈ Nw` are
exactly `u t`, for neighbourhoods `Nv` and `Nw` of the limits of `u t` and `Φ t (u t)`, the same
holds with open neighbourhoods eventually containing `u t` and `Φ t (u t)`
(`TauCeti.exists_isOpen_eventually_eq_of_eventually_eq_singleton`).

Let `f` be continuous at `x` and `C` a closed set. Near `x`, a property `p` holds at the points that
`f` maps into `C` and a property `q` at the others, if `p` holds near `x` when `f x ∈ C`, and `q`
holds near `x` unless `f x` is interior to `C`
(`ContinuousAt.eventually_mem_imp_and_notMem_imp`).

The open sets of the topology `TopologicalSpace.mkOfNhds n` are the sets that belong to `n a` for
each of their points `a` (`TopologicalSpace.isOpen_mkOfNhds_iff`).

## Main results

* `Set.exists_isOpen_superset_le_encard`: a set whose points have neighbourhoods of index at most
  `1` has an open neighbourhood of index at most its cardinality.
* `TauCeti.inter_iInter_preimage_mem_nhds`: a neighbourhood of `w` intersected with the preimages
  of neighbourhoods under finitely many maps continuous at `w` is a neighbourhood of `w`.
* `TauCeti.exists_isOpen_eventually_eq_of_eventually_eq_singleton`: an eventual singleton
  characterisation within neighbourhoods holds within open neighbourhoods.
* `ContinuousAt.eventually_mem_imp_and_notMem_imp`: one property holds near a point over a closed
  set, and another property over its complement.
* `TopologicalSpace.isOpen_mkOfNhds_iff`: the open sets of a topology defined by filters.
-/

public section

open Set Topology

variable {α : Type*} [TopologicalSpace α]

/-- Let `ν : Set α → ℕ∞` be monotone, zero on `∅` and subadditive. A set `K` whose points each
have a neighbourhood of index at most `1` has an open neighbourhood whose index is at most the
cardinality of `K`. -/
theorem Set.exists_isOpen_superset_le_encard (K : Set α)
    {ν : Set α → ℕ∞} (hmono : Monotone ν) (hempty : ν ∅ = 0)
    (hunion : ∀ A B, ν (A ∪ B) ≤ ν A + ν B) (hloc : ∀ x ∈ K, ∃ V ∈ 𝓝 x, ν V ≤ 1) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ν U ≤ K.encard := by
  obtain hK | hK := K.finite_or_infinite
  · induction K, hK using Set.Finite.induction_on with
    | empty => exact ⟨∅, isOpen_empty, subset_rfl, by simp [hempty]⟩
    | @insert a s ha _ ih =>
      obtain ⟨U, hUo, hsU, hU⟩ := ih fun x hx ↦ hloc x (mem_insert_of_mem a hx)
      obtain ⟨V, hV, hνV⟩ := hloc a (mem_insert a s)
      refine ⟨interior V ∪ U, isOpen_interior.union hUo,
        insert_subset (Or.inl (mem_interior_iff_mem_nhds.2 hV)) (hsU.trans subset_union_right), ?_⟩
      calc ν (interior V ∪ U) ≤ ν (interior V) + ν U := hunion _ _
        _ ≤ 1 + s.encard := add_le_add ((hmono interior_subset).trans hνV) hU
        _ = (insert a s).encard := by rw [encard_insert_of_notMem ha, add_comm]
  · exact ⟨univ, isOpen_univ, subset_univ K, by simp [hK.encard_eq]⟩

/-- Let `f` be continuous at `x`, and let `C` be a closed set. If `p` holds near `x` when `f x ∈ C`,
and `q` holds near `x` when `f x` is not interior to `C`, then near `x` the property `p` holds at
the points that `f` maps into `C`, and `q` at the points that `f` maps outside `C`. -/
theorem ContinuousAt.eventually_mem_imp_and_notMem_imp {β : Type*} [TopologicalSpace β]
    {f : α → β} {x : α} (hf : ContinuousAt f x) {C : Set β} (hC : IsClosed C) {p q : α → Prop}
    (hp : f x ∈ C → ∀ᶠ y in 𝓝 x, p y) (hq : f x ∉ interior C → ∀ᶠ y in 𝓝 x, q y) :
    ∀ᶠ y in 𝓝 x, (f y ∈ C → p y) ∧ (f y ∉ C → q y) := by
  refine Filter.Eventually.and ?_ ?_
  · by_cases hx : f x ∈ C
    · exact (hp hx).mono fun _ h _ ↦ h
    · exact (hf.eventually_mem (hC.isOpen_compl.mem_nhds hx)).mono fun _ h h' ↦ (h h').elim
  · by_cases hx : f x ∈ interior C
    · exact (hf.eventually_mem (isOpen_interior.mem_nhds hx)).mono
        fun _ h h' ↦ (h' (interior_subset h)).elim
    · exact (hq hx).mono fun _ h _ ↦ h

/-- A set is open for the topology defined by a family of filters `n` if and only if it belongs to
`n a` for each of its points `a`. The filters `n a` need not be the neighbourhood filters of this
topology; for that see `TopologicalSpace.nhds_mkOfNhds`. -/
theorem TopologicalSpace.isOpen_mkOfNhds_iff {β : Type*} {n : β → Filter β} {s : Set β} :
    IsOpen[.mkOfNhds n] s ↔ ∀ a ∈ s, s ∈ n a :=
  isOpen_mk

namespace TauCeti

/-- Points close enough to `w` lie in the neighbourhood `U` of `w` and are carried by each of
finitely many maps `g j`, continuous at `w`, into the neighbourhood `N j` of `g j w`. -/
theorem inter_iInter_preimage_mem_nhds {α ι : Type*} {β : ι → Type*} [TopologicalSpace α]
    [∀ j, TopologicalSpace (β j)] [Finite ι] {g : ∀ j, α → β j} {w : α}
    (hg : ∀ j, ContinuousAt (g j) w) {U : Set α} {N : ∀ j, Set (β j)} (hU : U ∈ 𝓝 w)
    (hN : ∀ j, N j ∈ 𝓝 (g j w)) : U ∩ ⋂ j, g j ⁻¹' N j ∈ 𝓝 w :=
  Filter.inter_mem hU <| Filter.iInter_mem.2 fun j ↦ (hg j).preimage_mem_nhds (hN j)

open Filter in
/-- **Gluing data with open neighbourhoods.** If `u t → v` and `Φ t (u t) → w` along `l`, and for
`t` near `l` the points `v'` with `P t v'`, `v' ∈ Nv` and `Φ t v' ∈ Nw`, for neighbourhoods `Nv` of
`v` and `Nw` of `w`, are exactly `u t`, then the same holds with open neighbourhoods `Ov` and `Ow`,
which eventually contain `u t` and `Φ t (u t)`. -/
theorem exists_isOpen_eventually_eq_of_eventually_eq_singleton {Y Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] {α : Type*} {l : Filter α} {P : α → Y → Prop}
    {Φ : α → Y → Z} {u : α → Y} {v : Y} {w : Z}
    (hu : Tendsto u l (𝓝 v)) (hu' : Tendsto (fun t ↦ Φ t (u t)) l (𝓝 w)) {Nv : Set Y}
    {Nw : Set Z} (hNv : Nv ∈ 𝓝 v) (hNw : Nw ∈ 𝓝 w)
    (hsing : ∀ᶠ t in l, {v' | P t v' ∧ v' ∈ Nv ∧ Φ t v' ∈ Nw} = {u t}) :
    ∃ (Ov : Set Y) (Ow : Set Z), IsOpen Ov ∧ IsOpen Ow ∧ (v, w) ∈ Ov ×ˢ Ow ∧ ∀ᶠ t in l, P t (u t) ∧
      u t ∈ Ov ∧ Φ t (u t) ∈ Ow ∧ ∀ v', P t v' → v' ∈ Ov → Φ t v' ∈ Ow → v' = u t := by
  have hv := mem_interior_iff_mem_nhds.2 hNv
  have hw := mem_interior_iff_mem_nhds.2 hNw
  refine ⟨interior Nv, interior Nw, isOpen_interior, isOpen_interior, ⟨hv, hw⟩, ?_⟩
  filter_upwards [hsing, hu.eventually (isOpen_interior.mem_nhds hv),
    hu'.eventually (isOpen_interior.mem_nhds hw)] with t hst hut hut'
  have hmem : u t ∈ {v' | P t v' ∧ v' ∈ Nv ∧ Φ t v' ∈ Nw} := hst ▸ mem_singleton _
  refine ⟨hmem.1, hut, hut', fun v' hv' hvO hwO ↦ ?_⟩
  have : v' ∈ {v' | P t v' ∧ v' ∈ Nv ∧ Φ t v' ∈ Nw} :=
    ⟨hv', interior_subset hvO, interior_subset hwO⟩
  rwa [hst] at this

end TauCeti
