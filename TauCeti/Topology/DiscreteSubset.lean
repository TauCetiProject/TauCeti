/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Punctured neighbourhoods of discrete subsets

If the trace `U ∩ S` of `S` on `U` is discrete, every point `x ∈ U ∩ S` is isolated in `U ∩ S`, so
`U \ S` belongs to the relative punctured neighbourhood filter `𝓝[U \ {x}] x`
(`IsDiscrete.sdiff_mem_nhdsWithin`). When `U` is open, `𝓝[U \ {x}] x = 𝓝[≠] x`, giving the ambient
punctured neighbourhood membership `U \ S ∈ 𝓝[≠] x` (`IsOpen.sdiff_mem_nhdsNE_of_isDiscrete`).
In a locally compact T1 space, removing from an open set `U` a set `S` which meets every compact
subset of `U` in finitely many points, such as the bubbling points of a sequence of Floer solutions,
leaves an open set (`IsOpen.sdiff_of_forall_finite_inter`).

A point `x` of a T1 space is isolated as soon as some function `f` into a Hausdorff space, tending
to `y` along the cofinite filter, is continuous at `x` with `f x ≠ y`
(`Filter.Tendsto.isOpen_singleton_of_cofinite`): near `x` the values of `f` stay away from `y`,
which happens only finitely often. For instance, a summable real-valued function that is continuous
at `x` and nonzero there is one such `f`, with `y = 0`.

On a connected space, a dependent function `s` vanishes identically as soon as it vanishes near one
point, provided every point has a neighbourhood `N` on which vanishing near one point of `N` forces
vanishing on all of `N` (`TauCeti.eq_zero_of_eventually_eq_zero_of_forall_mem_nhds`): the set of
points near which `s` vanishes is open and closed. This is the case when near every point `s`
either vanishes identically or has no zero other than that point
(`TauCeti.eq_zero_of_eventually_eq_zero_of_forall_eventually`). On a connected compact space, such
an `s` which is not identically zero has finitely many zeros
(`TauCeti.finite_setOf_eq_zero_of_forall_eventually`): its nonzero set is codiscrete, and a
codiscrete subset of a compact space is cofinite.

In a T1 space, a set is closed and discrete exactly when it meets some neighbourhood of each point
in a finite set (`TauCeti.isClosed_and_isDiscrete_iff_forall_finite_inter`).

## Main results

* `IsDiscrete.sdiff_mem_nhdsWithin`: `U \ S ∈ 𝓝[U \ {x}] x` whenever `U ∩ S` is discrete and
  `x ∈ U ∩ S`.
* `IsOpen.sdiff_mem_nhdsNE_of_isDiscrete`: `U \ S ∈ 𝓝[≠] x` whenever `U` is open, `U ∩ S` is
  discrete, and `x ∈ U ∩ S`.
* `IsOpen.sdiff_of_forall_finite_inter`: in a locally compact T1 space, `U \ S` is open whenever
  `U` is open and `S` meets every compact subset of `U` in a finite set.
* `Filter.Tendsto.isOpen_singleton_of_cofinite`: in a T1 space, `{x}` is open if some `f` into a
  Hausdorff space with `f → y` along the cofinite filter is continuous at `x` with `f x ≠ y`.
* `TauCeti.eq_zero_of_eventually_eq_zero_of_forall_mem_nhds` and
  `TauCeti.eq_zero_of_eventually_eq_zero_of_forall_eventually`: on a connected space, a function
  with local unique continuation, or with isolated zeros, which vanishes near one point vanishes
  identically.
* `TauCeti.finite_setOf_eq_zero_of_forall_eventually`: on a connected compact space, a function
  which is not identically zero, and near each point vanishes identically or has no other zero, has
  finitely many zeros.
* `TauCeti.isClosed_and_isDiscrete_iff_forall_finite_inter`: in a T1 space, a set is closed and
  discrete exactly when it meets some neighbourhood of each point in a finite set.
-/

public section

open Filter Set Topology

/-- If `U ∩ S` is discrete, then `U \ S` is a punctured neighbourhood within `U` of every point of
`U ∩ S`. -/
theorem IsDiscrete.sdiff_mem_nhdsWithin {X : Type*} [TopologicalSpace X] {U S : Set X}
    (hS : IsDiscrete (U ∩ S)) {x : X} (hxU : x ∈ U) (hxS : x ∈ S) :
    U \ S ∈ 𝓝[U \ {x}] x := by
  have hdisj : (U ∩ S)ᶜ ∈ 𝓝[≠] x :=
    disjoint_principal_right.1 (disjoint_iff.2 (isDiscrete_iff_nhdsNE.1 hS x ⟨hxU, hxS⟩))
  rw [Set.sdiff_eq, Set.inter_comm, nhdsWithin_inter']
  filter_upwards [mem_inf_of_left hdisj, mem_inf_of_right (mem_principal_self U)] with y hyS hyU
  exact ⟨hyU, fun h ↦ hyS ⟨hyU, h⟩⟩

/-- If `U` is open and `U ∩ S` is discrete, then `U \ S` is a punctured neighbourhood of every point
of `U ∩ S`. -/
theorem IsOpen.sdiff_mem_nhdsNE_of_isDiscrete {X : Type*} [TopologicalSpace X] {U S : Set X}
    (hU : IsOpen U) (hS : IsDiscrete (U ∩ S)) {x : X} (hxU : x ∈ U) (hxS : x ∈ S) :
    U \ S ∈ 𝓝[≠] x := by
  have h := hS.sdiff_mem_nhdsWithin hxU hxS
  rwa [Set.sdiff_eq, Set.inter_comm,
    nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hU.mem_nhds hxU))] at h

/-- In a locally compact T1 space, removing from an open set `U` a set `S` which meets every compact
subset of `U` in finitely many points leaves an open set: a compact neighbourhood in `U` of a point
of `U \ S` meets `S` in a finite, hence closed, set which misses the point. -/
theorem IsOpen.sdiff_of_forall_finite_inter {X : Type*} [TopologicalSpace X] [T1Space X]
    [LocallyCompactSpace X] {U S : Set X} (hU : IsOpen U)
    (hS : ∀ K, IsCompact K → K ⊆ U → (S ∩ K).Finite) : IsOpen (U \ S) := by
  refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds (hU.mem_nhds hy.1)
  filter_upwards [hK, (hS K hKc hKU).isClosed.isOpen_compl.mem_nhds fun h ↦ hy.2 h.1]
    with p hpK hpS
  exact ⟨hKU hpK, fun hp ↦ hpS ⟨hp, hpK⟩⟩

/-- A point `x` of a T1 space is isolated if some function `f` into a Hausdorff space tends to `y`
along the cofinite filter and is continuous at `x` with `f x ≠ y`: a neighbourhood of `x` on which
`f` stays away from `y` is finite. For instance, `f` can be a summable real-valued function that
is continuous at `x` and nonzero there, with `y = 0`. -/
theorem Filter.Tendsto.isOpen_singleton_of_cofinite {X Y : Type*} [TopologicalSpace X] [T1Space X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} {y : Y} (hf : Tendsto f cofinite (𝓝 y)) {x : X}
    (hx : ContinuousAt f x) (hne : f x ≠ y) : IsOpen ({x} : Set X) := by
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
  exact isOpen_singleton_of_finite_mem_nhds x (hx.preimage_mem_nhds (hU.mem_nhds hxU))
    ((mem_cofinite.1 (hf (hV.mem_nhds hyV))).subset fun _ hz ↦ Set.disjoint_left.1 hUV hz)

namespace TauCeti

/-- **Unique continuation on a connected space from local unique continuation.** Let `M` be a
connected space and `s` a dependent function on `M` with values in types with a zero, such as a
section of a bundle. Suppose every point has a neighbourhood `N` such that, if `s` vanishes near
some point of `N`, then `s` vanishes on all of `N`. If `s` vanishes near one point, then `s`
vanishes identically: the set of points near which `s` vanishes is open, nonempty and closed. -/
theorem eq_zero_of_eventually_eq_zero_of_forall_mem_nhds {M : Type*} [TopologicalSpace M]
    [PreconnectedSpace M] {E : M → Type*} [∀ x, Zero (E x)] {s : ∀ x, E x}
    (hloc : ∀ x, ∃ N ∈ 𝓝 x, ∀ x' ∈ N, (∀ᶠ y in 𝓝 x', s y = 0) → ∀ y ∈ N, s y = 0) {x₀ : M}
    (h₀ : ∀ᶠ y in 𝓝 x₀, s y = 0) : s = 0 := by
  set Z := {x | ∀ᶠ y in 𝓝 x, s y = 0}
  have hZc : IsClosed Z := isClosed_of_closure_subset fun x hx ↦ by
    obtain ⟨N, hN, hNs⟩ := hloc x
    obtain ⟨x', hx'N, hx'Z⟩ := mem_closure_iff_nhds.1 hx N hN
    exact eventually_of_mem hN (hNs x' hx'N hx'Z)
  have hZ : Z = univ := IsClopen.eq_univ ⟨hZc, isOpen_setOfPred_eventually_nhds⟩ ⟨x₀, h₀⟩
  funext x
  exact (hZ ▸ mem_univ x : x ∈ Z).self_of_nhds

/-- **Unique continuation on a connected space from isolated zeros.** Let `M` be a connected space
and `s` a dependent function on `M` with values in types with a zero. If near every point `x`
either `s` vanishes identically, or `s` has no zero other than possibly `x`, and `s` vanishes near
one point, then `s` vanishes identically. -/
theorem eq_zero_of_eventually_eq_zero_of_forall_eventually {M : Type*} [TopologicalSpace M]
    [PreconnectedSpace M] {E : M → Type*} [∀ x, Zero (E x)] {s : ∀ x, E x}
    (hdich : ∀ x, (∀ᶠ y in 𝓝 x, s y = 0) ∨ ∀ᶠ y in 𝓝[≠] x, s y ≠ 0) {x₀ : M}
    (h₀ : ∀ᶠ y in 𝓝 x₀, s y = 0) : s = 0 := by
  refine eq_zero_of_eventually_eq_zero_of_forall_mem_nhds (fun x ↦ ?_) h₀
  by_cases hx : ∀ᶠ y in 𝓝 x, s y = 0
  · exact ⟨_, hx, fun _ _ _ y hy ↦ hy⟩
  -- Otherwise, near `x` the function `s` vanishes at most at `x`, and does not vanish near `x`.
  refine ⟨_, eventually_nhdsWithin_iff.1 ((hdich x).resolve_left hx), fun x' hx' hx'0 ↦ ?_⟩
  by_cases hx'x : x' = x
  · exact absurd (hx'x ▸ hx'0) hx
  · exact absurd hx'0.self_of_nhds (hx' hx'x)

/-- **A function which vanishes identically or has no other zero near each point has finitely many
zeros.** Let `M` be a connected compact space and `s` a dependent function on `M` with values in
types with a zero, such as a section of a bundle. If near every point `x` either `s` vanishes
identically, or `s` has no zero other than possibly `x`, and `s` does not vanish identically, then
`s` has finitely many zeros. -/
theorem finite_setOf_eq_zero_of_forall_eventually {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] {E : M → Type*} [∀ x, Zero (E x)] {s : ∀ x, E x}
    (hdich : ∀ x, (∀ᶠ y in 𝓝 x, s y = 0) ∨ ∀ᶠ y in 𝓝[≠] x, s y ≠ 0) (hne : ∃ x, s x ≠ 0) :
    {x | s x = 0}.Finite := by
  -- Since `s` does not vanish identically, it vanishes near no point.
  have hA : ∀ x, ¬∀ᶠ y in 𝓝 x, s y = 0 := fun x hx ↦ by
    obtain ⟨y, hy⟩ := hne
    exact hy (congrFun (eq_zero_of_eventually_eq_zero_of_forall_eventually hdich hx) y)
  -- So the zeros of `s` are isolated, and a codiscrete subset of a compact space is cofinite.
  have h : {y | s y ≠ 0} ∈ codiscrete M := mem_codiscrete_iff_forall_mem_nhdsNE.2 fun x ↦
    (hdich x).resolve_left (hA x)
  simpa [compl_ofPred] using cofinite_le_codiscrete h

/-- In a T1 space, a set is closed and discrete if and only if it meets some neighbourhood of each
point in a finite set. -/
theorem isClosed_and_isDiscrete_iff_forall_finite_inter {X : Type*} [TopologicalSpace X]
    [T1Space X] {s : Set X} : IsClosed s ∧ IsDiscrete s ↔ ∀ x, ∃ U ∈ 𝓝 x, (s ∩ U).Finite := by
  simp_rw [isClosed_and_discrete_iff, disjoint_principal_right]
  refine forall_congr' fun x ↦ ⟨fun h ↦ ⟨insert x sᶜ, insert_mem_nhds_iff.2 h, ?_⟩, ?_⟩
  · -- The only point of `s` in `insert x sᶜ` is `x`.
    exact (finite_singleton x).subset fun y ⟨hys, hy⟩ ↦ hy.resolve_right (not_not.2 hys)
  · -- Removing the finitely many points of `s ∩ U` from `U` leaves a punctured neighbourhood.
    rintro ⟨U, hU, hfin⟩
    exact mem_of_superset (nhdsNE_of_nhdsNE_sdiff_finite (mem_nhdsWithin_of_mem_nhds hU)
      hfin.to_subtype) fun y hy hys ↦ hy.2 ⟨hys, hy.1⟩

end TauCeti
