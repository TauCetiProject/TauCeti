/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.ProperSpace
public import TauCeti.Topology.FilledHull
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier

/-!
# Sets filled in an open set

A set `K` is *filled in* a set `Ω` (`TauCeti.IsFilledIn K Ω`) if no connected component of
`Ω \ K` is relatively compact in `Ω`, that is, has compact closure contained in `Ω`. This is the
topological hypothesis of Runge-type approximation theorems, under which functions holomorphic, or
harmonic, near a compact set `K ⊆ Ω` are uniform limits on `K` of functions holomorphic, or
harmonic, on all of `Ω`.

In a proper, locally connected metric space,
`TauCeti.isFilledIn_iff_forall_mem_filledHull_sdiff_not_connectedComponentIn_subset` recasts the
condition through the bounded components of `Kᶜ`, which make up the filled hull
`TauCeti.filledHull K \ K`: for closed `K ⊆ Ω`, the set `K` is filled in `Ω` exactly when every
bounded connected component of `Kᶜ` meets `Ωᶜ`. This is the form in which the condition enters
unique-continuation arguments on the complement of `K`: each component of `Kᶜ` is unbounded or
reaches a point outside `Ω`.
For `Ω` the whole space, being filled in it means being equal to the filled hull
(`TauCeti.isFilledIn_univ_iff`).

Filled compact exhaustions of open sets in proper real normed spaces are constructed in
`TauCeti/Analysis/Normed/Module/Exhaustion.lean`.

## Main declarations

* `TauCeti.IsFilledIn`: no connected component of `Ω \ K` is relatively compact in `Ω`.
* `TauCeti.IsFilledIn.compl_inter_connectedComponentIn_nonempty`: every bounded connected
  component of `Kᶜ` meets `Ωᶜ` (without closedness, openness, or local connectedness).
* `TauCeti.isFilledIn_iff_forall_mem_filledHull_sdiff_not_connectedComponentIn_subset`: the same
  condition through the bounded components of `Kᶜ`.
* `TauCeti.isFilledIn_univ_iff`: a closed set is filled in the whole space exactly when it equals
  its filled hull.
* `TauCeti.fillIn`: the closure operator on `Set X` sending `K` to `K` together with all
  connected components of `Ω \ K` having compact closure contained in `Ω`. Its closed sets are the
  sets filled in `Ω` (`TauCeti.isClosed_fillIn_iff`), so extensivity, monotonicity, idempotence
  and minimality among filled-in supersets are the generic `ClosureOperator` API (`le_closure`,
  `monotone`, `idempotent`, `closure_min`). See also `TauCeti.isFilledIn_fillIn`,
  `TauCeti.fillIn_eq_self_iff_isFilledIn`, `TauCeti.fillIn_univ`, and
  `TauCeti.fillIn_subset_filledHull`.
* `TauCeti.mem_fillIn_iff_of_mem_connectedComponentIn` and
  `TauCeti.connectedComponentIn_sdiff_subset_fillIn`: membership in `fillIn Ω K` is constant on
  connected components of `Ω \ K`, and a filled component lies in the filling.
* `IsOpen.connectedComponentIn_compl_subset_fillIn`: in a locally connected space, if `Ω \ K` is
  open (in particular for open `Ω` and closed `K`), the component in `Kᶜ` of a point of
  `fillIn Ω K` lies in `fillIn Ω K`.
* `IsOpen.fillIn_subset_fillIn`: in a locally connected space, if `Ω \ K` is open (in particular
  for open `Ω` and closed `K`) and `Ω ⊆ Ω'`, then `fillIn Ω K` lies in `fillIn Ω' K`.
* `TauCeti.mem_fillIn_univ_iff`, `TauCeti.fillIn_univ_eq_univ` and
  `TauCeti.fillIn_univ_empty_eq_empty`: membership in `fillIn univ K` (a `simp` lemma), the value of
  filling any set in a compact space, and the value of filling the empty set in a noncompact
  preconnected space.
* `IsOpen.fillIn_empty_eq_empty_or_univ`: in a preconnected, locally connected space, filling the
  empty set in an open set yields either nothing or the whole space.
* `IsOpen.fillIn_subset_interior_fillIn`: in a locally connected space, if `Ω \ K` is open and
  `K ⊆ interior K'`, then `fillIn Ω K` lies in the interior of `fillIn Ω K'`.
* `IsPreconnected.fillIn` and `IsConnected.fillIn`: in a preconnected, locally connected space
  with `Ω \ K` open, filling preserves preconnectedness and connectedness.
* `IsCompact.fillIn_of_forall_isCompact_connectedComponent_inter_nonempty`: in a locally compact,
  locally connected Hausdorff space with `Ω \ K` open, a compact set `K` has compact filling when
  every compact connected component contained in `Ω` meets `K`.
* `IsCompact.fillIn`: in a preconnected, locally compact, locally connected Hausdorff space with
  `Ω \ K` open, the filling of a compact set is compact. In this special case the
  component-intersection condition of
  `IsCompact.fillIn_of_forall_isCompact_connectedComponent_inter_nonempty` is not automatic when
  `K` is empty (for example in a compact preconnected space); the compact case is instead handled
  separately through closedness of the filling.
* `IsOpen.isOpen_fillIn_sdiff`, `IsOpen.frontier_fillIn_subset_frontier`,
  `IsClosed.frontier_fillIn_subset` and `IsClosed.fillIn`: in a locally connected space, if `Ω \ K`
  is open (in particular for open `Ω` and closed `K`), then `fillIn Ω K \ K` is open and the
  frontier of `fillIn Ω K` lies in `frontier K`; for closed `K` it also lies in `K`, and
  `fillIn Ω K` is closed.
* `TauCeti.not_isCompact_closure_connectedComponentIn_compl_fillIn_univ`: every connected component
  of the complement of `fillIn univ K` has noncompact closure.
* `TauCeti.fillIn_univ_eq_filledHull_relativelyCompact`: in an R₀ space (in particular a Hausdorff
  space), `fillIn univ K` is `TauCeti.filledHull K` for the bornology of relatively compact sets.
* `TauCeti.frontier_connectedComponentIn_sdiff_subset` and
  `TauCeti.connectedComponentIn_sdiff_eq_of_closure_subset`: when `Ω \ K` is open, a connected
  component of `Ω \ K` whose closure lies in `Ω` has frontier in `K` and coincides with the
  connected component in `Kᶜ`.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., Theorem 13.3.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., Theorem 1.3.9.
-/

public section

open Bornology Metric Set

namespace TauCeti

section Topology

variable {X : Type*} [TopologicalSpace X] {K Ω : Set X}

/-- A set `K` is **filled in** a set `Ω` if no connected component of `Ω \ K` is relatively compact
in `Ω`: the closure of each such component is noncompact or leaves `Ω`. -/
def IsFilledIn (K Ω : Set X) : Prop :=
  ∀ x ∈ Ω \ K,
    ¬ (IsCompact (closure (connectedComponentIn (Ω \ K) x)) ∧
      closure (connectedComponentIn (Ω \ K) x) ⊆ Ω)

/-- Unfolding `TauCeti.IsFilledIn`. -/
theorem isFilledIn_iff :
    IsFilledIn K Ω ↔ ∀ x ∈ Ω \ K,
      ¬ (IsCompact (closure (connectedComponentIn (Ω \ K) x)) ∧
        closure (connectedComponentIn (Ω \ K) x) ⊆ Ω) :=
  (Iff.rfl)

/-- The domain-relative filling in `Ω`, as a closure operator on `Set X`: it sends `K` to `K`
together with all connected components of `Ω \ K` whose closures are compact subsets of `Ω`. Its
closed sets are the sets filled in `Ω` (`TauCeti.isClosed_fillIn_iff`), and `fillIn Ω K` is the
least set containing `K` that is filled in `Ω` (`ClosureOperator.closure_min`). -/
noncomputable def fillIn (Ω : Set X) : ClosureOperator (Set X) :=
  .ofPred
    (fun K ↦ K ∪ {z | z ∈ Ω \ K ∧
      IsCompact (closure (connectedComponentIn (Ω \ K) z)) ∧
      closure (connectedComponentIn (Ω \ K) z) ⊆ Ω})
    (IsFilledIn · Ω)
    (fun _ ↦ subset_union_left)
    (fun K ↦ by
      set F : Set X := K ∪ {z | z ∈ Ω \ K ∧
        IsCompact (closure (connectedComponentIn (Ω \ K) z)) ∧
        closure (connectedComponentIn (Ω \ K) z) ⊆ Ω}
      show IsFilledIn F Ω
      rintro x hx ⟨hcpt, hsub⟩
      have hxΩK : x ∈ Ω \ K := ⟨hx.1, fun h => hx.2 (Or.inl h)⟩
      -- The component of `x` in `Ω \ K` avoids the filled part, so it lies in `Ω \ F`.
      have hC : connectedComponentIn (Ω \ K) x ⊆ connectedComponentIn (Ω \ F) x := by
        refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hxΩK) fun y hy => ⟨(connectedComponentIn_subset _ _ hy).1, ?_⟩
        rintro (hyK | ⟨-, hycpt, hysub⟩)
        · exact (connectedComponentIn_subset _ _ hy).2 hyK
        · have hxy : connectedComponentIn (Ω \ K) y = connectedComponentIn (Ω \ K) x :=
            (connectedComponentIn_eq hy).symm
          exact hx.2 (Or.inr ⟨hxΩK, hxy ▸ hycpt, hxy ▸ hysub⟩)
      exact hx.2 (Or.inr ⟨hxΩK, hcpt.of_isClosed_subset isClosed_closure (closure_mono hC),
        (closure_mono hC).trans hsub⟩))
    (fun K L hKL hL ↦ by
      rintro z (hzK | ⟨hzΩK, hcpt, hsub⟩)
      · exact hKL hzK
      by_contra hzL
      have hC : connectedComponentIn (Ω \ L) z ⊆ connectedComponentIn (Ω \ K) z :=
        connectedComponentIn_mono z (sdiff_subset_sdiff Subset.rfl hKL)
      exact hL z ⟨hzΩK.1, hzL⟩ ⟨hcpt.of_isClosed_subset isClosed_closure (closure_mono hC),
        (closure_mono hC).trans hsub⟩)

/-- Unfolding `TauCeti.fillIn`. -/
theorem fillIn_def (Ω K : Set X) :
    fillIn Ω K = K ∪ {z | z ∈ Ω \ K ∧
      IsCompact (closure (connectedComponentIn (Ω \ K) z)) ∧
      closure (connectedComponentIn (Ω \ K) z) ⊆ Ω} :=
  (rfl)

/-- Membership in `TauCeti.fillIn`. -/
theorem mem_fillIn_iff {z : X} :
    z ∈ fillIn Ω K ↔ z ∈ K ∨ z ∈ Ω \ K ∧
      IsCompact (closure (connectedComponentIn (Ω \ K) z)) ∧
      closure (connectedComponentIn (Ω \ K) z) ⊆ Ω :=
  (Iff.rfl)

/-- Membership in `TauCeti.fillIn Ω K` is constant on connected components of `Ω \ K`. -/
theorem mem_fillIn_iff_of_mem_connectedComponentIn {x y : X}
    (hy : y ∈ connectedComponentIn (Ω \ K) x) :
    y ∈ fillIn Ω K ↔ x ∈ fillIn Ω K := by
  have hxΩK : x ∈ Ω \ K := connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩
  have hyΩK : y ∈ Ω \ K := connectedComponentIn_subset _ _ hy
  have hxy : connectedComponentIn (Ω \ K) y = connectedComponentIn (Ω \ K) x :=
    (connectedComponentIn_eq hy).symm
  rw [mem_fillIn_iff, mem_fillIn_iff]
  constructor
  · rintro (hyK | ⟨-, hcpt, hsub⟩)
    · exact absurd hyK hyΩK.2
    · exact Or.inr ⟨hxΩK, by rwa [← hxy], by rwa [← hxy]⟩
  · rintro (hxK | ⟨-, hcpt, hsub⟩)
    · exact absurd hxK hxΩK.2
    · exact Or.inr ⟨hyΩK, by rwa [hxy], by rwa [hxy]⟩

/-- The connected component of a point of `fillIn Ω K` inside `Ω \ K` lies in `fillIn Ω K`. -/
theorem connectedComponentIn_sdiff_subset_fillIn {x : X} (hx : x ∈ fillIn Ω K) :
    connectedComponentIn (Ω \ K) x ⊆ fillIn Ω K :=
  fun _ hy => (mem_fillIn_iff_of_mem_connectedComponentIn hy).mpr hx

/-- The closed sets of `TauCeti.fillIn Ω` are the sets filled in `Ω`. -/
@[simp]
theorem isClosed_fillIn_iff : (fillIn Ω).IsClosed K ↔ IsFilledIn K Ω :=
  (Iff.rfl)

/-- When `K ⊆ Ω`, `TauCeti.fillIn Ω K` is contained in `Ω`. -/
theorem fillIn_subset (hKΩ : K ⊆ Ω) : fillIn Ω K ⊆ Ω := by
  rw [fillIn_def]
  exact union_subset hKΩ fun _ hz => hz.1.1

/-- `TauCeti.fillIn Ω K` is always filled in `Ω`. -/
@[simp]
theorem isFilledIn_fillIn (Ω K : Set X) : IsFilledIn (fillIn Ω K) Ω :=
  isClosed_fillIn_iff.mp ((fillIn Ω).isClosed_closure K)

/-- Membership in the filled hull in the whole space: `x ∈ fillIn univ K` exactly when the closure
of the connected component of `x` in `Kᶜ` is compact. -/
@[simp]
theorem mem_fillIn_univ_iff {K : Set X} {x : X} :
    x ∈ fillIn univ K ↔ IsCompact (closure (connectedComponentIn Kᶜ x)) := by
  rw [mem_fillIn_iff]
  by_cases hxK : x ∈ K
  · simp [hxK, isCompact_closure_connectedComponentIn_compl_of_mem hxK]
  · simp [hxK, ← compl_eq_univ_sdiff]

/-- In a compact space, filling any set in the whole space fills everything: the closure of every
connected component is closed and hence compact. -/
@[simp high]
theorem fillIn_univ_eq_univ [CompactSpace X] (K : Set X) : fillIn univ K = univ := by
  refine subset_antisymm (subset_univ _) fun x _ => ?_
  rw [mem_fillIn_univ_iff]
  exact isClosed_closure.isCompact

/-- In a noncompact preconnected space, filling the empty set in the whole space changes nothing:
the component of any point in `∅ᶜ` is the whole space, whose closure is not compact. -/
@[simp high]
theorem fillIn_univ_empty_eq_empty [PreconnectedSpace X] [NoncompactSpace X] :
    fillIn univ (∅ : Set X) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  rw [mem_fillIn_univ_iff, compl_empty, connectedComponentIn_univ,
    isClosed_connectedComponent.closure_eq] at hx
  exact not_isCompact_connectedComponent x hx

/-- If `Ω \ K` is open in a locally connected space and a connected component of `Ω \ K` has
closure contained in `Ω`, then its frontier lies in `K`. -/
theorem frontier_connectedComponentIn_sdiff_subset [LocallyConnectedSpace X]
    (hΩK : IsOpen (Ω \ K)) {x : X} (hsub : closure (connectedComponentIn (Ω \ K) x) ⊆ Ω) :
    frontier (connectedComponentIn (Ω \ K) x) ⊆ K := fun y hy => by
  by_contra hyK
  exact frontier_connectedComponentIn_subset_compl hΩK x hy
    ⟨hsub (frontier_subset_closure hy), hyK⟩

/-- If `Ω \ K` is open in a locally connected space and the connected component of `x ∈ Ω \ K` in
`Ω \ K` has closure contained in `Ω`, then it coincides with the connected component of `x` in
`Kᶜ`. -/
theorem connectedComponentIn_sdiff_eq_of_closure_subset [LocallyConnectedSpace X]
    (hΩK : IsOpen (Ω \ K)) {x : X} (hx : x ∈ Ω \ K)
    (hsub : closure (connectedComponentIn (Ω \ K) x) ⊆ Ω) :
    connectedComponentIn (Ω \ K) x = connectedComponentIn Kᶜ x :=
  Subset.antisymm (connectedComponentIn_mono x (sdiff_subset_compl Ω K)) <|
    isPreconnected_connectedComponentIn.subset_connectedComponentIn_of_inter_closure_subset
      hΩK (mem_connectedComponentIn hx.2) hx
      fun _ hy => ⟨hsub hy.2, connectedComponentIn_subset _ _ hy.1⟩

/-- In a locally connected space, if `Ω \ K` is open (in particular for open `Ω` and closed `K`)
and `Ω ⊆ Ω'`, then `fillIn Ω K` lies in `fillIn Ω' K`. -/
theorem _root_.IsOpen.fillIn_subset_fillIn [LocallyConnectedSpace X] {K Ω Ω' : Set X}
    (hΩK : IsOpen (Ω \ K)) (h : Ω ⊆ Ω') : fillIn Ω K ⊆ fillIn Ω' K := by
  intro x hx
  rcases mem_fillIn_iff.mp hx with hxK | ⟨hxΩK, hcpt, hsub⟩
  · exact (fillIn Ω').le_closure K hxK
  have hxΩ'K : x ∈ Ω' \ K := ⟨h hxΩK.1, hxΩK.2⟩
  -- The component of `x` in `Ω' \ K` lies in `Kᶜ`, hence in `connectedComponentIn Kᶜ x`, which
  -- equals its component in `Ω \ K`.
  have hCsub : connectedComponentIn (Ω' \ K) x ⊆ connectedComponentIn (Ω \ K) x :=
    (connectedComponentIn_mono x (sdiff_subset_compl Ω' K)).trans
      (connectedComponentIn_sdiff_eq_of_closure_subset hΩK hxΩK hsub).ge
  refine mem_fillIn_iff.mpr (Or.inr ⟨hxΩ'K,
    hcpt.of_isClosed_subset isClosed_closure (closure_mono hCsub), ?_⟩)
  exact (closure_mono hCsub).trans (hsub.trans h)

/-- In a locally connected space, if `Ω \ K` is open (in particular for open `Ω` and closed `K`),
the connected component of a point of `fillIn Ω K` inside `Kᶜ` lies in `fillIn Ω K`. -/
theorem _root_.IsOpen.connectedComponentIn_compl_subset_fillIn [LocallyConnectedSpace X]
    {K Ω : Set X}
    (hΩK : IsOpen (Ω \ K)) {x : X} (hx : x ∈ fillIn Ω K) :
    connectedComponentIn Kᶜ x ⊆ fillIn Ω K := by
  by_cases hxK : x ∈ K
  · rw [connectedComponentIn_eq_empty (by simpa using hxK)]
    exact empty_subset _
  · rcases mem_fillIn_iff.mp hx with hxK' | ⟨hxΩK, -, hsub⟩
    · exact absurd hxK' hxK
    have hC : connectedComponentIn (Ω \ K) x = connectedComponentIn Kᶜ x :=
      connectedComponentIn_sdiff_eq_of_closure_subset hΩK hxΩK hsub
    intro z hz
    have hzC : z ∈ connectedComponentIn (Ω \ K) x := by rwa [hC]
    exact (mem_fillIn_iff_of_mem_connectedComponentIn hzC).mpr hx

/-- In a locally connected space, if `Ω \ K` is open then `fillIn Ω K \ K` is open. In particular
this applies to open `Ω` and closed `K`. -/
theorem _root_.IsOpen.isOpen_fillIn_sdiff [LocallyConnectedSpace X] {K Ω : Set X}
    (hΩK : IsOpen (Ω \ K)) : IsOpen (fillIn Ω K \ K) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  rw [mem_sdiff] at hx
  rcases mem_fillIn_iff.mp hx.1 with hxK | ⟨hxΩK, -, -⟩
  · exact absurd hxK hx.2
  refine ⟨connectedComponentIn (Ω \ K) x, ?_, hΩK.connectedComponentIn,
    mem_connectedComponentIn hxΩK⟩
  intro y hy
  exact ⟨connectedComponentIn_sdiff_subset_fillIn hx.1 hy,
    (connectedComponentIn_subset (Ω \ K) x hy).2⟩

/-- In a locally connected space, if `Ω \ K` is open, the frontier of `fillIn Ω K` lies in the
frontier of `K`. -/
theorem _root_.IsOpen.frontier_fillIn_subset_frontier [LocallyConnectedSpace X] {K Ω : Set X}
    (hΩK : IsOpen (Ω \ K)) : frontier (fillIn Ω K) ⊆ frontier K :=
  frontier_subset_frontier_of_forall_connectedComponentIn_compl_subset
    ((fillIn Ω).le_closure K) fun _ hy => hΩK.connectedComponentIn_compl_subset_fillIn hy

/-- In a locally connected space, if `Ω \ K` is open and `K` is closed, the frontier of
`fillIn Ω K` lies in `K`: filling adds no boundary points outside the set. -/
theorem _root_.IsClosed.frontier_fillIn_subset [LocallyConnectedSpace X] {K Ω : Set X}
    (hK : IsClosed K) (hΩK : IsOpen (Ω \ K)) : frontier (fillIn Ω K) ⊆ K :=
  hΩK.frontier_fillIn_subset_frontier.trans hK.frontier_subset

/-- In a locally connected space, if `Ω \ K` is open and `K` is closed, `TauCeti.fillIn Ω K` is
closed. -/
protected theorem _root_.IsClosed.fillIn [LocallyConnectedSpace X] {K Ω : Set X}
    (hK : IsClosed K) (hΩK : IsOpen (Ω \ K)) : IsClosed (fillIn Ω K) :=
  frontier_subset_iff_isClosed.mp
    ((hK.frontier_fillIn_subset hΩK).trans ((fillIn Ω).le_closure K))

/-- In a preconnected, locally connected space, filling the empty set in an open set yields either
the empty set or the whole space. -/
theorem _root_.IsOpen.fillIn_empty_eq_empty_or_univ [LocallyConnectedSpace X]
    [PreconnectedSpace X] {Ω : Set X} (hΩ : IsOpen Ω) :
    fillIn Ω (∅ : Set X) = ∅ ∨ fillIn Ω (∅ : Set X) = univ := by
  have hΩK : IsOpen (Ω \ (∅ : Set X)) := by simpa using hΩ
  have hopen : IsOpen (fillIn Ω (∅ : Set X)) := by
    simpa using hΩK.isOpen_fillIn_sdiff
  have hclosed : IsClosed (fillIn Ω (∅ : Set X)) := isClosed_empty.fillIn hΩK
  exact isClopen_iff.mp ⟨hclosed, hopen⟩

/-- **Nesting of fillings.** In a locally connected space, if `Ω \ K` is open and `K` lies in the
interior of `K'`, then `fillIn Ω K` lies in the interior of `fillIn Ω K'`. -/
theorem _root_.IsOpen.fillIn_subset_interior_fillIn [LocallyConnectedSpace X] {K K' Ω : Set X}
    (hΩK : IsOpen (Ω \ K)) (hsub : K ⊆ interior K') :
    fillIn Ω K ⊆ interior (fillIn Ω K') := by
  intro z hz
  by_cases hzK : z ∈ K
  · -- Points of `K` are interior points already in `K' ⊆ fillIn Ω K'`.
    exact interior_mono ((fillIn Ω).le_closure K') (hsub hzK)
  · -- The remaining points of `fillIn Ω K` form the open set `fillIn Ω K \ K`, which lies in
    -- `fillIn Ω K'` by monotonicity.
    have hFopen : IsOpen (fillIn Ω K \ K) := hΩK.isOpen_fillIn_sdiff
    have hFsub : fillIn Ω K \ K ⊆ fillIn Ω K' :=
      sdiff_subset.trans ((fillIn Ω).monotone (hsub.trans interior_subset))
    exact interior_maximal hFsub hFopen ⟨hz, hzK⟩

/-- **The filling of a preconnected set is preconnected.** In a preconnected, locally connected
space, if `Ω \ K` is open, filling in the relatively compact complementary components of a
preconnected set `K` in `Ω` produces a preconnected set. -/
theorem _root_.IsPreconnected.fillIn [LocallyConnectedSpace X] [PreconnectedSpace X]
    {K Ω : Set X} (hΩK : IsOpen (Ω \ K)) (hKpre : IsPreconnected K) :
    IsPreconnected (TauCeti.fillIn Ω K) := by
  by_cases hKne : K.Nonempty
  · obtain ⟨k, hkK⟩ := hKne
    refine isPreconnected_of_forall k fun y hyS => ?_
    by_cases hyK : y ∈ K
    · exact ⟨K, (TauCeti.fillIn Ω).le_closure K, hkK, hyK, hKpre⟩
    · have hyKc : y ∈ Kᶜ := hyK
      exact ⟨K ∪ connectedComponentIn Kᶜ y,
        union_subset ((TauCeti.fillIn Ω).le_closure K)
          (hΩK.connectedComponentIn_compl_subset_fillIn hyS),
        Or.inl hkK, Or.inr (mem_connectedComponentIn hyKc),
        hKpre.union_connectedComponentIn_compl y⟩
  · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    subst K
    rcases (show IsOpen Ω from by simpa using hΩK).fillIn_empty_eq_empty_or_univ with hS | hS
    · rw [hS]
      exact isPreconnected_empty
    · rw [hS]
      exact isPreconnected_univ

/-- **The filling of a compact set is compact.** In a locally compact, locally connected Hausdorff
space, let `K` be compact and `Ω` a set with `Ω \ K` open. If every compact connected component
contained in `Ω` meets `K`, then `fillIn Ω K` is compact. -/
theorem _root_.IsCompact.fillIn_of_forall_isCompact_connectedComponent_inter_nonempty
    [T2Space X] [LocallyConnectedSpace X] [WeaklyLocallyCompactSpace X]
    {K Ω : Set X} (hK : IsCompact K)
    (hΩK : IsOpen (Ω \ K))
    (hX : ∀ x : X, connectedComponent x ⊆ Ω → IsCompact (connectedComponent x) →
      (connectedComponent x ∩ K).Nonempty) : IsCompact (TauCeti.fillIn Ω K) := by
  refine hK.isCompact_of_isClosed_forall_isCompact_connectedComponent_inter_nonempty
    (hK.isClosed.fillIn hΩK) (fun x hx ↦ ?_) (fun x hx hxcpt ↦ ?_)
  · exact mem_fillIn_univ_iff.mp (hΩK.fillIn_subset_fillIn (subset_univ Ω) hx)
  · rcases mem_fillIn_iff.mp hx with hxK | ⟨hxΩK, -, hsub⟩
    · exact ⟨x, mem_connectedComponent, hxK⟩
    · by_contra hn
      -- If the whole component of `x` lies in its component in `Ω \ K`, then it is compact and
      -- contained in `Ω`, so it meets `K`, contradicting its lying in `Kᶜ`.
      have hDsubC : connectedComponent x ⊆ connectedComponentIn (Ω \ K) x :=
        isPreconnected_connectedComponent.subset_connectedComponentIn_of_inter_closure_subset
          hΩK mem_connectedComponent hxΩK fun z hz =>
            ⟨hsub hz.2, fun hzK => hn ⟨z, hz.1, hzK⟩⟩
      obtain ⟨z, hzD, hzK⟩ := hX x (hDsubC.trans
        ((connectedComponentIn_subset (Ω \ K) x).trans sdiff_subset)) hxcpt
      exact hn ⟨z, hzD, hzK⟩

/-- **The filling of a compact set is compact.** In a preconnected, locally compact, locally
connected Hausdorff space, the filling of a compact set in a set whose difference with it is open is
compact. -/
theorem _root_.IsCompact.fillIn [T2Space X] [LocallyConnectedSpace X]
    [WeaklyLocallyCompactSpace X] [PreconnectedSpace X]
    {K Ω : Set X} (hK : IsCompact K) (hΩK : IsOpen (Ω \ K)) :
    IsCompact (TauCeti.fillIn Ω K) := by
  by_cases hX : CompactSpace X
  · have : CompactSpace X := hX
    exact (hK.isClosed.fillIn hΩK).isCompact
  · have : NoncompactSpace X := not_compactSpace_iff.mp hX
    refine hK.fillIn_of_forall_isCompact_connectedComponent_inter_nonempty hΩK fun x _ hx => ?_
    exact (not_isCompact_connectedComponent x hx).elim

/-- In a preconnected, locally connected space, if `Ω \ K` is open, the filling of a connected set
is connected. -/
theorem _root_.IsConnected.fillIn [LocallyConnectedSpace X] [PreconnectedSpace X]
    {K Ω : Set X} (hΩK : IsOpen (Ω \ K)) (hK : IsConnected K) :
    IsConnected (TauCeti.fillIn Ω K) :=
  ⟨hK.nonempty.mono ((TauCeti.fillIn Ω).le_closure K), hK.isPreconnected.fillIn hΩK⟩

/-- Every connected component of the complement of `fillIn univ K` has noncompact closure: this is
the hole-filling property of `fillIn univ` in arbitrary topological spaces. -/
theorem not_isCompact_closure_connectedComponentIn_compl_fillIn_univ {K : Set X} {x : X}
    (hx : x ∉ fillIn univ K) :
    ¬IsCompact (closure (connectedComponentIn (fillIn univ K)ᶜ x)) := by
  have h := (isFilledIn_iff.mp (isFilledIn_fillIn univ K)) x ⟨mem_univ x, hx⟩
  rw [← compl_eq_univ_sdiff] at h
  exact fun hcpt => h ⟨hcpt, subset_univ _⟩

/-- `TauCeti.fillIn Ω K` equals `K` if and only if `K` is filled in `Ω`. -/
theorem fillIn_eq_self_iff_isFilledIn : fillIn Ω K = K ↔ IsFilledIn K Ω :=
  (fillIn Ω).isClosed_iff.symm.trans isClosed_fillIn_iff

/-- Filling `K` in the empty ambient set leaves `K` unchanged. -/
@[simp]
theorem fillIn_empty_left (K : Set X) : fillIn ∅ K = K := by
  simp [fillIn_def]

/-- Filling `K` in itself leaves `K` unchanged. -/
@[simp]
theorem fillIn_self (K : Set X) : fillIn K K = K := by
  simp [fillIn_def]

/-- In any bornology whose bounded sets are exactly the sets with compact closure, filling a set in
the whole space is its filled hull. -/
theorem fillIn_univ_eq_filledHull [Bornology X]
    (hB : ∀ s : Set X, IsBounded s ↔ IsCompact (closure s)) (K : Set X) :
    fillIn univ K = filledHull K := by
  ext z
  rw [mem_fillIn_univ_iff, mem_filledHull_iff, hB]

/-- In an R₀ space (in particular in a Hausdorff space), filling a set in the whole space is the
filled hull for the bornology of relatively compact sets. -/
theorem fillIn_univ_eq_filledHull_relativelyCompact [R0Space X] (K : Set X) :
    fillIn univ K = @filledHull X _ (.relativelyCompact X) K := by
  let : Bornology X := .relativelyCompact X
  exact fillIn_univ_eq_filledHull (fun s => Bornology.relativelyCompact.isBounded_iff) K

end Topology

section MetricSpace

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X] {K Ω : Set X}

/-- If a set `K ⊆ Ω` is filled in `Ω`, then every bounded connected component of `Kᶜ` meets
`Ωᶜ` (without requiring `K` to be closed, `Ω` to be open, or `X` to be locally connected). -/
theorem IsFilledIn.compl_inter_connectedComponentIn_nonempty (hfill : IsFilledIn K Ω)
    (hKΩ : K ⊆ Ω) {x : X} (hx : x ∈ filledHull K \ K) :
    (Ωᶜ ∩ connectedComponentIn Kᶜ x).Nonempty := by
  by_contra h
  rw [← sdiff_eq_compl_inter, sdiff_nonempty, not_not] at h
  have hCD : connectedComponentIn (Ω \ K) x ⊆ connectedComponentIn Kᶜ x :=
    connectedComponentIn_mono x (sdiff_subset_compl _ _)
  have hclD : closure (connectedComponentIn Kᶜ x) ⊆ Ω := fun y hy => by
    by_cases hyK : y ∈ K
    · exact hKΩ hyK
    · exact h ((closure_connectedComponentIn_inter_self Kᶜ x).subset ⟨hy, hyK⟩)
  exact hfill x ⟨h (mem_connectedComponentIn hx.2), hx.2⟩
    ⟨(mem_filledHull_iff.mp hx.1).isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_mono hCD), (closure_mono hCD).trans hclD⟩

variable [LocallyConnectedSpace X]

/-- **Filledness through the filled hull.** For a closed set `K` inside an open set `Ω` of a proper,
locally connected metric space, `K` is filled in `Ω` exactly when no bounded connected component
of `Kᶜ` lies in `Ω`, i.e. every bounded component of `Kᶜ` meets `Ωᶜ`. -/
theorem isFilledIn_iff_forall_mem_filledHull_sdiff_not_connectedComponentIn_subset
    (hK : IsClosed K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    IsFilledIn K Ω ↔ ∀ x ∈ filledHull K \ K, ¬ connectedComponentIn Kᶜ x ⊆ Ω := by
  constructor
  · intro h x hx
    simpa only [← sdiff_nonempty, sdiff_eq_compl_inter, inter_comm] using
      h.compl_inter_connectedComponentIn_nonempty hKΩ hx
  · -- A relatively compact component of `Ω \ K` equals the component of `x` in `Kᶜ`.
    rintro h x hx ⟨hcpt, hsub⟩
    have hD : connectedComponentIn (Ω \ K) x = connectedComponentIn Kᶜ x :=
      connectedComponentIn_sdiff_eq_of_closure_subset (hΩ.sdiff hK) hx hsub
    exact h x ⟨mem_filledHull_iff.mpr (hD ▸ hcpt.isBounded.subset subset_closure), hx.2⟩
      (hD ▸ subset_closure.trans hsub)

/-- A closed set is filled in the whole space exactly when it equals its filled hull, i.e. its
complement has no bounded connected component. -/
theorem isFilledIn_univ_iff (hK : IsClosed K) : IsFilledIn K univ ↔ filledHull K = K := by
  rw [isFilledIn_iff_forall_mem_filledHull_sdiff_not_connectedComponentIn_subset hK isOpen_univ
    (subset_univ K)]
  exact ⟨fun h => Subset.antisymm
      (fun x hx => by_contra fun hxK => h x ⟨hx, hxK⟩ (subset_univ _)) subset_filledHull,
    fun h x hx _ => hx.2 (h ▸ hx.1)⟩

omit [LocallyConnectedSpace X] in
/-- Filling `K` in the whole space `Set.univ` of a proper pseudometric space equals
`TauCeti.filledHull K`. -/
@[simp]
theorem fillIn_univ (K : Set X) : fillIn univ K = filledHull K :=
  fillIn_univ_eq_filledHull (fun _ => isBounded_iff_isCompact_closure) K

omit [ProperSpace X] in
/-- When `Ω \ K` is open in a locally connected pseudometric space, `TauCeti.fillIn Ω K` lies
inside `TauCeti.filledHull K`. -/
theorem fillIn_subset_filledHull (hΩK : IsOpen (Ω \ K)) :
    fillIn Ω K ⊆ filledHull K := fun z hz ↦ by
  rcases mem_fillIn_iff.mp hz with hzK | ⟨hz, hcpt, hsub⟩
  · exact subset_filledHull hzK
  · exact subset_filledHull_of_frontier_subset (hcpt.isBounded.subset subset_closure)
      (frontier_connectedComponentIn_sdiff_subset hΩK hsub)
      (mem_connectedComponentIn hz)

end MetricSpace

end TauCeti
