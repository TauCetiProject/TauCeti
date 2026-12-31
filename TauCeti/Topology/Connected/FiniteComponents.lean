/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.ConnectedComponents

/-!
# Finitely many connected components from a compact or finite frontier

A set with compact frontier and finitely many components in some neighborhood of each frontier
point has finitely many connected components in a locally connected, preconnected space
(`IsCompact.finite_connectedComponents_of_frontier`). This is how finiteness of the
components of a domain is read off from local descriptions of its boundary, for instance from the
boundary charts of a Lipschitz domain.

Both hypotheses on the set are needed. In the plane, the union of the disjoint open discs of
radius `4⁻⁽ᵏ⁺¹⁾` centred at `(2⁻ᵏ, 0)`, `k ∈ ℕ`, has compact frontier but infinitely many
components in every neighborhood of the origin; the union of the open strips
`k < x < k + 1/2`, `k ∈ ℤ`, has infinitely many components and is connected near each frontier
point, but its frontier is not compact.

For the complement of a compact set, a finite local component bound suffices if each
complementary component has frontier intersecting that set.

Without local connectedness, a closed set with finite frontier has finitely many connected
components if it meets only finitely many components of the space
(`IsClosed.finite_connectedComponents_of_finite_frontier`). The set must be closed: in the Hawaiian
earring, the complement of the common point of the circles has a one-point frontier and infinitely
many components.

## Main declarations

* `Set.Finite.finite_connectedComponents_of_forall_isClopen`: a space in which a finite set meets
  every nonempty clopen set has finitely many connected components.
* `IsClosed.finite_connectedComponents_of_finite_frontier`: a closed set with finite frontier that
  meets finitely many connected components of the space has finitely many connected components.
* `Set.Finite.ncard_image_connectedComponentIn_sUnion_le`: a finite cover by preconnected sets
  meets at most as many connected components as it has members.
* `ConnectedComponents.range_carrierIn`: the range of `ConnectedComponents.carrierIn` is the set of
  ambient connected components `connectedComponentIn s x` for `x ∈ s`.
* `TauCeti.natCard_connectedComponents_eq_ncard_image_connectedComponentIn`: the number of connected
  components of a subset equals the number of distinct ambient connected component sets.
* `IsCompact.finite_connectedComponents_of_frontier`: a compact frontier and finite
  local component counts give a finite global component count.
* `IsCompact.finite_setOf_closure_carrierIn_inter_nonempty`: a local finite-component bound
  along a compact set bounds the number of components whose closure meets that set.
* `IsCompact.finite_connectedComponents_compl_of_finite_connectedComponents_nhds`:
  local finite component bounds
  along a compact boundary give global finiteness under the frontier intersection condition.

Adapted from [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
(revision `381ba51aca2ed7fbee89c3849cf635e6177b2298`):
`finite_connectedComponents_compl_of_locally_finite`.
-/

public section

open Function Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- If a finite set meets every nonempty clopen set, the space has finitely many connected
components. -/
theorem _root_.Set.Finite.finite_connectedComponents_of_forall_isClopen {F : Set X} (hF : F.Finite)
    (h : ∀ s : Set X, IsClopen s → s.Nonempty → (s ∩ F).Nonempty) :
    Finite (ConnectedComponents X) := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  -- more disjoint nonempty clopen sets than `F` has points, each with a point of `F`
  obtain ⟨U, hU, hUn, hUd, -⟩ :=
    ConnectedComponents.exists_fun_isClopen_of_infinite X (F.ncard + 1) (Nat.succ_pos _)
  choose f hfU hfF using fun i ↦ h (U i) (hU i) (hUn i)
  have hf : Injective f := fun i j hij ↦ hUd.eq
    (not_disjoint_iff.2 ⟨f i, hfU i, hij ▸ hfU j⟩)
  have hcard := ncard_le_ncard (range_subset_iff.2 hfF) hF
  rw [ncard_range_of_injective hf, Nat.card_fin] at hcard
  exact Nat.not_succ_le_self _ hcard

/-- **Finitely many components from a finite frontier.** A closed set with finite frontier that
meets only finitely many connected components of the space has finitely many connected components.
In a space with finitely many connected components, for instance in a preconnected space, the
hypothesis `hc` is `Set.toFinite _`. -/
theorem _root_.IsClosed.finite_connectedComponents_of_finite_frontier {s : Set X}
    (hs : IsClosed s) (hf : (frontier s).Finite)
    (hc : (ConnectedComponents.mk '' s).Finite) : Finite (ConnectedComponents s) := by
  -- one point in each component of `X` that meets `s`, together with the frontier of `s`
  have hF : (frontier s ∪ surjInv (ConnectedComponents.surjective_coe (X := X)) ''
      (ConnectedComponents.mk '' s)).Finite := hf.union (hc.image _)
  refine (hF.preimage Subtype.val_injective.injOn).finite_connectedComponents_of_forall_isClopen
    fun b hb ⟨y, hy⟩ ↦ ?_
  by_contra hbF
  have hbf : ∀ z ∈ b, (z : X) ∉ frontier s := fun z hz hz' ↦ hbF ⟨z, hz, .inl hz'⟩
  -- a clopen subset of `s` that misses the frontier is clopen in `X`
  have hbX : IsClopen (Subtype.val '' b) := by
    refine ⟨hs.isClosedMap_subtypeVal b hb.isClosed, isOpen_iff_mem_nhds.2 ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hzs : s ∈ 𝓝 (z : X) := mem_interior_iff_mem_nhds.1
      (self_sdiff_frontier s ▸ ⟨z.property, hbf z hz⟩)
    rw [← map_nhds_subtypeVal_eq_nhds z.property hzs]
    exact Filter.image_mem_map (hb.isOpen.mem_nhds hz)
  -- so it contains the component of `y` in `X`, and the point chosen there
  obtain ⟨z, hz, hzy⟩ := hbX.connectedComponent_subset (mem_image_of_mem _ hy)
    (ConnectedComponents.coe_eq_coe'.1
      (surjInv_eq ConnectedComponents.surjective_coe (ConnectedComponents.mk (y : X))))
  exact hbF ⟨z, hz, .inr ⟨_, mem_image_of_mem _ y.property, hzy.symm⟩⟩

/-- A finite cover `𝒞` by preconnected sets meets at most `𝒞.ncard` connected components of any
containing set `s`. -/
theorem _root_.Set.Finite.ncard_image_connectedComponentIn_sUnion_le {s : Set X} {𝒞 : Set (Set X)}
    (h𝒞 : 𝒞.Finite) (hc : ∀ t ∈ 𝒞, IsPreconnected t) (hsub : ⋃₀ 𝒞 ⊆ s) :
    (connectedComponentIn s '' ⋃₀ 𝒞).ncard ≤ 𝒞.ncard := by
  classical
  let f : Set X → Set X := fun t => if h : t.Nonempty then connectedComponentIn s h.some else ∅
  have hinc : connectedComponentIn s '' ⋃₀ 𝒞 ⊆ f '' 𝒞 := by
    rintro _ ⟨x, ⟨t, ht, hxt⟩, rfl⟩
    have hne : t.Nonempty := ⟨x, hxt⟩
    refine ⟨t, ht, ?_⟩
    simp only [f, dite_eq_left hne]
    have hts : t ⊆ s := (subset_sUnion_of_mem ht).trans hsub
    exact connectedComponentIn_eq ((hc t ht).subset_connectedComponentIn hne.some_mem hts hxt)
  exact (ncard_le_ncard hinc (h𝒞.image f)).trans (ncard_image_le h𝒞)

/-- The ambient carriers of the connected components of `s` are the sets
`connectedComponentIn s x` for `x ∈ s`. -/
@[simp]
theorem _root_.ConnectedComponents.range_carrierIn (s : Set X) :
    range (ConnectedComponents.carrierIn (s := s)) = connectedComponentIn s '' s := by
  rw [← (ConnectedComponents.surjective_coe (X := s)).range_comp ConnectedComponents.carrierIn,
    image_eq_range]
  simp [Function.comp_def]

/-- The number of connected components of `s` equals the number of distinct ambient connected
component sets `connectedComponentIn s x` for `x ∈ s`. -/
theorem natCard_connectedComponents_eq_ncard_image_connectedComponentIn (s : Set X) :
    Nat.card (ConnectedComponents s) = (connectedComponentIn s '' s).ncard := by
  rw [← Set.ncard_range_of_injective ConnectedComponents.carrierIn_injective,
    ConnectedComponents.range_carrierIn]

/-- Finitely many local components near each point of a compact set imply that only finitely
many components of `S` have closure meeting the compact set. -/
theorem _root_.IsCompact.finite_setOf_closure_carrierIn_inter_nonempty {S K : Set X}
    (hK : IsCompact K)
    (hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 x, Finite (ConnectedComponents (U ∩ S : Set X))) :
    {q : ConnectedComponents S | (closure q.carrierIn ∩ K).Nonempty}.Finite := by
  classical
  choose U hmem hfinite using fun x : K => hloc x x.property
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun p => interior (U p))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr
      ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hmem ⟨x, hx⟩)⟩)
  let D (p : s) : Set X := U p.val ∩ S
  let inclusion (p : s) : D p → S := Set.inclusion inter_subset_right
  have hcont (p : s) : Continuous (inclusion p) := continuous_inclusion _
  let F : (Σ p : s, ConnectedComponents (D p)) → ConnectedComponents S :=
    fun q => (hcont q.1).connectedComponentsMap q.2
  have (p : s) : Finite (ConnectedComponents (D p)) := hfinite p.val
  apply (finite_range F).subset
  intro q hq
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
  rw [mem_ofPred_eq, ConnectedComponents.carrierIn_mk] at hq
  obtain ⟨y, hycomp, hyK⟩ := hq
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp (hs hyK)
  obtain ⟨z, hzU, hzcomp⟩ := mem_closure_iff.mp hycomp _ isOpen_interior hyp
  have hzS : z ∈ S := connectedComponentIn_subset S x hzcomp
  refine ⟨⟨⟨p, hp⟩, ConnectedComponents.mk ⟨z, interior_subset hzU, hzS⟩⟩, ?_⟩
  simp only [F, Continuous.connectedComponentsMap_mk, inclusion, Set.inclusion]
  exact ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr hzcomp

/-- **Finitely many components from a compact frontier.** In a locally connected, preconnected
space, let `s` have compact frontier, and let every frontier point `x` of `s` have a neighbourhood
`N` for which `N ∩ s` has finitely many connected components. Then `s` has only finitely many
connected components. -/
theorem _root_.IsCompact.finite_connectedComponents_of_frontier [LocallyConnectedSpace X]
    [PreconnectedSpace X] {s : Set X} (hs : IsCompact (frontier s))
    (hloc : ∀ x ∈ frontier s, ∃ N ∈ 𝓝 x, Finite (ConnectedComponents (N ∩ s : Set X))) :
    Finite (ConnectedComponents s) := by
  have hfin := hs.finite_setOf_closure_carrierIn_inter_nonempty (S := s) hloc
  have hwhole : {q : ConnectedComponents s | q.carrierIn = univ}.Subsingleton := by
    intro q hq r hr
    exact ConnectedComponents.carrierIn_injective (hq.trans hr.symm)
  apply Finite.of_finite_univ
  apply (hfin.union hwhole.finite).subset
  intro q _
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q
  rw [mem_union, mem_ofPred_eq, mem_ofPred_eq, ConnectedComponents.carrierIn_mk]
  rcases (frontier (connectedComponentIn s y)).eq_empty_or_nonempty with hfr | ⟨z, hz⟩
  · exact .inr ((isClopen_iff_frontier_eq_empty.2 hfr).eq_univ
      ⟨y, mem_connectedComponentIn y.property⟩)
  exact .inl ⟨z, hz.1, closure_mono (connectedComponentIn_subset s y) hz.1,
    frontier_connectedComponentIn_subset_compl_interior (F := s) y.val hz⟩

/-- Local finiteness of the complementary components in a neighborhood of each point of a
compact boundary implies global finiteness when the frontier of every complementary component
meets the boundary. The witnessing neighborhoods need not be open. -/
theorem _root_.IsCompact.finite_connectedComponents_compl_of_finite_connectedComponents_nhds
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (hfront : ∀ x ∈ Kᶜ, (frontier (connectedComponentIn Kᶜ x) ∩ K).Nonempty)
    (hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 x, Finite (ConnectedComponents ((U \ K) : Set X))) :
    Finite (ConnectedComponents (Kᶜ : Set X)) := by
  have hfin := hK.finite_setOf_closure_carrierIn_inter_nonempty (S := Kᶜ) fun x hx ↦ by
    obtain ⟨U, hU, hfinite⟩ := hloc x hx
    refine ⟨U, hU, ?_⟩
    exact Eq.mp (congrArg (fun V : Set X ↦ Finite (ConnectedComponents V))
      (Set.sdiff_eq U K)) hfinite
  apply Finite.of_finite_univ
  apply hfin.subset
  intro q _
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
  rw [mem_ofPred_eq, ConnectedComponents.carrierIn_mk]
  obtain ⟨y, hyfront, hyK⟩ := hfront x x.property
  exact ⟨y, frontier_subset_closure hyfront, hyK⟩

end TauCeti
