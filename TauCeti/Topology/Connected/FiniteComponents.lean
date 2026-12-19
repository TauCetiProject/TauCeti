/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.ConnectedComponents

/-!
# Finitely many connected components from a compact frontier

A set whose frontier is compact, and which is connected near each of its frontier points, has only
finitely many connected components, in a locally connected, preconnected space
(`TauCeti.finite_connectedComponents_of_isCompact_frontier`). This is how finiteness of the
components of a domain is read off from local descriptions of its boundary, for instance from the
boundary charts of a Lipschitz domain.

Both hypotheses on the set are needed. In the plane, the union of the disjoint open discs of
radius `4⁻⁽ᵏ⁺¹⁾` centred at `(2⁻ᵏ, 0)`, `k ∈ ℕ`, has compact frontier but infinitely many
components, and is not connected near the origin; the union of the open strips
`k < x < k + 1/2`, `k ∈ ℤ`, has infinitely many components and is connected near each frontier
point, but its frontier is not compact.

For the complement of a compact set, a finite local component bound suffices if each
complementary component has frontier intersecting that set.

## Main declarations

* `TauCeti.finite_connectedComponents_of_isCompact_frontier`: a set with compact frontier whose
  part in some neighbourhood of each frontier point is preconnected has finitely many connected
  components.
* `TauCeti.finite_connectedComponents_compl_of_isCompact_of_finite_connectedComponents_nhds`:
  local finite component bounds
  along a compact boundary give global finiteness under the frontier intersection condition.

Adapted from [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
(revision `381ba51aca2ed7fbee89c3849cf635e6177b2298`):
`finite_connectedComponents_compl_of_locally_finite`.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- **Finitely many components from a compact frontier.** In a locally connected, preconnected
space, let `s` have compact frontier, and let every frontier point `x` of `s` have a neighbourhood
`N` for which `N ∩ s` is preconnected. Then `s` has only finitely many connected components. -/
theorem finite_connectedComponents_of_isCompact_frontier [LocallyConnectedSpace X]
    [PreconnectedSpace X] {s : Set X} (hs : IsCompact (frontier s))
    (hloc : ∀ x ∈ frontier s, ∃ N ∈ 𝓝 x, IsPreconnected (N ∩ s)) :
    Finite (ConnectedComponents s) := by
  choose N hN hNs using hloc
  obtain ⟨t, ht⟩ := hs.elim_nhds_subcover' (fun x hx ↦ interior (N x hx))
    fun x hx ↦ interior_mem_nhds.2 (hN x hx)
  set 𝒞 := (fun x : frontier s ↦ N x x.property ∩ s) '' (t : Set (frontier s))
  have hfin := Set.Finite.image_connectedComponentIn_sUnion (s := s) (t.finite_toSet.image _)
    (by rintro _ ⟨x, -, rfl⟩; exact hNs x x.property) (sUnion_subset (by
      rintro _ ⟨x, -, rfl⟩; exact inter_subset_right))
  -- Finitely many of the `N` cover the frontier of `s`, and each `N ∩ s` lies in one component.
  -- A component of `s` is the whole space, or it reaches the frontier of `s` inside some `N`.
  have hcomp (y : s) : connectedComponentIn s y ∈
      connectedComponentIn s '' ⋃₀ 𝒞 ∪ {univ} := by
    rcases (frontier (connectedComponentIn s y)).eq_empty_or_nonempty with hfr | ⟨z, hz⟩
    · exact .inr ((isClopen_iff_frontier_eq_empty.2 hfr).eq_univ
        ⟨y, mem_connectedComponentIn y.property⟩)
    have hzs : z ∈ frontier s := ⟨closure_mono (connectedComponentIn_subset s y) hz.1,
      frontier_connectedComponentIn_subset_compl_interior (F := s) y.val hz⟩
    obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (ht hzs)
    obtain ⟨w, hwN, hwC⟩ := mem_closure_iff.1 hz.1 _ isOpen_interior hzx
    refine .inl ⟨w, ⟨_, ⟨x, hxt, rfl⟩, interior_subset hwN,
      connectedComponentIn_subset s y hwC⟩, (connectedComponentIn_eq hwC).symm⟩
  apply finite_connectedComponents_iff_finite_image_connectedComponentIn.2
  exact (hfin.union (finite_singleton univ)).subset (image_subset_iff.2 fun y hy ↦ hcomp ⟨y, hy⟩)

/-- Local finiteness of the complementary components along a compact boundary
implies global finiteness when the frontier of every complementary component meets the boundary. -/
theorem finite_connectedComponents_compl_of_isCompact_of_finite_connectedComponents_nhds
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (hfront : ∀ x ∈ Kᶜ, (frontier (connectedComponentIn Kᶜ x) ∩ K).Nonempty)
    (hloc : ∀ x ∈ K, ∃ U : Set X,
      IsOpen U ∧ x ∈ U ∧ Finite (ConnectedComponents ((U \ K) : Set X))) :
    Finite (ConnectedComponents (Kᶜ : Set X)) := by
  classical
  choose U hopen hmem hfinite using fun x : K => hloc x x.property
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hopen (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩)
  let D (p : s) : Set X := U p.val \ K
  let inclusion (p : s) : D p → (Kᶜ : Set X) := fun z => ⟨z.val, z.property.2⟩
  have hcont (p : s) : Continuous (inclusion p) := continuous_subtypeVal.subtype_mk _
  let F : (Σ p : s, ConnectedComponents (D p)) → ConnectedComponents (Kᶜ : Set X) :=
    fun q => (hcont q.1).connectedComponentsMap q.2
  have (p : s) : Finite (ConnectedComponents (D p)) := hfinite p.val
  apply Finite.of_surjective F
  intro q
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
  obtain ⟨y, hyfront, hyK⟩ := hfront x x.property
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp (hs hyK)
  obtain ⟨z, hzU, hzcomp⟩ :=
    mem_closure_iff.mp (frontier_subset_closure hyfront) _ (hopen p) hyp
  have hzK : z ∈ Kᶜ := connectedComponentIn_subset Kᶜ x hzcomp
  refine ⟨⟨⟨p, hp⟩, ConnectedComponents.mk ⟨z, hzU, hzK⟩⟩, ?_⟩
  simp only [F, Continuous.connectedComponentsMap_mk, inclusion]
  apply ConnectedComponents.coe_eq_coe'.mpr
  rw [connectedComponentIn_eq_image x.property] at hzcomp
  obtain ⟨a, ha, rfl⟩ := hzcomp
  exact ha

end TauCeti
