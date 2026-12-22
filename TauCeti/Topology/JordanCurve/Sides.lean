/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sets.Opens
public import TauCeti.Topology.JordanCurve.Basic
import TauCeti.Topology.ConnectedComponents

/-!
# Sides of a Jordan curve and spaces with Jordan separation

A pair of *sides* of a set `J` of a topological space is a pair of disjoint open sets `A`, `B`
covering the complement of `J`, each of which has the whole of `J` in its closure
(`TauCeti.IsSidePair J A B`). A space *has Jordan separation*
(`TauCeti.HasJordanSeparation X`) when every Jordan curve in it has a pair of sides. The plane and
the sphere have Jordan separation, by the Jordan curve theorem, while the torus, the projective
plane and `ℝ³` do not: there some Jordan curve has a connected complement.

The definition asks neither that the sides be connected nor that the pair be unique. This is what
lets the property pass to open subsets (`TauCeti.HasJordanSeparation.of_isOpenEmbedding`): the
preimages of the sides of the image of a Jordan curve are sides of the curve. In an open subset
of the plane the sides of a Jordan curve need not be connected, and in a disconnected one they
need not be unique. The requirement that each side have the whole curve in its closure is what
excludes spaces with boundary such as the closed half plane, where a Jordan curve can touch the
boundary and be approached from only one side there.

Jordan separation is the topological input of the Poincaré–Bendixson theory of flows on
surfaces: an orbit arc closed up by an arc of a transversal is a Jordan curve, and one of its sides
traps the rest of the orbit. The basic facts used there are recorded for side pairs: each side
has frontier `J` and closure `A ∪ J`, every neighbourhood of a point of `J` meets both sides, and a
preconnected set off `J` lies in one side.

## Main definitions

* `TauCeti.IsSidePair J A B`: `A` and `B` are a pair of sides of `J`.
* `TauCeti.HasJordanSeparation X`: every Jordan curve in `X` has a pair of sides.

## Main results

* `TauCeti.IsSidePair.closure_left`, `TauCeti.IsSidePair.frontier_left`: the closure of a side is
  the side together with `J`, and its frontier is `J`.
* `TauCeti.IsSidePair.inter_left_nonempty_of_mem_nhds`: every neighbourhood of a point of `J`
  meets each side.
* `TauCeti.IsSidePair.subset_or_subset`, `TauCeti.IsSidePair.subset_left`: a preconnected set
  disjoint from `J` lies in one side, namely in any side that it meets.
* `TauCeti.IsSidePair.preimage`: sides pull back along open embeddings, and
  `TauCeti.IsSidePair.preimage_of_isEmbedding` along embeddings that are open near the curve.
* `TauCeti.IsSidePair.natCard_connectedComponents_compl_eq_two`: if both sides are connected, the
  complement of `J` has exactly two connected components.
* `TauCeti.HasJordanSeparation.of_isOpenEmbedding`: a space with an open embedding into a space
  with Jordan separation has Jordan separation; in particular so has every open subset
  (`IsOpen.hasJordanSeparation`, `TauCeti.instHasJordanSeparationOpens`), and the property is
  invariant under homeomorphisms (`Homeomorph.hasJordanSeparation_iff`).

## References

* K. Ciesielski, *The Poincaré–Bendixson theorem: from Poincaré to the XXIst century*, Cent. Eur.
  J. Math. 10 (2012), 2110–2128, Theorems 7.2 and 7.3 (dichotomic 2-manifolds).
-/

public section

open Set Topology

namespace TauCeti

variable {X W : Type*} [TopologicalSpace X] [TopologicalSpace W] {J A B s : Set X} {p : X}

/-- `A` and `B` are a *pair of sides* of `J`: disjoint open sets covering the complement of `J`,
each of which has the whole of `J` in its closure. -/
structure IsSidePair (J A B : Set X) : Prop where
  /-- The first side is open. -/
  isOpen_left : IsOpen A
  /-- The second side is open. -/
  isOpen_right : IsOpen B
  /-- The two sides are disjoint. -/
  disjoint : Disjoint A B
  /-- The two sides cover the complement of `J`. -/
  union_eq : A ∪ B = Jᶜ
  /-- Every point of `J` is in the closure of the first side. -/
  subset_closure_left : J ⊆ closure A
  /-- Every point of `J` is in the closure of the second side. -/
  subset_closure_right : J ⊆ closure B

namespace IsSidePair

/-- The two members of a pair of sides may be exchanged. -/
theorem symm (h : IsSidePair J A B) : IsSidePair J B A where
  isOpen_left := h.isOpen_right
  isOpen_right := h.isOpen_left
  disjoint := h.disjoint.symm
  union_eq := by rw [union_comm, h.union_eq]
  subset_closure_left := h.subset_closure_right
  subset_closure_right := h.subset_closure_left

/-- The first side does not meet `J`. -/
theorem disjoint_left (h : IsSidePair J A B) : Disjoint A J :=
  subset_compl_iff_disjoint_right.mp (h.union_eq ▸ subset_union_left)

/-- The second side does not meet `J`. -/
theorem disjoint_right (h : IsSidePair J A B) : Disjoint B J :=
  h.symm.disjoint_left

/-- The complement of the second side is the first side together with `J`. -/
theorem compl_right (h : IsSidePair J A B) : Bᶜ = A ∪ J := by
  ext x
  by_cases hx : x ∈ J
  · simp [hx, Set.disjoint_right.mp h.disjoint_right hx]
  · have hxAB : x ∈ A ∪ B := h.union_eq ▸ hx
    constructor
    · exact fun hxB ↦ Or.inl (hxAB.resolve_right hxB)
    · rintro (hxA | hxJ)
      · exact Set.disjoint_left.mp h.disjoint hxA
      · exact absurd hxJ hx

/-- The complement of the first side is the second side together with `J`. -/
theorem compl_left (h : IsSidePair J A B) : Aᶜ = B ∪ J :=
  h.symm.compl_right

/-- The closure of the first side is the side together with `J`. -/
theorem closure_left (h : IsSidePair J A B) : closure A = A ∪ J := by
  refine Subset.antisymm ?_ (union_subset subset_closure h.subset_closure_left)
  rw [← h.compl_right]
  exact closure_minimal h.disjoint.subset_compl_right h.isOpen_right.isClosed_compl

/-- The closure of the second side is the side together with `J`. -/
theorem closure_right (h : IsSidePair J A B) : closure B = B ∪ J :=
  h.symm.closure_left

/-- The frontier of the first side is `J`. -/
theorem frontier_left (h : IsSidePair J A B) : frontier A = J := by
  rw [frontier, h.closure_left, h.isOpen_left.interior_eq, union_sdiff_left,
    h.disjoint_left.symm.sdiff_eq_left]

/-- The frontier of the second side is `J`. -/
theorem frontier_right (h : IsSidePair J A B) : frontier B = J :=
  h.symm.frontier_left

/-- A set with a pair of sides is closed. -/
theorem isClosed (h : IsSidePair J A B) : IsClosed J :=
  h.frontier_left ▸ isClosed_frontier

/-- If `J` is nonempty, so is each of its sides. -/
theorem nonempty_left (h : IsSidePair J A B) (hJ : J.Nonempty) : A.Nonempty :=
  closure_nonempty_iff.mp (hJ.mono h.subset_closure_left)

/-- If `J` is nonempty, so is each of its sides. -/
theorem nonempty_right (h : IsSidePair J A B) (hJ : J.Nonempty) : B.Nonempty :=
  h.symm.nonempty_left hJ

/-- Every neighbourhood of a point of `J` meets the first side. -/
theorem inter_left_nonempty_of_mem_nhds (h : IsSidePair J A B) (hp : p ∈ J) (hs : s ∈ 𝓝 p) :
    (s ∩ A).Nonempty :=
  mem_closure_iff_nhds.mp (h.subset_closure_left hp) s hs

/-- Every neighbourhood of a point of `J` meets the second side. -/
theorem inter_right_nonempty_of_mem_nhds (h : IsSidePair J A B) (hp : p ∈ J) (hs : s ∈ 𝓝 p) :
    (s ∩ B).Nonempty :=
  h.symm.inter_left_nonempty_of_mem_nhds hp hs

/-- A preconnected set disjoint from `J` lies in one of its sides. -/
theorem subset_or_subset (h : IsSidePair J A B) (hs : IsPreconnected s) (hsJ : Disjoint s J) :
    s ⊆ A ∨ s ⊆ B :=
  hs.subset_or_subset h.isOpen_left h.isOpen_right h.disjoint
    (h.union_eq ▸ hsJ.subset_compl_right)

/-- A preconnected set disjoint from `J` that meets the first side lies in it. -/
theorem subset_left (h : IsSidePair J A B) (hs : IsPreconnected s) (hsJ : Disjoint s J)
    (hsA : (s ∩ A).Nonempty) : s ⊆ A :=
  hs.subset_left_of_subset_union h.isOpen_left h.isOpen_right h.disjoint
    (h.union_eq ▸ hsJ.subset_compl_right) hsA

/-- A preconnected set disjoint from `J` that meets the second side lies in it. -/
theorem subset_right (h : IsSidePair J A B) (hs : IsPreconnected s) (hsJ : Disjoint s J)
    (hsB : (s ∩ B).Nonempty) : s ⊆ B :=
  h.symm.subset_left hs hsJ hsB

/-- **Sides pull back along embeddings that are open near the curve.** If `e : W → X` is an
embedding whose range is a neighbourhood of every point of the image `e '' J` of a set `J ⊆ W`, and
`A`, `B` are sides of `e '' J`, then their preimages are sides of `J`. An example with range not
open is the inclusion of a closed annulus in the plane, for a curve `J` in the open annulus. -/
theorem preimage_of_isEmbedding {J : Set W} {e : W → X} (he : IsEmbedding e)
    (hJ : ∀ p ∈ J, range e ∈ 𝓝 (e p)) (h : IsSidePair (e '' J) A B) :
    IsSidePair J (e ⁻¹' A) (e ⁻¹' B) := by
  have hcl : ∀ {D : Set X}, e '' J ⊆ closure D → J ⊆ closure (e ⁻¹' D) := by
    intro D hD p hp
    rw [he.isInducing.closure_eq_preimage_closure_image, mem_preimage,
      image_preimage_eq_inter_range]
    exact mem_closure_iff_nhds.2 fun s hs ↦ by
      obtain ⟨x, ⟨hxs, hxr⟩, hxD⟩ :=
        mem_closure_iff_nhds.1 (hD (mem_image_of_mem e hp)) _ (Filter.inter_mem hs (hJ p hp))
      exact ⟨x, hxs, hxD, hxr⟩
  exact
    { isOpen_left := h.isOpen_left.preimage he.continuous
      isOpen_right := h.isOpen_right.preimage he.continuous
      disjoint := h.disjoint.preimage e
      union_eq := by rw [← preimage_union, h.union_eq, preimage_compl, he.injective.preimage_image]
      subset_closure_left := hcl h.subset_closure_left
      subset_closure_right := hcl h.subset_closure_right }

/-- **Sides pull back along open embeddings.** If `e : W → X` is an open embedding and `A`, `B`
are sides of the image `e '' J` of a set `J ⊆ W`, then their preimages are sides of `J`. -/
theorem preimage {J : Set W} {e : W → X} (he : IsOpenEmbedding e) (h : IsSidePair (e '' J) A B) :
    IsSidePair J (e ⁻¹' A) (e ⁻¹' B) :=
  h.preimage_of_isEmbedding he.isEmbedding fun p _ ↦ he.isOpen_range.mem_nhds (mem_range_self p)

/-- A connected side is the component in `Jᶜ` of each of its points. -/
theorem connectedComponentIn_eq_left (h : IsSidePair J A B) (hA : IsPreconnected A) (hp : p ∈ A) :
    connectedComponentIn Jᶜ p = A := by
  have hAJ : A ⊆ Jᶜ := h.union_eq ▸ subset_union_left
  refine Subset.antisymm ?_ (hA.subset_connectedComponentIn hp hAJ)
  exact h.subset_left isPreconnected_connectedComponentIn
    (disjoint_compl_left.mono_left (connectedComponentIn_subset _ _))
    ⟨p, mem_connectedComponentIn (hAJ hp), hp⟩

/-- A connected side is the component in `Jᶜ` of each of its points. -/
theorem connectedComponentIn_eq_right (h : IsSidePair J A B) (hB : IsPreconnected B)
    (hp : p ∈ B) : connectedComponentIn Jᶜ p = B :=
  h.symm.connectedComponentIn_eq_left hB hp

/-- If both sides of `J` are connected, the complement of `J` has exactly two connected
components. -/
theorem natCard_connectedComponents_compl_eq_two (h : IsSidePair J A B) (hA : IsConnected A)
    (hB : IsConnected B) : Nat.card (ConnectedComponents ↥Jᶜ) = 2 := by
  obtain ⟨x, hx⟩ := hA.nonempty
  obtain ⟨y, hy⟩ := hB.nonempty
  have hxJ : x ∈ Jᶜ := h.union_eq ▸ Or.inl hx
  have hyJ : y ∈ Jᶜ := h.union_eq ▸ Or.inr hy
  have hxA := h.connectedComponentIn_eq_left hA.isPreconnected hx
  have hyB := h.connectedComponentIn_eq_right hB.isPreconnected hy
  rw [Nat.card_eq_two_iff]
  refine ⟨ConnectedComponents.mk ⟨x, hxJ⟩, ConnectedComponents.mk ⟨y, hyJ⟩, fun hxy ↦ ?_,
    eq_univ_of_forall fun c ↦ ?_⟩
  · rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hxJ hyJ, hxA, hyB] at hxy
    exact Set.disjoint_left.mp h.disjoint hx (hxy ▸ hx)
  · obtain ⟨⟨z, hz⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [mem_insert_iff, mem_singleton_iff,
      ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hz hxJ,
      ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hz hyJ, hxA, hyB]
    exact (h.union_eq ▸ hz : z ∈ A ∪ B).imp (h.connectedComponentIn_eq_left hA.isPreconnected)
      (h.connectedComponentIn_eq_right hB.isPreconnected)

end IsSidePair

/-- Being a pair of sides does not depend on the order of the two sides. -/
theorem isSidePair_comm : IsSidePair J A B ↔ IsSidePair J B A :=
  ⟨IsSidePair.symm, IsSidePair.symm⟩

variable (X) in
/-- A topological space *has Jordan separation* when every Jordan curve `J` in it has a pair of
sides: disjoint open sets covering `Jᶜ`, each with the whole of `J` in its closure. The sides
need be neither connected nor unique. -/
class HasJordanSeparation : Prop where
  /-- Every Jordan curve has a pair of sides. -/
  protected exists_isSidePair {J : Set X} : IsJordanCurve J → ∃ A B, IsSidePair J A B

/-- In a space with Jordan separation, every Jordan curve has a pair of sides. -/
theorem IsJordanCurve.exists_isSidePair [HasJordanSeparation X] {J : Set X}
    (hJ : IsJordanCurve J) : ∃ A B, IsSidePair J A B :=
  HasJordanSeparation.exists_isSidePair hJ

/-- **Jordan separation passes along open embeddings.** If `e : W → X` is an open embedding and
`X` has Jordan separation, so has `W`: the preimages of the sides of `e '' J` are sides of `J`. -/
theorem HasJordanSeparation.of_isOpenEmbedding [HasJordanSeparation X] {e : W → X}
    (he : IsOpenEmbedding e) : HasJordanSeparation W where
  exists_isSidePair {J} hJ := by
    obtain ⟨A, B, h⟩ := (hJ.of_homeomorph (he.isEmbedding.homeomorphImage J)).exists_isSidePair
    exact ⟨_, _, h.preimage he⟩

/-- Jordan separation is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.hasJordanSeparation_iff (e : W ≃ₜ X) :
    HasJordanSeparation W ↔ HasJordanSeparation X :=
  ⟨fun _ ↦ .of_isOpenEmbedding e.symm.isOpenEmbedding,
    fun _ ↦ .of_isOpenEmbedding e.isOpenEmbedding⟩

/-- **An open subset of a space with Jordan separation has Jordan separation.** -/
theorem _root_.IsOpen.hasJordanSeparation [HasJordanSeparation X] {U : Set X} (hU : IsOpen U) :
    HasJordanSeparation U :=
  .of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal

/-- An open subset of a space with Jordan separation, as a bundled `TopologicalSpace.Opens`, has
Jordan separation. -/
instance instHasJordanSeparationOpens [HasJordanSeparation X] (U : TopologicalSpace.Opens X) :
    HasJordanSeparation U :=
  U.isOpen.hasJordanSeparation

end TauCeti
