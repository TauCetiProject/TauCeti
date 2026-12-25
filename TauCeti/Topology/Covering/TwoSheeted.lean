/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Covering.Basic

import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.SeparatedMap

/-!
# Sections of coverings, and two-sheeted coverings

The image of a continuous section of a covering map is clopen. For a two-sheeted covering
`p : E → X` of a preconnected space the converse holds: a nonempty proper clopen subset of `E` meets
every fibre in exactly one point, so it is the image of a continuous section. Hence a two-sheeted
covering of a connected space has a continuous section if and only if its total space is
disconnected; both statements hold over the empty base.

Over a simply connected, locally path-connected space every covering with nonempty total space has a
continuous section, by lifting the identity.

## Main results

* `IsCoveringMap.isClopen_range_of_rightInverse`: the image of a continuous section of a covering
  map is clopen.
* `IsCoveringMap.exists_rightInverse_of_isClopen`: a nonempty proper clopen subset of the total
  space of a two-sheeted covering of a preconnected space is the image of a continuous section.
* `IsCoveringMap.exists_rightInverse_iff_not_connectedSpace`: a two-sheeted covering of a
  preconnected space has a continuous section if and only if its total space is not connected.
* `IsCoveringMap.exists_rightInverse_of_simplyConnectedSpace`: a covering of a simply connected,
  locally path-connected space has a continuous section through every point.
-/

public section

open Function Set

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- The image of a continuous section of a covering map is clopen. -/
theorem isClopen_range_of_rightInverse (hp : IsCoveringMap p) {s : X → E} (hs : Continuous s)
    (hsp : RightInverse s p) : IsClopen (range s) := by
  have hrange : range s = {e | (s ∘ p) e = id e} := by
    ext e
    exact ⟨by rintro ⟨x, rfl⟩; exact congrArg s (hsp x), fun h ↦ ⟨p e, h⟩⟩
  have hcomp : p ∘ s ∘ p = p ∘ id := funext fun e ↦ hsp (p e)
  rw [hrange]
  exact ⟨hp.isSeparatedMap.isClosed_eqLocus (hs.comp hp.continuous) continuous_id hcomp,
    hp.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus (hs.comp hp.continuous) continuous_id
      hcomp⟩

/-- A nonempty proper clopen subset of the total space of a two-sheeted covering of a preconnected
space is the image of a continuous section: the covering restricts to coverings of the base by the
subset and by its complement, both of which are therefore surjective, so the subset has exactly
one point in every fibre. -/
theorem exists_rightInverse_of_isClopen [PreconnectedSpace X] (hp : IsCoveringMap p)
    (h2 : ∀ x, (p ⁻¹' {x}).ncard = 2) {C : Set E} (hC : IsClopen C) (hC₀ : C.Nonempty)
    (hCuniv : C ≠ univ) : ∃ s : X → E, Continuous s ∧ RightInverse s p ∧ range s = C := by
  have hfin (x : X) : (p ⁻¹' {x}).Finite :=
    finite_of_ncard_ne_zero (by rw [h2 x]; exact two_ne_zero)
  have hsurj {t : Set E} (ht : IsClopen t) (ht₀ : t.Nonempty) (x : X) : ∃ e ∈ t, p e = x := by
    have := ht₀.to_subtype
    obtain ⟨e, he⟩ := (hp.domRestrict_of_isClopen hfin ht).surjective x
    exact ⟨e, e.property, he⟩
  choose s hsC hsp using hsurj hC hC₀
  choose r hrC hrp using hsurj hC.compl (nonempty_compl.2 hCuniv)
  have hunique (e : E) (he : e ∈ C) : s (p e) = e := by
    by_contra hne
    -- Otherwise the fibre through `e` contains the three points `e`, `s (p e)` and `r (p e)`.
    have hsub : ({e, s (p e), r (p e)} : Set E) ⊆ p ⁻¹' {p e} := by
      rintro y (rfl | rfl | rfl)
      exacts [rfl, hsp _, hrp _]
    have hthree : ({e, s (p e), r (p e)} : Set E).ncard = 3 := by
      refine ncard_eq_three.2 ⟨e, s (p e), r (p e), Ne.symm hne, ?_, ?_, rfl⟩
      · exact fun h ↦ hrC (p e) (h ▸ he)
      · exact fun h ↦ hrC (p e) (h ▸ hsC (p e))
    have := ncard_le_ncard hsub (hfin _)
    rw [hthree, h2] at this
    lia
  refine ⟨s, continuous_def.2 fun V hV ↦ ?_, hsp,
    (range_subset_iff.2 hsC).antisymm fun e he ↦ ⟨p e, hunique e he⟩⟩
  -- The preimage of `V` is the image of `V ∩ C` under the open map `p`.
  have hpre : s ⁻¹' V = p '' (V ∩ C) := by
    ext x
    refine ⟨fun hx ↦ ⟨s x, ⟨hx, hsC x⟩, hsp x⟩, ?_⟩
    rintro ⟨e, ⟨heV, heC⟩, rfl⟩
    rwa [mem_preimage, hunique e heC]
  rw [hpre]
  exact hp.isOpenMap _ (hV.inter hC.isOpen)

/-- A two-sheeted covering of a connected space has a continuous section if and only if its total
space is not connected. The base may be empty: then the total space is empty as well, so it is not
connected, and the empty map is a section. -/
theorem exists_rightInverse_iff_not_connectedSpace [PreconnectedSpace X] (hp : IsCoveringMap p)
    (h2 : ∀ x, (p ⁻¹' {x}).ncard = 2) :
    (∃ s : X → E, Continuous s ∧ RightInverse s p) ↔ ¬ ConnectedSpace E := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact iff_of_true ⟨isEmptyElim, continuous_of_const isEmptyElim, isEmptyElim⟩
      fun h ↦ hX.elim (p h.toNonempty.some)
  constructor
  · rintro ⟨s, hs, hsp⟩ hconn
    have huniv : range s = univ :=
      (hp.isClopen_range_of_rightInverse hs hsp).eq_univ ⟨s x₀, mem_range_self x₀⟩
    -- A section onto the total space has a single point in every fibre.
    have hsub : p ⁻¹' {x₀} ⊆ {s x₀} := by
      rintro e rfl
      obtain ⟨x, rfl⟩ := huniv.ge (mem_univ e)
      rw [hsp x, mem_singleton_iff]
    have := ncard_le_ncard hsub (finite_singleton _)
    rw [h2, ncard_singleton] at this
    lia
  · intro hnc
    have hne : Nonempty E :=
      (nonempty_of_ncard_ne_zero (by rw [h2 x₀]; exact two_ne_zero)).to_type
    rw [connectedSpace_iff_clopen] at hnc
    push Not at hnc
    obtain ⟨C, hC, hC₀, hCuniv⟩ := hnc hne
    obtain ⟨s, hs, hsp, -⟩ := hp.exists_rightInverse_of_isClopen h2 hC hC₀ hCuniv
    exact ⟨s, hs, hsp⟩

/-- A covering map of a simply connected, locally path-connected space has a continuous section
through every point of its total space. -/
theorem exists_rightInverse_of_simplyConnectedSpace [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (hp : IsCoveringMap p) (e₀ : E) :
    ∃ s : X → E, Continuous s ∧ RightInverse s p ∧ s (p e₀) = e₀ := by
  obtain ⟨s, ⟨hs₀, hs⟩, -⟩ := hp.existsUnique_continuousMap_lifts (ContinuousMap.id X) (p e₀) e₀
    (ContinuousMap.id_apply _).symm
  exact ⟨s, s.continuous, congrFun (hs.trans (ContinuousMap.coe_id X)), hs₀⟩

end IsCoveringMap
