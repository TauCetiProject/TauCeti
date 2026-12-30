/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocallyPlanar
public import TauCeti.Topology.Arc.FiniteCrossing
public import TauCeti.Topology.TameDisc.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.FiniteCrossing
import TauCeti.Analysis.Normed.Module.Ball.OpenEmbedding

/-!
# Covering a compact surface by discs whose boundaries meet finitely often

Every compact Hausdorff surface without boundary is covered by the interiors of finitely many tame
closed discs whose frontiers have finite pairwise intersections
(`TauCeti.IsLocallyPlanar.exists_finite_isTameDisc_cover`). This is the first step in the proof of
Radó's theorem that such a surface can be triangulated.

The discs are chosen one after the other. Suppose that finitely many discs have been chosen, and let
`G` be the union of their frontiers. Given a chart, we need a disc that contains a given smaller
disc and whose frontier meets `G` finitely often. Away from the finitely many intersection points,
`G` looks locally like a round circle in the plane, by the definition of tame discs as images of the
closed unit disc under open embeddings of the plane. So `G` can be crossed finitely often in the
sense of `TauCeti.HasFiniteCrossings`, and there is a Jordan curve in the chart that encloses the
smaller disc and has finite intersection with `G`
(`TauCeti.HasFiniteCrossings.exists_isJordanCurve`). By the Schoenflies theorem it bounds a tame
disc. In this way no chosen disc has to be moved again.

## Main results

* `TauCeti.IsTameDisc.hasFiniteCrossings_frontier`: the frontier of a tame disc can be crossed
  finitely often.
* `TauCeti.HasFiniteCrossings.exists_isTameDisc`: a tame disc around a given disc in a chart whose
  frontier has finite intersection with a given closed set that can be crossed finitely often.
* `TauCeti.IsLocallyPlanar.exists_finite_isTameDisc_cover_of_isCompact`: the covering of a compact
  subset of a surface by finitely many tame discs in given neighbourhoods, whose frontiers also have
  finite intersection with a given closed set.
* `TauCeti.IsLocallyPlanar.exists_finite_isTameDisc_cover`: the covering by finitely many tame
  discs.
-/

public section

open Metric Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {D G : Set X} {p : X}

/-- In a locally planar space, a closed set has the local property `TauCeti.FiniteCrossingAt` at
every point outside it. -/
theorem IsLocallyPlanar.finiteCrossingAt_of_notMem (hX : IsLocallyPlanar X) (hG : IsClosed G)
    (hp : p ∉ G) : FiniteCrossingAt G p := by
  obtain ⟨e, he, rfl⟩ := isLocallyPlanar_iff.1 hX p
  have h := (finiteCrossingAt_empty (0 : ℂ)).image he
  rw [image_empty] at h
  exact empty_union G ▸ h.union_of_notMem hG hp

/-- In a locally planar space the empty set has only finitely many exceptional points. -/
theorem IsLocallyPlanar.hasFiniteCrossings_empty (hX : IsLocallyPlanar X) :
    HasFiniteCrossings (∅ : Set X) :=
  hasFiniteCrossings_of_forall fun p ↦ hX.finiteCrossingAt_of_notMem isClosed_empty (notMem_empty p)

variable [T2Space X]

/-- The frontier of a tame disc in a locally planar Hausdorff space has only finitely many
exceptional points, since it is the image of a round circle. -/
theorem IsTameDisc.hasFiniteCrossings_frontier (hX : IsLocallyPlanar X) (hD : IsTameDisc D) :
    HasFiniteCrossings (frontier D) := by
  obtain ⟨e, he, rfl⟩ := isTameDisc_iff.1 hD
  refine hasFiniteCrossings_of_forall fun p ↦ ?_
  by_cases hp : p ∈ range e
  · obtain ⟨z, rfl⟩ := hp
    exact he.frontier_image_closedBall 0 one_ne_zero ▸ (finiteCrossingAt_sphere 0 1 z).image he
  · refine hX.finiteCrossingAt_of_notMem isClosed_frontier fun hpD ↦ hp ?_
    exact image_subset_range e _ ((he.frontier_image_closedBall 0 one_ne_zero).subset hpD)

/-- **A disc whose frontier has finitely many crossings.** Let `G` be a closed set in a Hausdorff
space `X` with finitely many exceptional points in the sense of `TauCeti.HasFiniteCrossings`. For
every open embedding `e` of the plane in `X`, the image of the closed unit disc lies in the interior
of a tame disc in the range of `e` whose frontier meets `G` in finitely many points. -/
theorem HasFiniteCrossings.exists_isTameDisc (h : HasFiniteCrossings G) (hG : IsClosed G)
    {e : ℂ → X} (he : IsOpenEmbedding e) :
    ∃ D, IsTameDisc D ∧ D ⊆ range e ∧ e '' closedBall 0 1 ⊆ interior D ∧
      (frontier D ∩ G).Finite := by
  obtain ⟨C, hC, hball, hfin⟩ := (h.preimage he).exists_isJordanCurve (hG.preimage he.continuous)
  obtain ⟨hD, hDf⟩ := he.isTameDisc_image_filledHull hC
  refine ⟨_, hD, image_subset_range _ _, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine (mem_interior_iff_notMem_frontier (mem_image_of_mem e (hball hz).1)).2 ?_
    rw [hDf, he.injective.mem_set_image]
    exact (hball hz).2
  · rw [hDf, ← image_inter_preimage]
    exact hfin.image e

/-- **A compact subset of a surface is covered by finitely many discs in general position.** Let `S`
be a compact subset of a locally planar Hausdorff space, let `U x` be a neighbourhood of `x` for
every `x ∈ S`, and let `G` be a closed set that can be crossed finitely often. Then `S` is covered
by the interiors of finitely many tame discs, each of which lies in one of the sets `U x`, whose
frontiers meet each other and `G` in finitely many points. -/
theorem IsLocallyPlanar.exists_finite_isTameDisc_cover_of_isCompact (hX : IsLocallyPlanar X)
    {S : Set X} (hS : IsCompact S) (hG : IsClosed G) (hGc : HasFiniteCrossings G) {U : X → Set X}
    (hU : ∀ x ∈ S, U x ∈ 𝓝 x) :
    ∃ 𝓓 : Set (Set X), 𝓓.Finite ∧ (∀ D ∈ 𝓓, IsTameDisc D) ∧ (∀ D ∈ 𝓓, ∃ x ∈ S, D ⊆ U x) ∧
      (∀ D ∈ 𝓓, (frontier D ∩ G).Finite) ∧
      (𝓓.Pairwise fun D D' ↦ (frontier D ∩ frontier D').Finite) ∧ S ⊆ ⋃ D ∈ 𝓓, interior D := by
  have hchart (x : S) := hX.exists_isOpenEmbedding_range_subset isOpen_interior
    (mem_interior_iff_mem_nhds.2 (hU x x.property))
  choose e he he0 heU using hchart
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun x ↦ e x '' ball 0 1)
    (fun x ↦ (he x).isOpenMap _ isOpen_ball)
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, 0, mem_ball_self zero_lt_one, he0 ⟨x, hx⟩⟩
  suffices h : ∃ 𝓓 : Set (Set X), 𝓓.Finite ∧ (∀ D ∈ 𝓓, IsTameDisc D) ∧
      (∀ D ∈ 𝓓, ∃ x ∈ S, D ⊆ U x) ∧ (∀ D ∈ 𝓓, (frontier D ∩ G).Finite) ∧
      (𝓓.Pairwise fun D D' ↦ (frontier D ∩ frontier D').Finite) ∧
      ⋃ x ∈ t, e x '' ball 0 1 ⊆ ⋃ D ∈ 𝓓, interior D by
    obtain ⟨𝓓, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
    exact ⟨𝓓, h₁, h₂, h₃, h₄, h₅, ht.trans h₆⟩
  clear ht
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨∅, finite_empty, by simp, by simp, by simp, pairwise_empty _, by simp⟩
  | insert x t _ ih =>
    obtain ⟨𝓓, hfin, htame, hsubU, hDG, hpw, hcov⟩ := ih
    -- The union of `G` and the frontiers chosen so far can be crossed finitely often.
    let 𝒜 : Set (Set X) := insert G (frontier '' 𝓓)
    have h𝒜 : 𝒜.Finite := (hfin.image _).insert G
    have hcl : ∀ A ∈ 𝒜, IsClosed A :=
      forall_mem_insert.2 ⟨hG, forall_mem_image.2 fun _ _ ↦ isClosed_frontier⟩
    have h𝒜c : HasFiniteCrossings (⋃₀ 𝒜) := by
      refine .sUnion h𝒜 hX.hasFiniteCrossings_empty hcl ?_ <| forall_mem_insert.2
        ⟨hGc, forall_mem_image.2 fun D hD ↦ (htame D hD).hasFiniteCrossings_frontier hX⟩
      refine Pairwise.insert ?_ (forall_mem_image.2 fun D hD _ ↦
        ⟨inter_comm (frontier D) G ▸ hDG D hD, hDG D hD⟩)
      rintro _ ⟨D, hD, rfl⟩ _ ⟨D', hD', rfl⟩ hne
      exact hpw hD hD' fun h ↦ hne (h ▸ rfl)
    obtain ⟨D, hD, hDe, hsub, hD𝒜⟩ := h𝒜c.exists_isTameDisc (h𝒜.isClosed_sUnion hcl) (he x)
    have hDA : ∀ A ∈ 𝒜, (frontier D ∩ A).Finite := fun A hA ↦
      hD𝒜.subset (inter_subset_inter_right _ (subset_sUnion_of_mem hA))
    have hDD' : ∀ D' ∈ 𝓓, (frontier D ∩ frontier D').Finite := fun D' hD' ↦
      hDA _ (mem_insert_of_mem _ (mem_image_of_mem _ hD'))
    refine ⟨insert D 𝓓, hfin.insert D, forall_mem_insert.2 ⟨hD, htame⟩, forall_mem_insert.2
      ⟨⟨x, x.property, (hDe.trans (heU x)).trans interior_subset⟩, hsubU⟩,
      forall_mem_insert.2 ⟨hDA G (mem_insert _ _), hDG⟩, ?_, ?_⟩
    · exact hpw.insert fun D' hD' _ ↦ ⟨hDD' D' hD', inter_comm (frontier D) _ ▸ hDD' D' hD'⟩
    · rw [biUnion_insert, Finset.set_biUnion_insert]
      exact union_subset_union ((image_mono ball_subset_closedBall).trans hsub) hcov

/-- **A compact surface is covered by finitely many discs in general position.** A compact Hausdorff
space that is locally planar is covered by the interiors of finitely many tame discs, such that the
frontiers of any two different discs have only finitely many common points. -/
theorem IsLocallyPlanar.exists_finite_isTameDisc_cover [CompactSpace X] (hX : IsLocallyPlanar X) :
    ∃ 𝓓 : Set (Set X), 𝓓.Finite ∧ (∀ D ∈ 𝓓, IsTameDisc D) ∧
      (𝓓.Pairwise fun D D' ↦ (frontier D ∩ frontier D').Finite) ∧ ⋃ D ∈ 𝓓, interior D = univ := by
  obtain ⟨𝓓, h₁, h₂, -, -, h₃, h₄⟩ := hX.exists_finite_isTameDisc_cover_of_isCompact isCompact_univ
    isClosed_empty hX.hasFiniteCrossings_empty (U := fun _ ↦ univ) fun _ _ ↦ Filter.univ_mem
  exact ⟨𝓓, h₁, h₂, h₃, univ_subset_iff.1 h₄⟩

end TauCeti
