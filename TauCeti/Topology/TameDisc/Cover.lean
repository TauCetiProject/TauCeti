/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.Topology.Arc.FiniteCrossing
public import TauCeti.Topology.TameDisc.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.FiniteCrossing
import TauCeti.Geometry.Manifold.CoordinateBall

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

## Main definitions

* `TauCeti.IsLocallyPlanar`: every point of the space is the centre of an openly embedded plane.
  Topological surfaces without boundary have this property.

## Main results

* `TauCeti.isLocallyPlanar_of_chartedSpace`: a space charted on the Euclidean plane is locally
  planar.
* `TauCeti.IsTameDisc.hasFiniteCrossings_frontier`: the frontier of a tame disc can be crossed
  finitely often.
* `TauCeti.HasFiniteCrossings.exists_isTameDisc`: a tame disc around a given disc in a chart whose
  frontier has finite intersection with a given set.
* `TauCeti.IsLocallyPlanar.exists_finite_isTameDisc_cover`: the covering by finitely many tame
  discs.
-/

public section

open Metric Set Topology

namespace TauCeti

/-- The space `X` is **locally planar** if for every point `x` there is an open embedding of the
plane into `X` that sends `0` to `x`. For Hausdorff second countable spaces this says that `X` is a
topological surface without boundary. -/
def IsLocallyPlanar (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ e : ℂ → X, IsOpenEmbedding e ∧ e 0 = x

/-- The definition of locally planar spaces, as an equivalence. -/
theorem isLocallyPlanar_iff {X : Type*} [TopologicalSpace X] :
    IsLocallyPlanar X ↔ ∀ x : X, ∃ e : ℂ → X, IsOpenEmbedding e ∧ e 0 = x :=
  Iff.rfl

/-- A space charted on the Euclidean plane, that is, a topological surface without boundary, is
locally planar. -/
theorem isLocallyPlanar_of_chartedSpace (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] : IsLocallyPlanar X := by
  intro x
  obtain ⟨κ, hκ, hκ0⟩ := isOpen_univ.exists_isOpenEmbedding_apply_zero_eq
    (E := EuclideanSpace ℝ (Fin 2)) (mem_univ x)
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  refine ⟨fun z ↦ κ (L z), isOpen_univ.isOpenEmbedding_subtypeVal.comp
    (hκ.comp L.toHomeomorph.isOpenEmbedding), ?_⟩
  simp only [L.map_zero, hκ0]

variable {X : Type*} [TopologicalSpace X] {D G : Set X} {p : X}

/-- In a locally planar space, a closed set has the local property `TauCeti.FiniteCrossingAt` at
every point outside it. -/
theorem IsLocallyPlanar.finiteCrossingAt_of_notMem (hX : IsLocallyPlanar X) (hG : IsClosed G)
    (hp : p ∉ G) : FiniteCrossingAt G p := by
  obtain ⟨e, he, rfl⟩ := hX p
  have h := (finiteCrossingAt_empty (0 : ℂ)).image he
  rw [image_empty] at h
  exact empty_union G ▸ h.union_of_notMem hG hp

/-- In a locally planar space the empty set has no exceptional points. -/
theorem IsLocallyPlanar.hasFiniteCrossings_empty (hX : IsLocallyPlanar X) :
    HasFiniteCrossings (∅ : Set X) :=
  hasFiniteCrossings_of_forall fun p ↦ hX.finiteCrossingAt_of_notMem isClosed_empty (notMem_empty p)

variable [T2Space X]

/-- The frontier of a tame disc in a locally planar Hausdorff space has no exceptional points: it
is the image of a round circle. -/
theorem IsTameDisc.hasFiniteCrossings_frontier (hX : IsLocallyPlanar X) (hD : IsTameDisc D) :
    HasFiniteCrossings (frontier D) := by
  obtain ⟨e, he, rfl⟩ := isTameDisc_iff.1 hD
  refine hasFiniteCrossings_of_forall fun p ↦ ?_
  by_cases hp : p ∈ range e
  · obtain ⟨z, rfl⟩ := hp
    exact he.frontier_image_closedBall ▸ (finiteCrossingAt_sphere 0 1 z).image he
  · refine hX.finiteCrossingAt_of_notMem isClosed_frontier fun hpD ↦ hp ?_
    exact image_subset_range e _ (he.frontier_image_closedBall.subset hpD)

/-- **A disc whose frontier has finitely many crossings.** Let `G` be a closed set in a Hausdorff
space `X` with finitely many exceptional points in the sense of `TauCeti.HasFiniteCrossings`. For
every open embedding `e` of the plane in `X`, the image of the closed unit disc lies in the interior
of a tame disc whose frontier meets `G` in finitely many points. -/
theorem HasFiniteCrossings.exists_isTameDisc (h : HasFiniteCrossings G) (hG : IsClosed G)
    {e : ℂ → X} (he : IsOpenEmbedding e) :
    ∃ D, IsTameDisc D ∧ e '' closedBall 0 1 ⊆ interior D ∧ (frontier D ∩ G).Finite := by
  obtain ⟨C, hC, hball, hfin⟩ := (h.preimage he).exists_isJordanCurve (hG.preimage he.continuous)
  obtain ⟨hD, hDf⟩ := he.isTameDisc_image_filledHull hC
  refine ⟨_, hD, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine (mem_interior_iff_notMem_frontier (mem_image_of_mem e (hball hz).1)).2 ?_
    rw [hDf, he.injective.mem_set_image]
    exact (hball hz).2
  · rw [hDf, ← image_inter_preimage]
    exact hfin.image e

/-- **A compact surface is covered by finitely many discs in general position.** A compact Hausdorff
space that is locally planar is covered by the interiors of finitely many tame discs, such that the
frontiers of any two different discs have only finitely many common points. -/
theorem IsLocallyPlanar.exists_finite_isTameDisc_cover [CompactSpace X] (hX : IsLocallyPlanar X) :
    ∃ 𝓓 : Set (Set X), 𝓓.Finite ∧ (∀ D ∈ 𝓓, IsTameDisc D) ∧
      (𝓓.Pairwise fun D D' ↦ (frontier D ∩ frontier D').Finite) ∧ ⋃ D ∈ 𝓓, interior D = univ := by
  choose e he he0 using hX
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ e x '' ball 0 1)
    (fun x ↦ (he x).isOpenMap _ isOpen_ball)
    fun x _ ↦ mem_iUnion.2 ⟨x, 0, mem_ball_self zero_lt_one, he0 x⟩
  suffices h : ∃ 𝓓 : Set (Set X), 𝓓.Finite ∧ (∀ D ∈ 𝓓, IsTameDisc D) ∧
      (𝓓.Pairwise fun D D' ↦ (frontier D ∩ frontier D').Finite) ∧
      ⋃ x ∈ t, e x '' ball 0 1 ⊆ ⋃ D ∈ 𝓓, interior D by
    obtain ⟨𝓓, h₁, h₂, h₃, h₄⟩ := h
    exact ⟨𝓓, h₁, h₂, h₃, univ_subset_iff.1 (ht.trans h₄)⟩
  clear ht
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨∅, finite_empty, by simp, pairwise_empty _, by simp⟩
  | insert x t _ ih =>
    obtain ⟨𝓓, hfin, htame, hpw, hcov⟩ := ih
    -- The union of the frontiers chosen so far can be crossed finitely often.
    have hG : HasFiniteCrossings (⋃₀ (frontier '' 𝓓)) := by
      refine HasFiniteCrossings.sUnion (hfin.image _)
        (IsLocallyPlanar.hasFiniteCrossings_empty fun x ↦ ⟨e x, he x, he0 x⟩) ?_ ?_ ?_
      · rintro _ ⟨D, -, rfl⟩
        exact isClosed_frontier
      · rintro _ ⟨D, hD, rfl⟩ _ ⟨D', hD', rfl⟩ hne
        exact hpw hD hD' fun h ↦ hne (h ▸ rfl)
      · rintro _ ⟨D, hD, rfl⟩
        exact (htame D hD).hasFiniteCrossings_frontier fun x ↦ ⟨e x, he x, he0 x⟩
    have hGc : IsClosed (⋃₀ (frontier '' 𝓓)) := (hfin.image _).isClosed_sUnion <| by
      rintro _ ⟨D, -, rfl⟩
      exact isClosed_frontier
    obtain ⟨D, hD, hsub, hDG⟩ := hG.exists_isTameDisc hGc (he x)
    have hDD' : ∀ D' ∈ 𝓓, (frontier D ∩ frontier D').Finite := fun D' hD' ↦
      hDG.subset (inter_subset_inter_right _ (subset_sUnion_of_mem (mem_image_of_mem _ hD')))
    refine ⟨insert D 𝓓, hfin.insert D, ?_, ?_, ?_⟩
    · rintro D' (rfl | hD')
      exacts [hD, htame D' hD']
    · exact hpw.insert fun D' hD' _ ↦ ⟨hDD' D' hD', inter_comm (frontier D) _ ▸ hDD' D' hD'⟩
    · rw [biUnion_insert, Finset.set_biUnion_insert]
      exact union_subset_union ((image_mono ball_subset_closedBall).trans hsub) hcov

end TauCeti
