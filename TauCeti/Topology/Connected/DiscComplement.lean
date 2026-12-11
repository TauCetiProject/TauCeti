/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Connected.Basic
public import TauCeti.Analysis.Normed.Module.Ball.Exterior
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Complements of finitely many embedded closed discs

Inside a preconnected set, deleting finitely many pairwise disjoint closed discs contained
in its interior preserves preconnectedness in real dimension greater than one. The coordinates
are open embeddings of a finite-dimensional real normed space, and each disc is the image of
a closed ball. Their coordinate neighborhoods may overlap: compactness allows each disc to
be surrounded by a small connected annulus avoiding all the other discs.
No differentiability or orientation is needed.

For an open original region the complement is also open, since the deleted union is closed.
The connected form starts with a connected set and proves that the complement is nonempty.
These results supply the open preconnected regions in which configurations can move while
the deleted discs stay fixed.
-/

public section

open Set Metric Topology

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X] [Finite ι]

/-- A finite union of continuous images of closed balls in a finite-dimensional real normed
space is closed in a Hausdorff space. -/
theorem TauCeti.isClosed_iUnion_image_closedBall
    {f : ι → E → X} (hf : ∀ i, Continuous (f i)) (c : ι → E) (r : ι → ℝ) :
    IsClosed (⋃ i, f i '' closedBall (c i) (r i)) :=
  isClosed_iUnion_of_finite fun i ↦
    ((isCompact_closedBall (c i) (r i)).image (hf i)).isClosed

/-- Removing finitely many continuous images of closed balls from an open set leaves an
open set. No disjointness of the images is required. -/
theorem IsOpen.sdiff_iUnion_image_closedBall {U : Set X} (hU : IsOpen U)
    {f : ι → E → X} (hf : ∀ i, Continuous (f i)) (c : ι → E) (r : ι → ℝ) :
    IsOpen (U \ ⋃ i, f i '' closedBall (c i) (r i)) :=
  hU.sdiff (TauCeti.isClosed_iUnion_image_closedBall hf c r)

namespace TauCeti

private theorem exists_disc_neighborhood {U : Set X} (hdim : 1 < Module.rank ℝ E)
    {f : ι → E → X} (hf : ∀ i, IsOpenEmbedding (f i)) (c : ι → E) (r : ι → ℝ)
    (hdis : Pairwise fun i j ↦ Disjoint (f i '' closedBall (c i) (r i))
      (f j '' closedBall (c j) (r j)))
    (hfU : ∀ i, f i '' closedBall (c i) (r i) ⊆ interior U)
    (i : ι) (hr : 0 ≤ r i) :
    ∃ V : Set X, IsOpen V ∧ f i '' closedBall (c i) (r i) ⊆ V ∧ V ⊆ U ∧
      (∀ j, i ≠ j → Disjoint V (f j '' closedBall (c j) (r j))) ∧
      IsConnected (V \ f i '' closedBall (c i) (r i)) := by
  let O := interior U \ ⋃ j ≠ i, f j '' closedBall (c j) (r j)
  have hO : IsOpen O := by
    simpa only [iUnion_subtype] using isOpen_interior.sdiff
      (isClosed_iUnion_image_closedBall (fun j : {j // j ≠ i} ↦ (hf j).continuous)
        (fun j ↦ c j) (fun j ↦ r j))
  have hDO : f i '' closedBall (c i) (r i) ⊆ O := subset_sdiff.mpr ⟨hfU i,
    disjoint_iUnion₂_right.mpr fun j hji ↦ hdis hji.symm⟩
  obtain ⟨R, hR, hRO⟩ := (hO.preimage (hf i).continuous).exists_gt_closedBall_subset
    (image_subset_iff.mp hDO)
  have hVO : f i '' ball (c i) R ⊆ O :=
    (image_mono ball_subset_closedBall).trans (image_subset_iff.mpr hRO)
  refine ⟨f i '' ball (c i) R, (hf i).isOpenMap _ isOpen_ball,
    image_mono (closedBall_subset_ball hR),
    hVO.trans (sdiff_subset.trans interior_subset), ?_, ?_⟩
  · exact fun j hji ↦ disjoint_iUnion₂_right.mp (subset_sdiff.mp hVO).2 j hji.symm
  · rw [← image_sdiff (hf i).injective]
    exact ((isPathConnected_ball_sdiff_closedBall hdim (c i) (hr.trans_lt hR) hR).image
      (hf i).continuous).isConnected

end TauCeti

/-- Deleting finitely many pairwise disjoint closed discs contained in the interior of a
preconnected set preserves preconnectedness in real dimension greater than one.
The coordinate neighborhoods need not be disjoint or contained in the original set. -/
theorem IsPreconnected.sdiff_iUnion_image_closedBall {U : Set X} (hU : IsPreconnected U)
    (hdim : 1 < Module.rank ℝ E) {f : ι → E → X}
    (hf : ∀ i, IsOpenEmbedding (f i)) (c : ι → E) (r : ι → ℝ)
    (hdis : Pairwise fun i j ↦ Disjoint (f i '' closedBall (c i) (r i))
      (f j '' closedBall (c j) (r j)))
    (hfU : ∀ i, f i '' closedBall (c i) (r i) ⊆ interior U) :
    IsPreconnected (U \ ⋃ i, f i '' closedBall (c i) (r i)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let D (i : ι) := f i '' closedBall (c i) (r i)
  have hD (i : ι) : IsClosed (D i) := by
    simpa only [iUnion_const] using
      TauCeti.isClosed_iUnion_image_closedBall (ι := Unit)
        (fun _ ↦ (hf i).continuous) (fun _ ↦ c i) (fun _ ↦ r i)
  have hV (i : ι) : ∃ V : Set X, IsOpen V ∧ D i ⊆ V ∧ V ⊆ U ∧
      (∀ j, i ≠ j → Disjoint V (D j)) ∧ IsPreconnected (V \ D i) := by
    by_cases hr : 0 ≤ r i
    · obtain ⟨V, hVo, hDV, hVU, hVdis, hVc⟩ :=
        TauCeti.exists_disc_neighborhood hdim hf c r hdis hfU i hr
      exact ⟨V, hVo, hDV, hVU, hVdis, hVc.isPreconnected⟩
    · refine ⟨∅, isOpen_empty, ?_, empty_subset _, fun _ _ ↦ empty_disjoint _, ?_⟩
      · simp [D, closedBall_eq_empty.mpr (lt_of_not_ge hr)]
      · simpa only [empty_sdiff] using (isPreconnected_empty : IsPreconnected (∅ : Set X))
  choose V hVo hDV hVU hVdis hVc using hV
  simpa only [Finset.mem_univ, iUnion_true] using
    hU.sdiff_biUnion_of_isPreconnected_sdiff Finset.univ (fun i _ ↦ hD i)
      (fun i _ ↦ hVo i) (fun i _ ↦ hDV i) (fun i _ ↦ hVU i)
      (fun i _ j _ hij ↦ hVdis i j hij) (fun i _ ↦ hVc i)

/-- The complement of pairwise disjoint embedded closed discs in an open preconnected region
is open and preconnected in real dimension greater than one. Only the discs themselves need
lie in the region. -/
theorem TauCeti.isOpen_isPreconnected_sdiff_iUnion_image_closedBall
    (hdim : 1 < Module.rank ℝ E) {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U)
    {e : ι → E → X} (he : ∀ j, IsOpenEmbedding (e j)) (c : ι → E) (r : ι → ℝ)
    (hed : Pairwise fun i j ↦ Disjoint (e i '' closedBall (c i) (r i))
      (e j '' closedBall (c j) (r j)))
    (heU : ∀ j, e j '' closedBall (c j) (r j) ⊆ U) :
    IsOpen (U \ ⋃ j, e j '' closedBall (c j) (r j)) ∧
      IsPreconnected (U \ ⋃ j, e j '' closedBall (c j) (r j)) :=
  ⟨hU.sdiff_iUnion_image_closedBall (fun j ↦ (he j).continuous) c r,
    hUc.sdiff_iUnion_image_closedBall hdim he c r hed
      (fun j ↦ by simpa only [hU.interior_eq] using heU j)⟩

/-- In real dimension greater than one, deleting finitely many pairwise disjoint closed
discs contained in the interior of a connected set leaves a connected, nonempty set. -/
theorem IsConnected.sdiff_iUnion_image_closedBall {U : Set X} (hU : IsConnected U)
    (hdim : 1 < Module.rank ℝ E) {f : ι → E → X}
    (hf : ∀ i, IsOpenEmbedding (f i)) (c : ι → E) (r : ι → ℝ)
    (hdis : Pairwise fun i j ↦ Disjoint (f i '' closedBall (c i) (r i))
      (f j '' closedBall (c j) (r j)))
    (hfU : ∀ i, f i '' closedBall (c i) (r i) ⊆ interior U) :
    IsConnected (U \ ⋃ i, f i '' closedBall (c i) (r i)) := by
  refine ⟨?_, hU.isPreconnected.sdiff_iUnion_image_closedBall hdim hf c r hdis hfU⟩
  obtain ⟨x, hx⟩ := hU.nonempty
  by_cases hxD : x ∈ ⋃ i, f i '' closedBall (c i) (r i)
  · obtain ⟨i, z, hz, -⟩ := mem_iUnion.mp hxD
    obtain ⟨V, -, -, hVU, hVdis, hVc⟩ :=
      TauCeti.exists_disc_neighborhood hdim hf c r hdis hfU i (nonneg_of_mem_closedBall hz)
    apply hVc.nonempty.mono
    refine subset_sdiff.mpr ⟨sdiff_subset.trans hVU, disjoint_iUnion_right.mpr fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst j
      exact disjoint_sdiff_self_left
    · exact (hVdis j (Ne.symm hji)).mono_left sdiff_subset
  · exact ⟨x, hx, hxD⟩
