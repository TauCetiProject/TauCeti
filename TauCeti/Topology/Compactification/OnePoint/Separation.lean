/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactness.CompactlyCoherentSpace

/-!
# Separation properties of the one-point compactification

The one-point compactification of a Hausdorff space `X` is Hausdorff only if `X` is locally compact.
A weaker separation property survives much more often: every compact subset of `OnePoint X` is
closed exactly when the compact subsets of `X` are closed and determine its topology. So for a
metrizable space `X` that is not locally compact, such as `ℚ` or an infinite-dimensional normed
space, the space `OnePoint X` is not Hausdorff, but the image in it of every compact space under a
continuous map is closed.

## Main declarations

* `OnePoint.t2Space_iff`: `OnePoint X` is Hausdorff if and only if `X` is Hausdorff and locally
  compact.
* `OnePoint.forall_isCompact_isClosed_iff`: compact subsets of `OnePoint X` are closed if and only
  if compact subsets of `X` are closed and `X` is compactly coherent.
* `OnePoint.isClosed_of_isCompact`: this holds for `X` Hausdorff and compactly coherent.

## References

* A. Wilansky, *Between T₁ and T₂*, Amer. Math. Monthly 74 (1967), 261–266.
-/

public section

open Set Topology
open scoped OnePoint Set.Notation

namespace OnePoint

variable {X : Type*} [TopologicalSpace X]

/-- The one-point compactification of `X` is Hausdorff if and only if `X` is Hausdorff and locally
compact. -/
theorem t2Space_iff : T2Space (OnePoint X) ↔ T2Space X ∧ LocallyCompactSpace X :=
  ⟨fun _ ↦ ⟨isOpenEmbedding_coe.isEmbedding.t2Space, isOpenEmbedding_coe.locallyCompactSpace⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Every compact subset of the one-point compactification of `X` is closed if and only if every
compact subset of `X` is closed and the compact subsets of `X` determine its topology. -/
theorem forall_isCompact_isClosed_iff :
    (∀ K : Set (OnePoint X), IsCompact K → IsClosed K) ↔
      (∀ K : Set X, IsCompact K → IsClosed K) ∧ CompactlyCoherentSpace X := by
  refine ⟨fun h ↦ ?_, fun ⟨hX, _⟩ K hK ↦ ?_⟩
  · have hX (K : Set X) (hK : IsCompact K) : IsClosed K :=
      (isClosed_image_coe.1 (h _ (hK.image continuous_coe))).1
    refine ⟨hX, .of_isClosed fun A hA ↦ ?_⟩
    -- If `A` meets compact sets in closed sets, then `A ∪ {∞}` is compact.
    have hc : IsCompact (insert ∞ ((↑) '' A) : Set (OnePoint X)) := by
      refine isCompact_of_finite_subcover fun U hU hAU ↦ ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hAU (mem_insert _ _))
      -- The part of `A` outside a neighbourhood of `∞` is closed in a compact set.
      set C : Set X := (((↑) : X → OnePoint X) ⁻¹' U i)ᶜ
      have hC : IsCompact C := ((isOpen_iff_of_mem hi).1 (hU i)).2
      have : CompactSpace C := isCompact_iff_compactSpace.1 hC
      have hAC : IsCompact (C ∩ A) := by
        simpa only [Subtype.image_preimage_coe] using
          (hA C hC).isCompact.image continuous_subtypeVal
      obtain ⟨t, ht⟩ := (hAC.image continuous_coe).elim_finite_subcover U hU
        ((image_mono inter_subset_right).trans ((subset_insert _ _).trans hAU))
      classical
      refine ⟨insert i t, ?_⟩
      rw [Finset.set_biUnion_insert]
      rintro z (rfl | ⟨x, hx, rfl⟩)
      · exact .inl hi
      · by_cases hxU : (x : OnePoint X) ∈ U i
        · exact .inl hxU
        · exact .inr (ht ⟨x, ⟨hxU, hx⟩, rfl⟩)
    have hpre : ((↑) : X → OnePoint X) ⁻¹' insert ∞ ((↑) '' A) = A := by
      ext x
      simp
    exact hpre ▸ (isClosed_iff_of_mem (mem_insert _ _)).1 (h _ hc)
  · -- A compact subset of `X` remains closed in `OnePoint X`, so it meets `K` in a compact set.
    have key (C : Set X) (hC : IsCompact C) : IsCompact (C ∩ (↑) ⁻¹' K) := by
      rw [isOpenEmbedding_coe.isEmbedding.isCompact_iff, image_inter_preimage, inter_comm]
      exact hK.inter_right (isClosed_image_coe.2 ⟨hX C hC, hC⟩)
    by_cases hinf : ∞ ∈ K
    · refine (isClosed_iff_of_mem hinf).2 ((CompactlyCoherentSpace.isClosed_iff _).2 fun C hC ↦ ?_)
      simpa using (hX _ (key C hC)).preimage (continuous_subtypeVal (p := (· ∈ C)))
    · obtain ⟨L, rfl⟩ := subset_range_iff_exists_image_eq.1
        ((subset_compl_singleton_iff.2 hinf).trans_eq compl_infty)
      have hL := isOpenEmbedding_coe.isEmbedding.isCompact_iff.2 hK
      exact isClosed_image_coe.2 ⟨hX L hL, hL⟩

/-- If `X` is Hausdorff and compactly coherent, for instance metrizable, then every compact subset
of the one-point compactification of `X` is closed, even if `X` is not locally compact and the
compactification is therefore not Hausdorff. -/
theorem isClosed_of_isCompact [T2Space X] [CompactlyCoherentSpace X] {K : Set (OnePoint X)}
    (hK : IsCompact K) : IsClosed K :=
  forall_isCompact_isClosed_iff.2 ⟨fun _ ↦ IsCompact.isClosed, inferInstance⟩ K hK

end OnePoint
