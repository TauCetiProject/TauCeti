/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Order.Compact
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.Order.IntermediateValue

/-!
# One-point compactifications of linearly ordered spaces

The one-point compactification of `ℝ` is a circle, and removing two distinct points from it leaves a
set that is not preconnected. The same holds for every dense linear order with neither a least nor a
greatest element, with a topology for which the order is closed and closed bounded intervals are
compact.

## Main results

* `OnePoint.not_isPreconnected_compl_pair`: in the one-point compactification of such an order, the
  complement of any two distinct points is not preconnected.

## References

* R. Khanfir and B. Seguin, *Flimsy Spaces*, arXiv:2511.17745v1, 2025. Proposition 2.7, where the
  space is obtained from a linear order by identifying its least and its greatest element.
-/

public section

open Set
open scoped OnePoint

/-- Let `L` be a dense linear order with neither a least nor a greatest element, and with a topology
for which the order is closed and closed bounded intervals are compact, for instance a conditionally
complete such order with the order topology. In the one-point compactification of `L`, the
complement of any two distinct points is not preconnected. For `L = ℝ` the compactification is a
circle. -/
theorem OnePoint.not_isPreconnected_compl_pair {L : Type*} [LinearOrder L] [DenselyOrdered L]
    [NoMinOrder L] [NoMaxOrder L] [TopologicalSpace L] [OrderClosedTopology L] [CompactIccSpace L]
    (x y : OnePoint L) (hxy : x ≠ y) : ¬ IsPreconnected {x, y}ᶜ := by
  have hinf (a : L) : ¬ IsPreconnected ({∞, (a : OnePoint L)}ᶜ : Set (OnePoint L)) := by
    have h : ({∞, (a : OnePoint L)}ᶜ : Set (OnePoint L)) = (↑) '' ({a}ᶜ : Set L) := by
      rw [image_compl_eq_range_sdiff_image OnePoint.coe_injective, image_singleton,
        ← OnePoint.compl_infty, insert_eq, compl_union, sdiff_eq]
    rw [h, OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image]
    exact fun ha ↦ ha.isMin_or_isMax.elim (not_isMin a) (not_isMax a)
  have hlt {a b : L} (hab : a < b) :
      ¬ IsPreconnected ({(a : OnePoint L), (b : OnePoint L)}ᶜ : Set (OnePoint L)) := by
    have hsub : ({(a : OnePoint L), (b : OnePoint L)} : Set (OnePoint L)) ⊆ (↑) '' Icc a b := by
      rw [← image_pair]
      exact image_mono (pair_subset (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le))
    refine (toFinite _).isClosed.isOpen_compl.not_isPreconnected_iff.2
      ⟨(↑) '' Ioo a b, ((↑) '' Icc a b)ᶜ, OnePoint.isOpen_image_coe.2 isOpen_Ioo,
        OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_Icc, isCompact_Icc⟩,
        (nonempty_Ioo.2 hab).image _, ⟨∞, OnePoint.infty_notMem_image_coe⟩,
        disjoint_compl_right_iff_subset.2 (image_mono Ioo_subset_Icc_self), ?_⟩
    rw [← Icc_sdiff_both, image_sdiff OnePoint.coe_injective, image_pair, sdiff_eq, union_comm,
      union_inter_distrib_left, compl_union_self, univ_inter,
      union_eq_self_of_subset_left (compl_subset_compl.2 hsub)]
  induction x with
  | infty =>
    induction y with
    | infty => exact absurd rfl hxy
    | coe b => exact hinf b
  | coe a =>
    induction y with
    | infty => exact pair_comm (∞ : OnePoint L) a ▸ hinf a
    | coe b =>
      obtain hab | hab := (OnePoint.coe_injective.ne_iff.1 hxy).lt_or_gt
      · exact hlt hab
      · exact pair_comm (b : OnePoint L) a ▸ hlt hab
