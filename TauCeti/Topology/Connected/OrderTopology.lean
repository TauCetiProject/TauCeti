/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.Lattice
import TauCeti.Topology.Connected.CutPoint
import TauCeti.Topology.Connected.SeparationOrder
import TauCeti.Topology.Order.IntermediateValue
import TauCeti.Topology.Order.OrderEmbedding

/-!
# Cut points and the order topology

A point `x` of a connected space is a *cut point* if `{x}ᶜ` is not preconnected, and a *non-cut
point* if it is. In a preconnected linearly ordered space the non-cut points are the least and the
greatest element, if there are any. This file proves this, and a converse for compact spaces: if a
compact preconnected T₁ space has no non-cut points other than `a` and `b`, then its topology is the
order topology of a linear order with least element `a` and greatest element `b`. In particular the
space is Hausdorff, which is not assumed.

The converse does not ask that `a` and `b` are distinct, or that they are non-cut points. If the
space has more than one point, then it has two non-cut points
(`TauCeti.exists_ne_isPreconnected_compl_singleton`), so these are `a` and `b`; if it has only one
point, then `a = b`.

The T₁ property is needed: on `{0, 1, 2}` let the open sets be the whole space and the sets that do
not contain `1`. This space is compact and connected and its non-cut points are `0` and `2`, but it
is not Hausdorff. Compactness is needed too: `ℝ` has no non-cut points, and no linear order with a
least element induces its topology.

## Main results

* `IsMin.isPreconnected_compl_singleton` and `IsMax.isPreconnected_compl_singleton`: in a
  preconnected space with a continuous supremum, respectively infimum, a minimal, respectively
  maximal, element is a non-cut point.
* `TauCeti.isPreconnected_compl_singleton_iff_isMin_or_isMax`: in a preconnected linearly ordered
  space the non-cut points are the least and the greatest element.
* `TauCeti.exists_linearOrder_orderTopology_of_forall_isPreconnected_compl_singleton`: a compact
  preconnected T₁ space without non-cut points other than `a` and `b` has the order topology of a
  linear order with least element `a` and greatest element `b`.

## References

* S. B. Nadler, *Continuum Theory: An Introduction*, Dekker, 1992. 6.10 and 6.16.
-/

public section

open Set

variable {X : Type*} [TopologicalSpace X] {a b x : X}

/-- In a preconnected space with a continuous supremum, for instance in a preconnected linearly
ordered space, a minimal element is a non-cut point. -/
@[to_dual /-- In a preconnected space with a continuous infimum, for instance in a preconnected
linearly ordered space, a maximal element is a non-cut point. -/]
theorem IsMin.isPreconnected_compl_singleton [SemilatticeSup X] [ContinuousSup X]
    [PreconnectedSpace X] (hx : IsMin x) : IsPreconnected {x}ᶜ := by
  have hray {y : X} (hy : y ∈ ({x}ᶜ : Set X)) : Ici y ⊆ {x}ᶜ :=
    fun z hyz hzx ↦ hy (hx.eq_of_le (hyz.trans_eq hzx))
  exact isPreconnected_of_forall_pair fun y hy z hz ↦
    ⟨Ici y ∪ Ici z, union_subset (hray hy) (hray hz), .inl self_mem_Ici, .inr self_mem_Ici,
      TauCeti.isPreconnected_Ici_of_preconnectedSpace.union (y ⊔ z) le_sup_left le_sup_right
        TauCeti.isPreconnected_Ici_of_preconnectedSpace⟩

namespace TauCeti

/-- In a preconnected linearly ordered space, the non-cut points are the least and the greatest
element, if there are any. -/
@[simp]
theorem isPreconnected_compl_singleton_iff_isMin_or_isMax [LinearOrder X] [OrderClosedTopology X]
    [PreconnectedSpace X] : IsPreconnected {x}ᶜ ↔ IsMin x ∨ IsMax x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim IsMin.isPreconnected_compl_singleton
    IsMax.isPreconnected_compl_singleton⟩
  by_contra! hx
  obtain ⟨a, ha⟩ := not_isMin_iff.1 hx.1
  obtain ⟨b, hb⟩ := not_isMax_iff.1 hx.2
  exact h.ordConnected.out ha.ne hb.ne' ⟨ha.le, hb.le⟩ rfl

/-- **The order theorem.** If a compact preconnected T₁ space has no non-cut points other than `a`
and `b`, then its topology is the order topology of a linear order with least element `a` and
greatest element `b`. -/
theorem exists_linearOrder_orderTopology_of_forall_isPreconnected_compl_singleton [CompactSpace X]
    [PreconnectedSpace X] [T1Space X] (h : ∀ x : X, IsPreconnected {x}ᶜ → x = a ∨ x = b) :
    ∃ _ : LinearOrder X, OrderTopology X ∧ IsBot a ∧ IsTop b := by
  -- Every point other than `a` and `b` separates `a` from `b`.
  have hE (x : X) : x = a ∨ x = b ∨ ({x} : Set X).Separates a b := by
    by_contra! hx
    exact hx.2.2 <| isPreconnected_singleton.separates_of_forall_isPreconnected_compl_singleton
      (fun hx' ↦ (h x hx').elim hx.1 hx.2.1) (fun y _ ↦ h y) isCompact_univ (subset_univ _)
  obtain ⟨_, hlt⟩ := exists_linearOrder_separates a b
  -- So the space is homeomorphic to the subspace on which the separation order is defined.
  let f (x : X) : {x : X // x = a ∨ x = b ∨ ({x} : Set X).Separates a b} := ⟨x, hE x⟩
  have hf : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.of_comp_iff.1 .id
  have hsurj : Function.Surjective f := fun x ↦ ⟨x, rfl⟩
  have := hsurj.compactSpace hf.continuous
  have := orderTopology_of_lt_iff_separates hlt
  have hrange : (range f).OrdConnected := hsurj.range_eq ▸ ordConnected_univ
  exact ⟨LinearOrder.lift' f hf.injective,
    @Topology.IsInducing.orderTopology_of_ordConnected _ _ (LinearOrder.lift' f hf.injective)
      _ _ _ _ _ hf.isInducing (fun _ _ h ↦ h) hrange,
    fun x ↦ isBot_of_lt_iff_separates hlt (f x), fun x ↦ isTop_of_lt_iff_separates hlt (f x)⟩

end TauCeti
