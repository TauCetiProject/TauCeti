/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Basic
public import TauCeti.Topology.Connected.Separates
import TauCeti.Topology.Connected.Complement
import TauCeti.Topology.Order.Compact

/-!
# The separation order

Let `p` and `q` be points of a preconnected space. The points that separate `p` from `q` are
arranged on a line from `p` to `q`: a point `x` comes before a point `y` if `{x}` separates `p` from
`y`. Together with `p`, as the least element, and `q`, as the greatest one, they form a linearly
ordered set. If the space is T₁, the open rays of this order are open in the subspace topology.

The subspace topology can be strictly finer than the order topology. In the closure of the graph of
`sin (1 / t)`, `0 < t ≤ 1`, the points that separate `(0, 0)` from `(1, sin 1)` are those of the
graph other than its end, and in the order those of height `1` tend to `(0, 0)`. But if the space is
T₁, and `p`, `q` and the points that separate them form a compact subspace, then the two topologies
agree, because an order topology is Hausdorff. This applies to a compact connected T₁ space in which
every point other than `p` and `q` separates `p` from `q`. If moreover such a space is separable and
`p ≠ q`, then it is homeomorphic to the unit interval.

## Main results

* `Set.Separates.trans`: in a preconnected space, if a preconnected set `s` separates `p` from `y`
  and `{y}` separates `p` from `z`, then `s` separates `p` from `z`.
* `Set.Separates.separates_singleton_iff`: if a preconnected set `s` and a point `y` outside it both
  separate `p` from `q`, then `y` separates `p` from a given point of `s` if and only if `s`
  separates `y` from `q`. So exchanging `p` and `q` reverses the order.
* `TauCeti.exists_linearOrder_separates`: the separation order is a linear order.
* `TauCeti.isBot_of_lt_iff_separates` and `TauCeti.isTop_of_lt_iff_separates`: its least element is
  `p` and its greatest element is `q`.
* `TauCeti.subtype_topology_le_topology_of_lt_iff_separates`: in a T₁ space the order topology of
  the separation order is coarser than the subspace topology.
* `TauCeti.orderTopology_of_lt_iff_separates`: in a preconnected T₁ space the two topologies agree
  if `p`, `q` and the points that separate `p` from `q` form a compact subspace.

## References

* S. B. Nadler, *Continuum Theory: An Introduction*, Dekker, 1992. 6.11–6.13 and 6.15.
* J. G. Hocking and G. S. Young, *Topology*, Addison-Wesley, 1961. Theorem 2-21.
-/

public section

open Set Topology

variable {X : Type*} [TopologicalSpace X] {s : Set X} {p q x y z : X}

namespace Set.Separates

/-- In a preconnected space, if a preconnected set `s` separates `p` from `y`, and `{y}` separates
`p` from `z`, then `s` separates `p` from `z`. -/
protected theorem trans [PreconnectedSpace X] (h : s.Separates p y) (hs : IsPreconnected s)
    (h' : ({y} : Set X).Separates p z) : s.Separates p z := by
  obtain ⟨u, v, hp, hy, huv, hu, hv⟩ := separates_def.1 h
  by_cases hz : z ∈ v
  · exact separates_def.2 ⟨u, v, hp, hz, huv, hu, hv⟩
  -- Otherwise `p` and `z` lie in the preconnected set `s ∪ u`, which misses `y`.
  have hsu : IsPreconnected (s ∪ u) :=
    hs.union_of_compl_eq_union (union_comm u v ▸ huv.symm) hv.symm hu.symm
  have hz' : z ∈ s ∪ u := or_iff_not_imp_left.2 fun hzs ↦ (huv.ge hzs).resolve_right hz
  obtain ⟨_, hy', rfl⟩ := h'.inter_nonempty hsu (.inr hp) hz'
  exact absurd hy (hu.notMem_of_mem_left (subset_closure (hy'.resolve_left h.notMem_right)))

/-- In a preconnected space, if a preconnected set `s` separates `p` from `y`, then `{y}` does not
separate `p` from any point of `s`. -/
theorem not_separates_singleton [PreconnectedSpace X] (h : s.Separates p y) (hs : IsPreconnected s)
    (hx : x ∈ s) : ¬ ({y} : Set X).Separates p x :=
  fun h' ↦ (h.trans hs h').notMem_right hx

/-- In a preconnected space let `p` and `q` be separated by a preconnected set `s`, and also by a
point `y` outside `s`. Then `{y}` separates `p` from a given point of `s` if and only if `s`
separates `y` from `q`. -/
theorem separates_singleton_iff [PreconnectedSpace X] (h : s.Separates p q) (hs : IsPreconnected s)
    (h' : ({y} : Set X).Separates p q) (hy : y ∉ s) (hx : x ∈ s) :
    ({y} : Set X).Separates p x ↔ s.Separates y q := by
  have hxy : x ∉ ({y} : Set X) := notMem_singleton_iff.2 (ne_of_mem_of_not_mem hx hy)
  exact ⟨fun hpx ↦ (h.separates_or_separates hy).resolve_left fun hpy ↦
      hpy.not_separates_singleton hs hx hpx,
    fun hyq ↦ (h'.separates_or_separates hxy).resolve_right fun hxq ↦
      hyq.symm.not_separates_singleton hs hx hxq.symm⟩

end Set.Separates

namespace TauCeti

/-- **The separation order.** In a preconnected space, `p`, `q` and the points that separate `p`
from `q` have a linear order in which `x < y` if and only if `x = p ≠ y` or `{x}` separates `p` from
`y`. -/
theorem exists_linearOrder_separates [PreconnectedSpace X] (p q : X) :
    ∃ _ : LinearOrder {x : X // x = p ∨ x = q ∨ ({x} : Set X).Separates p q},
      ∀ x y : {x : X // x = p ∨ x = q ∨ ({x} : Set X).Separates p q},
        x < y ↔ (x : X) = p ∧ (y : X) ≠ p ∨ ({(x : X)} : Set X).Separates p y := by
  classical
  let r (x y : {x : X // x = p ∨ x = q ∨ ({x} : Set X).Separates p q}) : Prop :=
    (x : X) = p ∧ (y : X) ≠ p ∨ ({(x : X)} : Set X).Separates p y
  have hr : IsStrictTotalOrder _ r :=
    { irrefl := by
        rintro x (⟨hx, hx'⟩ | hx)
        · exact hx' hx
        · exact hx.notMem_right (mem_singleton _)
      trans := by
        rintro x y z (⟨hx, _⟩ | hxy) (⟨hy, hz⟩ | hyz)
        · exact .inl ⟨hx, hz⟩
        · exact .inl ⟨hx, hyz.ne.symm⟩
        · exact absurd hy hxy.ne.symm
        · exact .inr (hxy.trans isPreconnected_singleton hyz)
      trichotomous := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy hyx
        by_contra hne
        replace hne : x ≠ y := fun h ↦ hne (Subtype.ext h)
        simp only [r, not_or, not_and_not_right] at hxy hyx
        have hxp : x ≠ p := fun h ↦ hne (h.trans (hxy.1 h).symm)
        have hyp : y ≠ p := fun h ↦ hne ((hyx.1 h).trans h.symm)
        rcases hx.resolve_left hxp with rfl | hx
        · exact hyx.2 ((hy.resolve_left hyp).resolve_left hne.symm)
        rcases hy.resolve_left hyp with rfl | hy
        · exact hxy.2 hx
        have hyx' : y ∉ ({x} : Set X) := notMem_singleton_iff.2 hne.symm
        exact (hx.separates_or_separates hyx').elim hxy.2 fun h ↦ hyx.2 <|
          (hx.separates_singleton_iff isPreconnected_singleton hy hyx' (mem_singleton x)).2 h }
  exact ⟨linearOrderOfSTO r, fun _ _ ↦ Iff.rfl⟩

/-- The point `p` is the least element of the separation order from `p` to `q`. -/
theorem isBot_of_lt_iff_separates [Preorder {x : X // x = p ∨ x = q ∨ ({x} : Set X).Separates p q}]
    (h : ∀ x y : {x : X // x = p ∨ x = q ∨ ({x} : Set X).Separates p q},
      x < y ↔ (x : X) = p ∧ (y : X) ≠ p ∨ ({(x : X)} : Set X).Separates p y) :
    IsBot (⟨p, .inl rfl⟩ : {x : X // x = p ∨ x = q ∨ ({x} : Set X).Separates p q}) := by
  rintro ⟨x, hx⟩
  obtain rfl | hxp := eq_or_ne x p
  · exact le_rfl
  · exact ((h _ _).2 (.inl ⟨rfl, hxp⟩)).le

/-- The point `q` is the greatest element of the separation order from `p` to `q`. -/
theorem isTop_of_lt_iff_separates [Preorder {x : X // x = p ∨ x = q ∨ ({x} : Set X).Separates p q}]
    (h : ∀ x y : {x : X // x = p ∨ x = q ∨ ({x} : Set X).Separates p q},
      x < y ↔ (x : X) = p ∧ (y : X) ≠ p ∨ ({(x : X)} : Set X).Separates p y) :
    IsTop (⟨q, .inr (.inl rfl)⟩ : {x : X // x = p ∨ x = q ∨ ({x} : Set X).Separates p q}) := by
  rintro ⟨x, hx⟩
  obtain rfl | hxq := eq_or_ne x q
  · exact le_rfl
  · refine ((h _ _).2 ?_).le
    exact hx.imp (fun hxp ↦ ⟨hxp, hxp ▸ hxq.symm⟩) fun hx ↦ hx.resolve_left hxq

/-- In a preconnected T₁ space the order topology of the separation order from `p` to `q` is coarser
than the subspace topology. -/
theorem subtype_topology_le_topology_of_lt_iff_separates [PreconnectedSpace X] [T1Space X]
    [Preorder {x : X // x = p ∨ x = q ∨ ({x} : Set X).Separates p q}]
    (h : ∀ x y : {x : X // x = p ∨ x = q ∨ ({x} : Set X).Separates p q},
      x < y ↔ (x : X) = p ∧ (y : X) ≠ p ∨ ({(x : X)} : Set X).Separates p y) :
    (instTopologicalSpaceSubtype :
      TopologicalSpace {x : X // x = p ∨ x = q ∨ ({x} : Set X).Separates p q}) ≤
        Preorder.topology _ := by
  refine le_generateFrom ?_
  rintro _ ⟨x, rfl | rfl⟩
  · have hx : Ioi x = Subtype.val ⁻¹' ({y | (x : X) = p ∧ y ≠ p} ∪
        {y | ({(x : X)} : Set X).Separates p y}) := ext fun y ↦ h x y
    rw [hx]
    exact ((isOpen_const.and isOpen_compl_singleton).union
      (isClosed_singleton.isOpen_setOf_separates p)).preimage continuous_subtypeVal
  · by_cases hxp : (x : X) = p
    · obtain rfl : x = ⟨p, .inl rfl⟩ := Subtype.ext hxp
      rw [(isBot_of_lt_iff_separates h).isMin.Iio_eq]
      exact isOpen_empty
    by_cases hxq : (x : X) = q
    · have hx : Iio x = Subtype.val ⁻¹' {q}ᶜ := ext fun y ↦
        ⟨fun hyx hyq ↦ hyx.ne (Subtype.ext (hyq.trans hxq.symm)), fun hyq ↦ (h y x).2 <|
          y.property.imp (⟨·, hxp⟩) fun hy ↦ hxq.symm ▸ hy.resolve_left hyq⟩
      rw [hx]
      exact isOpen_compl_singleton.preimage continuous_subtypeVal
    -- Now `{x}` separates `p` from `q`, and `y < x` if and only if `{x}` separates `q` from `y`.
    have hpq := (x.property.resolve_left hxp).resolve_left hxq
    have hx : Iio x = Subtype.val ⁻¹' {y | ({(x : X)} : Set X).Separates q y} := by
      ext y
      rw [mem_Iio, h, mem_preimage, mem_ofPred_eq, separates_comm (p := q)]
      obtain hyp | hyq | hy := y.property
      · simp [hyp, hxp, hpq]
      · simp [hyq, hpq.ne.symm, hpq.not_separates_singleton isPreconnected_singleton]
      · have hyp : (y : X) ≠ p := (notMem_singleton_iff.1 hy.notMem_left).symm
        by_cases hyx : (y : X) = x
        · grind
        · simp [hyp, hpq.separates_singleton_iff isPreconnected_singleton hy
            (notMem_singleton_iff.2 hyx) (mem_singleton _)]
    rw [hx]
    exact (isClosed_singleton.isOpen_setOf_separates q).preimage continuous_subtypeVal

/-- In a preconnected T₁ space, if `p`, `q` and the points that separate `p` from `q` form a compact
subspace, then its topology is the order topology of the separation order from `p` to `q`. -/
theorem orderTopology_of_lt_iff_separates [PreconnectedSpace X] [T1Space X]
    [P : Preorder {x : X // x = p ∨ x = q ∨ ({x} : Set X).Separates p q}]
    [CompactSpace {x : X // x = p ∨ x = q ∨ ({x} : Set X).Separates p q}]
    (h : ∀ x y : {x : X // x = p ∨ x = q ∨ ({x} : Set X).Separates p q},
      x < y ↔ (x : X) = p ∧ (y : X) ≠ p ∨ ({(x : X)} : Set X).Separates p y) :
    OrderTopology {x : X // x = p ∨ x = q ∨ ({x} : Set X).Separates p q} := by
  -- The order has the same open rays as a linear order, hence the same order topology.
  obtain ⟨L, hL⟩ := exists_linearOrder_separates p q
  have hrays : @Preorder.topology _ P = @Preorder.topology _ L.toPreorder := by
    simp only [Preorder.topology, Ioi, Iio, h, hL]
  have hle := @subtype_topology_le_topology_of_lt_iff_separates _ _ _ _ _ _ P h
  have hord := @orderTopology_of_le_preorderTopology _ _ L _ (hrays ▸ hle)
  exact @OrderTopology.mk _ _ P (hord.topology_eq_generate_intervals.trans hrays.symm)

end TauCeti
