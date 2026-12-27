/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Topology.Constructions.ReducedSuspension
public import TauCeti.Topology.Constructions.UnreducedSuspension.Basic
public import TauCeti.Topology.Homotopy.Extension.Collapse
import TauCeti.Topology.Constructions.UnreducedSuspension.Cones
import TauCeti.Topology.Homotopy.Extension.Prod
import TauCeti.Topology.UnitInterval.Contractible

/-!
# The reduced and the unreduced suspension are homotopy equivalent

Let `x₀` be a point of a space `X`. The reduced suspension `ΣX` is the quotient of the unreduced
suspension `SX` collapsing the **base arc** `{[x₀, t]}`, by the map `[x, t] ↦ [x, t]`
(`TauCeti.UnreducedSuspension.toReduced`). The base arc is homeomorphic to the unit interval. When
`{x₀}` is closed in `X` and has the homotopy extension property, for instance when `x₀` is a vertex
of a CW complex, so has the base arc in `SX`, and collapsing it is a homotopy equivalence
(`TauCeti.UnreducedSuspension.reducedHomotopyEquiv`).

So statements proved over the two contractible open cones of `SX` apply to `ΣX`, which has no such
cover in general.

## Main declarations

* `TauCeti.UnreducedSuspension.toReduced`: the collapse `SX → ΣX`, a quotient map
  (`isQuotientMap_toReduced`) identifying exactly the points of the base arc
  (`toReduced_eq_toReduced_iff`).
* `TauCeti.UnreducedSuspension.baseArc`: the base arc.
* `TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_baseArc`: the base arc has the homotopy
  extension property when the base point has it and is closed.
* `TauCeti.UnreducedSuspension.reducedHomotopyEquiv`: the collapse is a homotopy equivalence.
* `TauCeti.ReducedSuspension.simplyConnectedSpace`: so the reduced suspension of a path-connected
  space is simply connected.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Example 0.10 and Proposition 0.17.
-/

public section

noncomputable section

namespace TauCeti.UnreducedSuspension

open Set Topology unitInterval

universe u

variable {X : Type u} [TopologicalSpace X] (x₀ : X)

/-- The collapse `[x, t] ↦ [x, t]` of the unreduced suspension onto the reduced suspension. -/
def toReduced : C(UnreducedSuspension X, ReducedSuspension X x₀) :=
  lift ReducedSuspension.mk (fun x x' ↦ by simp) fun x x' ↦ by simp

@[simp]
theorem toReduced_mk (p : X × I) : toReduced x₀ (mk X p) = ReducedSuspension.mk p :=
  lift_mk _ _ _ p

variable {x₀} in
/-- The collapse onto the reduced suspension is natural in pointed maps. -/
theorem toReduced_map {Y : Type*} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (z : UnreducedSuspension X) :
    toReduced y₀ (map f z) = ReducedSuspension.map f hf (toReduced x₀ z) := by
  induction z using UnreducedSuspension.induction with
  | h p => rw [map_mk, toReduced_mk, toReduced_mk, ReducedSuspension.map_mk]

/-- The collapse onto the reduced suspension commutes with the reversals. -/
@[simp]
theorem toReduced_reverse (z : UnreducedSuspension X) :
    toReduced x₀ (reverse X z) = ReducedSuspension.reverse (toReduced x₀ z) := by
  induction z using UnreducedSuspension.induction with
  | h p => simp

theorem isQuotientMap_toReduced : IsQuotientMap (toReduced x₀) :=
  .of_comp (mk X).continuous (toReduced x₀).continuous
    (by simpa [Function.comp_def] using ReducedSuspension.isQuotientMap_mk)

/-- The **base arc** of the unreduced suspension, `{[x₀, t] | t ∈ I}`. -/
def baseArc : Set (UnreducedSuspension X) := range fun t : I ↦ mk X (x₀, t)

variable {x₀} in
/-- The base arc is the image of the locus collapsed by the reduced suspension. -/
@[simp]
theorem mk_mem_baseArc_iff {p : X × I} :
    mk X p ∈ baseArc x₀ ↔ p ∈ reducedSuspensionLocus X x₀ := by
  obtain ⟨x, t⟩ := p
  simp only [baseArc, mem_range, mk_eq_mk_iff, mem_reducedSuspensionLocus]
  constructor
  · rintro ⟨s, rfl, h⟩
    by_contra! h'
    exact h'.1 (h h'.2.1 h'.2.2).symm
  · intro h
    exact ⟨t, rfl, fun h₀ h₁ ↦ (h.resolve_right (by simp [h₀, h₁])).symm⟩

private theorem image_mk_reducedSuspensionLocus :
    mk X '' reducedSuspensionLocus X x₀ = baseArc x₀ := by
  rw [← image_preimage_eq (baseArc x₀) mk_surjective]
  congr 1
  ext p
  simp

variable {x₀} in
/-- The collapse onto the reduced suspension identifies exactly the points of the base arc. -/
theorem toReduced_eq_toReduced_iff {z z' : UnreducedSuspension X} :
    toReduced x₀ z = toReduced x₀ z' ↔ z = z' ∨ z ∈ baseArc x₀ ∧ z' ∈ baseArc x₀ := by
  induction z using UnreducedSuspension.induction with | h p => ?_
  induction z' using UnreducedSuspension.induction with | h q => ?_
  rw [toReduced_mk, toReduced_mk, ReducedSuspension.mk_eq_mk_iff, mk_mem_baseArc_iff,
    mk_mem_baseArc_iff]
  refine ⟨Or.imp_left (congrArg _), ?_⟩
  rintro (h | h)
  · obtain ⟨x, s⟩ := p
    obtain ⟨x', t⟩ := q
    obtain ⟨rfl, hx⟩ := mk_eq_mk_iff.1 h
    by_cases hs : s ≠ 0 ∧ s ≠ 1
    · exact .inl (by rw [hx hs.1 hs.2])
    · simp only [mem_reducedSuspensionLocus]
      tauto
  · exact .inr h

/-- The base arc is an arc: `t ↦ [x₀, t]` is a homeomorphism from the unit interval, with inverse
the height. -/
def baseArcHomeomorph : I ≃ₜ baseArc x₀ where
  toFun t := ⟨mk X (x₀, t), t, rfl⟩
  invFun z := height X z
  left_inv t := by simp
  right_inv := by
    rintro ⟨_, t, rfl⟩
    simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem coe_baseArcHomeomorph (t : I) :
    (baseArcHomeomorph x₀ t : UnreducedSuspension X) = mk X (x₀, t) := (rfl)

@[simp]
theorem baseArcHomeomorph_symm_apply (z : baseArc x₀) :
    (baseArcHomeomorph x₀).symm z = height X z := (rfl)

instance : ContractibleSpace (baseArc x₀) := (baseArcHomeomorph x₀).symm.contractibleSpace

variable {x₀}

/-- The base arc has the homotopy extension property in the unreduced suspension when the base
point is closed and has it in the space. -/
theorem hasHomotopyExtensionProperty_baseArc
    (h : HasHomotopyExtensionProperty ({x₀} : Set X)) (hx₀ : IsClosed ({x₀} : Set X)) :
    HasHomotopyExtensionProperty (baseArc x₀) := by
  have hL : reducedSuspensionLocus X x₀ = {x₀} ×ˢ univ ∪ univ ×ˢ {0, 1} := by
    ext p
    simp
  rw [← image_mk_reducedSuspensionLocus]
  refine HasHomotopyExtensionProperty.image_of_isQuotientMap ?_ ?_ isQuotientMap_mk
    fun p q hpq ↦ ?_
  · rw [hL]
    exact h.prod_univ_union_univ_prod hx₀ hasHomotopyExtensionProperty_zero_one
      (toFinite _).isClosed
  · rw [hL]
    exact (hx₀.prod isClosed_univ).union (isClosed_univ.prod (toFinite _).isClosed)
  · rw [← ReducedSuspension.mk_eq_mk_iff, ← toReduced_mk, ← toReduced_mk, hpq]

/-- **The reduced and the unreduced suspension are homotopy equivalent** when the base point is
closed and has the homotopy extension property, by the collapse of the base arc. -/
def reducedHomotopyEquiv (h : HasHomotopyExtensionProperty ({x₀} : Set X))
    (hx₀ : IsClosed ({x₀} : Set X)) :
    ContinuousMap.HomotopyEquiv (UnreducedSuspension X) (ReducedSuspension X x₀) :=
  (hasHomotopyExtensionProperty_baseArc h hx₀).collapseHomotopyEquiv
    (isQuotientMap_toReduced x₀) fun _ _ ↦ toReduced_eq_toReduced_iff

@[simp]
theorem reducedHomotopyEquiv_toFun (h : HasHomotopyExtensionProperty ({x₀} : Set X))
    (hx₀ : IsClosed ({x₀} : Set X)) : (reducedHomotopyEquiv h hx₀).toFun = toReduced x₀ :=
  ContinuousMap.ext fun z ↦ HasHomotopyExtensionProperty.collapseHomotopyEquiv_apply _ _ _ z

end TauCeti.UnreducedSuspension

namespace TauCeti.ReducedSuspension

/-- **The reduced suspension of a path-connected space is simply connected** when the base point is
closed and has the homotopy extension property. -/
theorem simplyConnectedSpace {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {x₀ : X}
    (h : HasHomotopyExtensionProperty ({x₀} : Set X)) (hx₀ : IsClosed ({x₀} : Set X)) :
    SimplyConnectedSpace (ReducedSuspension X x₀) :=
  (UnreducedSuspension.reducedHomotopyEquiv h hx₀).symm.simplyConnectedSpace

end TauCeti.ReducedSuspension
