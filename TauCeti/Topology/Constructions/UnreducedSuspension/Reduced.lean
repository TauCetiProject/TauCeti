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
public import TauCeti.Topology.Homotopy.Extension.NeighborhoodDeformation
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
* `TauCeti.UnreducedSuspension.baseArcNeighborhoodDeformation`: a neighbourhood of the base arc
  deforms into it when a neighbourhood of the base point deforms into the base point.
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

/-- The collapse sends exactly the base arc to the basepoint of the reduced suspension. -/
@[simp]
theorem toReduced_eq_basepoint_iff {z : UnreducedSuspension X} :
    toReduced x₀ z = ReducedSuspension.basepoint ↔ z ∈ baseArc x₀ := by
  induction z using UnreducedSuspension.induction with | h p => ?_
  rw [toReduced_mk, ReducedSuspension.mk_eq_basepoint_iff, mk_mem_baseArc_iff]

/-- The base arc is closed when the base point is closed. -/
theorem isClosed_baseArc (hx₀ : IsClosed ({x₀} : Set X)) : IsClosed (baseArc x₀) := by
  rw [← isQuotientMap_mk.isClosed_preimage]
  convert isClosed_reducedSuspensionLocus hx₀ using 1
  exact Set.ext fun _ ↦ mk_mem_baseArc_iff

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

/-- Push the points `t` of the unit interval away from `1 / 2` with speed `|2 t - 1|`. At time `1`
the map is `0` near `0` and `1` near `1`. -/
private def spread : C(I × I, I) :=
  ⟨fun p ↦ projIcc 0 1 zero_le_one (p.2 + p.1 * (2 * p.2 - 1) : ℝ), by fun_prop⟩

private theorem spread_apply (s t : I) :
    spread (s, t) = projIcc 0 1 zero_le_one (t + s * (2 * t - 1) : ℝ) := rfl

private theorem spread_zero_left (t : I) : spread (0, t) = t := by simp [spread_apply]

private theorem spread_zero_right (s : I) : spread (s, 0) = 0 := by
  rw [spread_apply]
  exact projIcc_of_le_left zero_le_one (by simpa using s.property.1)

private theorem spread_one_right (s : I) : spread (s, 1) = 1 := by
  rw [spread_apply]
  exact projIcc_of_right_le zero_le_one (by push_cast; linarith [s.property.1])

/-- The path `s ↦ [x', t']` of a point `[x, t]` of the unreduced suspension, where `x'` is the image
of `x` under a neighbourhood deformation at time `s` and `t'` is the image of `t` under `spread`. -/
private def baseArcTrack (N : NeighborhoodDeformation ({x₀} : Set X)) :
    C(UnreducedSuspension X, C(I, UnreducedSuspension X)) :=
  lift (ContinuousMap.curry ⟨fun p : (X × I) × I ↦
      mk X (N.deformation (p.2, p.1.1), spread (p.2, p.1.2)), by fun_prop⟩)
    (fun x x' ↦ ContinuousMap.ext fun s ↦ by simp [spread_zero_right, mk_zero_eq _ x₀])
    (fun x x' ↦ ContinuousMap.ext fun s ↦ by simp [spread_one_right, mk_one_eq _ x₀])

private theorem baseArcTrack_mk (N : NeighborhoodDeformation ({x₀} : Set X)) (s : I) (p : X × I) :
    baseArcTrack N (mk X p) s = mk X (N.deformation (s, p.1), spread (s, p.2)) :=
  DFunLike.congr_fun (lift_mk _ _ _ p) s

/-- At time `1` the points `[x, t]` with `x` close to `x₀` or `t` close to an end of the interval
have arrived in the base arc. -/
private theorem preimage_baseArcTrack_one_mem_nhdsSet
    (N : NeighborhoodDeformation ({x₀} : Set X)) :
    (fun z ↦ baseArcTrack N z 1) ⁻¹' baseArc x₀ ∈ 𝓝ˢ (baseArc x₀) := by
  let V : Set X := interior (N.endpoint ⁻¹' {x₀})
  have hV : x₀ ∈ V := subset_interior_iff_mem_nhdsSet.2 N.preimage_endpoint_mem_nhdsSet rfl
  let O : Set (X × I) := {p | p.1 ∈ V ∨ (p.2 : ℝ) < 1 / 3 ∨ 2 / 3 < (p.2 : ℝ)}
  have hO : IsOpen O := (isOpen_interior.preimage continuous_fst).union
    ((isOpen_lt (continuous_subtypeVal.comp continuous_snd) continuous_const).union
      (isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_snd)))
  have hsat : mk X ⁻¹' (mk X '' O) = O := by
    refine (subset_preimage_image _ O).antisymm' ?_
    rintro ⟨x, t⟩ ⟨⟨x', t'⟩, h, h'⟩
    obtain ⟨rfl, hx⟩ := mk_eq_mk_iff.1 h'
    by_cases h₀ : t' = 0
    · exact .inr (.inl (by simp [h₀]))
    by_cases h₁ : t' = 1
    · exact .inr (.inr (by norm_num [h₁]))
    rwa [← hx h₀ h₁]
  refine Filter.mem_of_superset ((isQuotientMap_mk.isOpen_preimage.1
    (hsat.symm ▸ hO)).mem_nhdsSet.2 ?_) ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨(x₀, t), .inl hV, rfl⟩
  · rintro _ ⟨⟨x, t⟩, h, rfl⟩
    refine mem_preimage.2 (mem_of_eq_of_mem (baseArcTrack_mk N 1 (x, t))
      (mk_mem_baseArc_iff.2 (mem_reducedSuspensionLocus.2 ?_)))
    rcases h with h | h | h
    · exact .inl (by simpa using interior_subset h)
    · exact .inr (.inl ((spread_apply 1 t).trans
        (projIcc_of_le_left zero_le_one (by push_cast; linarith))))
    · exact .inr (.inr ((spread_apply 1 t).trans
        (projIcc_of_right_le zero_le_one (by push_cast; linarith))))

/-- A deformation of a neighbourhood of the basepoint of `X` gives one of a neighbourhood of the
base arc in the unreduced suspension. At time `s` it sends `[x, t]` to `[x', t']`, where `x'` is the
image of `x` at time `s` and `t'` is further away from the middle of the interval than `t`. -/
def baseArcNeighborhoodDeformation (N : NeighborhoodDeformation ({x₀} : Set X)) :
    NeighborhoodDeformation (baseArc x₀) where
  deformation := ⟨fun p ↦ baseArcTrack N p.2 p.1, by fun_prop⟩
  deformation_zero := mk_surjective.forall.2 fun p ↦
    (baseArcTrack_mk N 0 p).trans (by simp [spread_zero_left])
  mapsTo_deformation := by
    rintro s _ ⟨t, rfl⟩
    exact mem_of_eq_of_mem (baseArcTrack_mk N s (x₀, t))
      (mk_mem_baseArc_iff.2
        (mem_reducedSuspensionLocus.2 (.inl (N.mapsTo_deformation s (mem_singleton x₀)))))
  preimage_deformation_one_mem_nhdsSet := preimage_baseArcTrack_one_mem_nhdsSet N

/-- The deformation of the base arc applies that of `X` to the first coordinate and pushes the
second one away from the middle of the interval. -/
@[simp]
theorem baseArcNeighborhoodDeformation_deformation_mk (N : NeighborhoodDeformation ({x₀} : Set X))
    (s : I) (p : X × I) :
    (baseArcNeighborhoodDeformation N).deformation (s, mk X p) =
      mk X (N.deformation (s, p.1),
        projIcc 0 1 zero_le_one (p.2 + s * (2 * p.2 - 1) : ℝ)) := by
  rw [← spread_apply]
  -- The deformation is by definition `baseArcTrack`.
  exact baseArcTrack_mk N s p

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
  · exact isClosed_reducedSuspensionLocus hx₀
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
