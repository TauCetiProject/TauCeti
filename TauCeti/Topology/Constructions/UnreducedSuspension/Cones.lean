/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Constructions.UnreducedSuspension.Basic
public import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Algebra

/-!
# The two open cones of the unreduced suspension

The unreduced suspension `SX` is covered by two open cones: the **lower cone** of the points
`[x, t]` with `t ≠ 1`, and the **upper cone** of the points `[x, t]` with `t ≠ 0`. This is the
cover from which the homology of a suspension, and of the total space of a fibration over a
suspension, are computed. This file provides what such computations use.

* Continuous maps out of the lower cone are the continuous maps out of `X × I` which are constant
  on `X × {0}`, restricted to `t ≠ 1`, and similarly for the upper cone. No condition is needed at
  the end that is left out.
* When `X` is nonempty both cones are contractible: `[x, t] ↦ [x, s t]` contracts the lower cone to
  its vertex, and the reversal of the suspension exchanges the two cones.
* The intersection of the two cones is the cylinder `X × (0, 1)`, so it is homotopy equivalent to
  `X`, embedded at height `1 / 2`.

## Main declarations

* `TauCeti.UnreducedSuspension.lowerCone`, `TauCeti.UnreducedSuspension.upperCone`: the two cones,
  open by `isOpen_lowerCone` and `isOpen_upperCone` and covering by `lowerCone_union_upperCone`.
* `TauCeti.UnreducedSuspension.lowerConeLift`, `TauCeti.UnreducedSuspension.upperConeLift`: maps
  out of the cones.
* The `ContractibleSpace` instances on the two cones.
* `TauCeti.UnreducedSuspension.interConesHomeomorph`,
  `TauCeti.UnreducedSuspension.interConesHomotopyEquiv`: the intersection of the cones.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0, *Operations on Spaces*, and Section 2.2, Mayer–Vietoris sequences.
-/

public section

noncomputable section

namespace TauCeti.UnreducedSuspension

open Set Topology unitInterval

universe u

variable {X : Type u} [TopologicalSpace X] {W : Type*} [TopologicalSpace W]

/-! ### The cones -/

variable (X) in
/-- The **lower cone** of the unreduced suspension: the points `[x, t]` with `t ≠ 1`. -/
def lowerCone : Set (UnreducedSuspension X) := {z | height X z ≠ 1}

variable (X) in
/-- The **upper cone** of the unreduced suspension: the points `[x, t]` with `t ≠ 0`. -/
def upperCone : Set (UnreducedSuspension X) := {z | height X z ≠ 0}

@[simp]
theorem mem_lowerCone {z : UnreducedSuspension X} : z ∈ lowerCone X ↔ height X z ≠ 1 := .rfl

@[simp]
theorem mem_upperCone {z : UnreducedSuspension X} : z ∈ upperCone X ↔ height X z ≠ 0 := .rfl

theorem isOpen_lowerCone : IsOpen (lowerCone X) :=
  isOpen_ne.preimage (height X).continuous

theorem isOpen_upperCone : IsOpen (upperCone X) :=
  isOpen_ne.preimage (height X).continuous

theorem lowerCone_union_upperCone : lowerCone X ∪ upperCone X = univ :=
  eq_univ_of_forall fun z ↦ by
    by_cases h : height X z = 1 <;> simp [h]

/-- The reversal of the suspension exchanges the two cones. -/
def upperConeHomeomorph : upperCone X ≃ₜ lowerCone X :=
  (reverse X).subtype fun z ↦ by simp

@[simp]
theorem coe_upperConeHomeomorph (z : upperCone X) :
    (upperConeHomeomorph z : UnreducedSuspension X) = reverse X z := (rfl)

@[simp]
theorem coe_upperConeHomeomorph_symm (z : lowerCone X) :
    (upperConeHomeomorph.symm z : UnreducedSuspension X) = reverse X z :=
  DFunLike.congr_fun (reverse_symm (X := X)) z.val

/-! ### Maps out of the cones -/

/-- The projection of the part of the cylinder lying over the lower cone. -/
private def mkLowerCone : C(mk X ⁻¹' lowerCone X, lowerCone X) :=
  ⟨_, (mk X).continuous.restrictPreimage⟩

private theorem isQuotientMap_mkLowerCone : IsQuotientMap (mkLowerCone (X := X)) :=
  isQuotientMap_mk.restrictPreimage_isOpen isOpen_lowerCone

private theorem factorsThrough_mkLowerCone (g : C(X × I, W))
    (h₀ : ∀ x x', g (x, 0) = g (x', 0)) :
    Function.FactorsThrough (g.restrict (mk X ⁻¹' lowerCone X)) mkLowerCone := by
  rintro ⟨⟨x, s⟩, hs⟩ ⟨⟨x', t⟩, ht⟩ h
  obtain ⟨rfl, hx⟩ := mk_eq_mk_iff.1 (congrArg Subtype.val h)
  by_cases hs₀ : s = 0
  · subst hs₀
    exact h₀ x x'
  · simp [hx hs₀ (by simpa using hs)]

/-- A map out of `X × I` which is constant on `X × {0}` descends to the lower cone:
`[x, t] ↦ g (x, t)` for `t ≠ 1`. -/
def lowerConeLift (g : C(X × I, W)) (h₀ : ∀ x x', g (x, 0) = g (x', 0)) : C(lowerCone X, W) :=
  isQuotientMap_mkLowerCone.lift (g.restrict _) (factorsThrough_mkLowerCone g h₀)

@[simp]
theorem lowerConeLift_mk (g : C(X × I, W)) (h₀ : ∀ x x', g (x, 0) = g (x', 0)) (p : X × I)
    (hp : mk X p ∈ lowerCone X) : lowerConeLift g h₀ ⟨mk X p, hp⟩ = g p :=
  DFunLike.congr_fun (isQuotientMap_mkLowerCone.lift_comp (g.restrict _)
    (factorsThrough_mkLowerCone g h₀)) ⟨p, hp⟩

/-- A map out of `X × I` which is constant on `X × {1}` descends to the upper cone:
`[x, t] ↦ g (x, t)` for `t ≠ 0`. -/
def upperConeLift (g : C(X × I, W)) (h₁ : ∀ x x', g (x, 1) = g (x', 1)) : C(upperCone X, W) :=
  (lowerConeLift (g.comp ((ContinuousMap.id X).prodMap ⟨σ, continuous_symm⟩))
    fun x x' ↦ by simpa using h₁ x x').comp upperConeHomeomorph.toContinuousMap

@[simp]
theorem upperConeLift_mk (g : C(X × I, W)) (h₁ : ∀ x x', g (x, 1) = g (x', 1)) (p : X × I)
    (hp : mk X p ∈ upperCone X) : upperConeLift g h₁ ⟨mk X p, hp⟩ = g p := by
  have h : upperConeHomeomorph ⟨mk X p, hp⟩ = ⟨mk X (p.1, σ p.2), by simpa using hp⟩ :=
    Subtype.ext (by simp)
  simp [upperConeLift, h]

/-! ### The cones are contractible -/

/-- The contraction of the lower cone, as a map into the paths of the suspension:
`[x, t] ↦ (s ↦ [x, s t])`. -/
private def lowerConeContraction : C(lowerCone X, C(I, UnreducedSuspension X)) :=
  lowerConeLift (((mk X).comp ⟨fun q ↦ (q.1.1, q.2 * q.1.2), by fun_prop⟩).curry)
    fun x x' ↦ ContinuousMap.ext fun s ↦ by simp

private theorem lowerConeContraction_mk (p : X × I) (hp : mk X p ∈ lowerCone X) (s : I) :
    lowerConeContraction ⟨mk X p, hp⟩ s = mk X (p.1, s * p.2) := by
  simp [lowerConeContraction]

private theorem lowerConeContraction_mem (z : lowerCone X) (s : I) :
    lowerConeContraction z s ∈ lowerCone X := by
  obtain ⟨z, hz⟩ := z
  induction z using UnreducedSuspension.induction with | h p => ?_
  rw [lowerConeContraction_mk, mem_lowerCone, height_mk]
  rw [mem_lowerCone, height_mk] at hz
  exact (mul_le_right.trans_lt (lt_of_le_of_ne le_one' hz)).ne

/-- **The lower cone is contractible**: `[x, t] ↦ [x, s t]` contracts it to its vertex. -/
instance [Nonempty X] : ContractibleSpace (lowerCone X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨mk X (x₀, 0), by simp⟩, ⟨.symm
    { toFun := fun q ↦ ⟨lowerConeContraction q.2 q.1, lowerConeContraction_mem q.2 q.1⟩
      continuous_toFun := ((lowerConeContraction.continuous.comp continuous_snd).eval
        continuous_fst).subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }⟩⟩ <;>
  · rintro ⟨z, hz⟩
    induction z using UnreducedSuspension.induction with
    | h p => simp [lowerConeContraction_mk]

/-- **The upper cone is contractible**, as the image of the lower cone under the reversal. -/
instance [Nonempty X] : ContractibleSpace (upperCone X) :=
  upperConeHomeomorph.contractibleSpace

/-! ### The intersection of the cones -/

variable (X) in
/-- The part of the cylinder lying over the intersection of the two cones, as a product. -/
private def cylinderHomeomorph :
    X × {t : I // t ≠ 1 ∧ t ≠ 0} ≃ₜ mk X ⁻¹' (lowerCone X ∩ upperCone X) where
  toFun p := ⟨(p.1, p.2.val), by simpa using p.2.property⟩
  invFun p := (p.val.1, ⟨p.val.2, by simpa using p.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem isHomeomorph_restrictPreimage_mk :
    IsHomeomorph ((lowerCone X ∩ upperCone X).restrictPreimage (mk X)) := by
  refine isHomeomorph_iff_isQuotientMap_injective.2
    ⟨isQuotientMap_mk.restrictPreimage_isOpen (isOpen_lowerCone.inter isOpen_upperCone), ?_⟩
  rintro ⟨⟨x, s⟩, hs⟩ ⟨⟨x', t⟩, ht⟩ h
  obtain ⟨rfl, hx⟩ := mk_eq_mk_iff.1 (congrArg Subtype.val h)
  have hs' : s ≠ 1 ∧ s ≠ 0 := by simpa using hs
  simp [hx hs'.2 hs'.1]

variable (X) in
/-- **The intersection of the two cones is an open cylinder**: `(x, t) ↦ [x, t]` is a homeomorphism
from `X × (0, 1)`. -/
def interConesHomeomorph :
    X × {t : I // t ≠ 1 ∧ t ≠ 0} ≃ₜ ↥(lowerCone X ∩ upperCone X) :=
  (cylinderHomeomorph X).trans isHomeomorph_restrictPreimage_mk.homeomorph

@[simp]
theorem coe_interConesHomeomorph (p : X × {t : I // t ≠ 1 ∧ t ≠ 0}) :
    (interConesHomeomorph X p : UnreducedSuspension X) = mk X (p.1, p.2) := (rfl)

theorem interConesHomeomorph_symm_mk (p : X × I) (hp : mk X p ∈ lowerCone X ∩ upperCone X) :
    (interConesHomeomorph X).symm ⟨mk X p, hp⟩ = (p.1, ⟨p.2, by simpa using hp⟩) :=
  (interConesHomeomorph X).symm_apply_eq.2 (Subtype.ext (by simp))

/-- The open unit interval, as the points of the unit interval other than its ends, is
contractible. -/
private theorem contractibleSpace_ne_one_ne_zero :
    ContractibleSpace {t : I // t ≠ 1 ∧ t ≠ 0} := by
  have e : {t : I // t ≠ 1 ∧ t ≠ 0} ≃ₜ Ioo (0 : ℝ) 1 :=
    { toFun t := ⟨t, unitInterval.pos_iff_ne_zero.2 t.property.2,
        unitInterval.lt_one_iff_ne_one.2 t.property.1⟩
      invFun t := ⟨⟨t, t.property.1.le, t.property.2.le⟩,
        unitInterval.lt_one_iff_ne_one.1 t.property.2,
        unitInterval.pos_iff_ne_zero.1 t.property.1⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.2 zero_lt_one)
  exact e.contractibleSpace

private theorem half_ne : (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≠ 1 ∧
    (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≠ 0 := by
  constructor <;> simp [Subtype.ext_iff]

variable (X) in
/-- The intersection of the two cones is homotopy equivalent to `X`, by `x ↦ [x, 1 / 2]`. -/
def interConesHomotopyEquiv :
    ContinuousMap.HomotopyEquiv X ↥(lowerCone X ∩ upperCone X) :=
  have := contractibleSpace_ne_one_ne_zero
  (ContinuousMap.HomotopyEquiv.prodContractibleAt X ⟨_, half_ne⟩).trans
    (interConesHomeomorph X).toHomotopyEquiv

@[simp]
theorem coe_interConesHomotopyEquiv (x : X) :
    (interConesHomotopyEquiv X x : UnreducedSuspension X) =
      mk X (x, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  simp [interConesHomotopyEquiv, ContinuousMap.HomotopyEquiv.trans_apply]

end TauCeti.UnreducedSuspension
