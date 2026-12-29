/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Ring.Real
import TauCeti.GroupTheory.GroupAction.Orbit.IntUnits
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# Weighted directions on the torus

A weighted direction is a real vector modulo simultaneous negation, including the zero vector.
Taking the absolute value of the determinant of two representatives gives a jointly continuous
symmetric pairing. The pairing vanishes on equal directions and takes the value one on the
meridian and longitude.

## Main declarations

* `TauCeti.TorusWeightedDirection`: the sign quotient of the real plane.
* `TauCeti.TorusWeightedDirection.absDet`: the absolute determinant pairing.
* `TauCeti.TorusWeightedDirection.absDet_ofVector`: the coordinate formula for the pairing.
* `TauCeti.TorusWeightedDirection.continuous_absDet`: joint continuity of the pairing.

## References

The same absolute determinant formula defines adjacency for primitive integer slopes in the
[`lean-low-dimensional-topology` copy of PaperLib's `fareyGraph`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Topology/SurfaceMappingClass/CurveSystem/Examples.lean#L195-L213).
-/

public section

namespace TauCeti

/-- A weighted direction on the standard two-dimensional torus is a vector in `ℝ × ℝ` modulo
negation. -/
abbrev TorusWeightedDirection : Type := MulAction.orbitRel.Quotient ℤˣ (ℝ × ℝ)

namespace TorusWeightedDirection

/-- The weighted direction represented by a real vector. -/
def ofVector : ℝ × ℝ → TorusWeightedDirection := Quotient.mk (MulAction.orbitRel ℤˣ (ℝ × ℝ))

/-- The weighted-direction projection is the quotient map for the integer-unit action. -/
theorem ofVector_def : ofVector = Quotient.mk (MulAction.orbitRel ℤˣ (ℝ × ℝ)) := (rfl)

/-- Two vectors represent the same weighted direction exactly when they agree up to sign. -/
theorem ofVector_eq_iff (v w : ℝ × ℝ) :
    ofVector v = ofVector w ↔ v = w ∨ v = -w :=
  Quotient.eq.trans MulAction.orbitRel_intUnits_iff

/-- A vector and its negation represent the same weighted direction. -/
@[simp]
theorem ofVector_neg (v : ℝ × ℝ) : ofVector (-v) = ofVector v :=
  (ofVector_eq_iff (-v) v).mpr (Or.inr rfl)

/-- The projection from real vectors to weighted directions is an open quotient map. -/
theorem isOpenQuotientMap_ofVector : IsOpenQuotientMap ofVector :=
  MulAction.isOpenQuotientMap_quotientMk

/-- The absolute determinant of representatives of two weighted directions. -/
noncomputable def absDet (d e : TorusWeightedDirection) : ℝ :=
  Quotient.liftOn₂' d e (fun v w ↦ |(Module.Basis.finTwoProd ℝ).det ![v, w]|) (by
    intro v w v' w' hv hw
    obtain rfl | rfl := MulAction.orbitRel_intUnits_iff.mp hv <;>
      obtain rfl | rfl := MulAction.orbitRel_intUnits_iff.mp hw <;>
      simp only [Module.Basis.det_finTwoProd_apply, Prod.fst_neg, Prod.snd_neg, neg_mul, mul_neg,
        neg_neg, neg_sub_neg, abs_sub_comm])

/-- The pairing evaluates to the absolute value of the determinant in coordinates. -/
@[simp]
theorem absDet_ofVector (v w : ℝ × ℝ) :
    absDet (ofVector v) (ofVector w) = |v.1 * w.2 - v.2 * w.1| := by
  rw [absDet, ofVector_def, Quotient.liftOn₂'_mk, Module.Basis.det_finTwoProd_apply]

/-- The absolute determinant pairing is symmetric. -/
theorem absDet_comm (d e : TorusWeightedDirection) : absDet d e = absDet e d := by
  obtain ⟨v, rfl⟩ := isOpenQuotientMap_ofVector.surjective d
  obtain ⟨w, rfl⟩ := isOpenQuotientMap_ofVector.surjective e
  simpa only [absDet_ofVector, mul_comm] using abs_sub_comm (v.1 * w.2) (v.2 * w.1)

/-- The absolute determinant of a direction with itself is zero. -/
@[simp]
theorem absDet_self (d : TorusWeightedDirection) : absDet d d = 0 := by
  obtain ⟨v, rfl⟩ := isOpenQuotientMap_ofVector.surjective d
  simp only [absDet_ofVector, mul_comm, sub_self, abs_zero]

/-- The meridian and longitude have absolute determinant one. -/
theorem absDet_meridian_longitude : absDet (ofVector (1, 0)) (ofVector (0, 1)) = 1 := by
  simp

/-- The absolute determinant pairing is jointly continuous. -/
@[fun_prop]
theorem continuous_absDet :
    Continuous (fun p : TorusWeightedDirection × TorusWeightedDirection ↦ absDet p.1 p.2) := by
  refine (isOpenQuotientMap_ofVector.prodMap isOpenQuotientMap_ofVector).continuous_comp_iff.mp ?_
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, absDet_ofVector]
  fun_prop

end TorusWeightedDirection

end TauCeti
