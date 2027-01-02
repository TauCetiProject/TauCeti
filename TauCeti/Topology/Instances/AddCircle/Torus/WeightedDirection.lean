/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Prod
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Ring.Real
public import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.GroupTheory.GroupAction.Orbit.IntUnits
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# Weighted directions on the torus

On the standard torus `ℝ²/ℤ²`, a nonzero vector modulo simultaneous negation models an
unoriented measured direction. Its line gives the direction, and rescaling the vector by a
positive factor rescales the transverse measure by that factor. The zero class models the empty
lamination. For a primitive integer pair `(p, q)` and `c > 0`, the class of `c(p, q)` models a
simple closed curve in direction `(p, q)` with weight `c`. The primitive lattice vector has
weight one regardless of its Euclidean length. Real scalar multiplication is jointly continuous
and scaling by zero gives the zero class.

The absolute determinant models geometric intersection. The pairing is nonnegative, symmetric,
and jointly continuous. Scaling either input by a real number `c` multiplies the pairing by `|c|`.
It vanishes on the diagonal and when either argument is the zero class. It takes the value one
on the meridian `(1, 0)` and longitude `(0, 1)`.
Identifying the sign quotient with measured laminations and comparing the pairing with their
geometric intersection require further geometric results.

## Main declarations

* `TauCeti.TorusWeightedDirection`: the sign quotient of the real plane.
* `TauCeti.TorusWeightedDirection.ofVector_smul` describes the induced real scalar action.
* `TauCeti.TorusWeightedDirection.continuous_ofVector` gives continuity of the projection.
* `TauCeti.TorusWeightedDirection.zero_smul` computes scaling by zero.
* `TauCeti.TorusWeightedDirection.absDet`: the absolute determinant pairing.
* `TauCeti.TorusWeightedDirection.absDet_ofVector`: the coordinate formula for the pairing.
* `TauCeti.TorusWeightedDirection.absDet_nonneg` gives nonnegativity of the pairing.
* `TauCeti.TorusWeightedDirection.absDet_smul_left` and
  `TauCeti.TorusWeightedDirection.absDet_smul_right` give homogeneity in each argument.
* `TauCeti.TorusWeightedDirection.absDet_ofVector_zero_left` and
  `TauCeti.TorusWeightedDirection.absDet_ofVector_zero_right` evaluate the pairing at the zero
  class.
* `TauCeti.TorusWeightedDirection.continuous_absDet`: joint continuity of the pairing.

## References

The same absolute determinant formula defines adjacency for primitive integer slopes in the
[`lean-low-dimensional-topology` copy of PaperLib's `fareyGraph`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Topology/SurfaceMappingClass/CurveSystem/Examples.lean#L195-L213).
-/

public section

namespace TauCeti

/-- The sign quotient of `ℝ × ℝ`, modeling unoriented directions with scale on the standard
torus `ℝ²/ℤ²`. Its zero class models the empty lamination. -/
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

/-- The projection intertwines real scalar multiplication on vectors and weighted directions. -/
@[simp]
theorem ofVector_smul (c : ℝ) (v : ℝ × ℝ) : ofVector (c • v) = c • ofVector v := by
  rw [ofVector_def, MulAction.orbitRel.Quotient.smul_mk]

/-- The projection from real vectors to weighted directions is an open quotient map. -/
theorem isOpenQuotientMap_ofVector : IsOpenQuotientMap ofVector :=
  MulAction.isOpenQuotientMap_quotientMk

/-- The projection from real vectors to weighted directions is continuous. -/
@[fun_prop]
theorem continuous_ofVector : Continuous ofVector :=
  isOpenQuotientMap_ofVector.continuous

/-- Scaling a weighted direction by zero gives the class of the zero vector. -/
@[simp]
protected theorem zero_smul (d : TorusWeightedDirection) : (0 : ℝ) • d = ofVector 0 := by
  obtain ⟨v, rfl⟩ := isOpenQuotientMap_ofVector.surjective d
  rw [← ofVector_smul, _root_.zero_smul]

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

/-- The absolute determinant pairing is nonnegative. -/
@[simp]
theorem absDet_nonneg (d e : TorusWeightedDirection) : 0 ≤ absDet d e := by
  obtain ⟨v, rfl⟩ := isOpenQuotientMap_ofVector.surjective d
  obtain ⟨w, rfl⟩ := isOpenQuotientMap_ofVector.surjective e
  simpa only [absDet_ofVector] using abs_nonneg (v.1 * w.2 - v.2 * w.1)

/-- The absolute determinant pairing is symmetric. -/
theorem absDet_comm (d e : TorusWeightedDirection) : absDet d e = absDet e d := by
  obtain ⟨v, rfl⟩ := isOpenQuotientMap_ofVector.surjective d
  obtain ⟨w, rfl⟩ := isOpenQuotientMap_ofVector.surjective e
  simpa only [absDet_ofVector, mul_comm] using abs_sub_comm (v.1 * w.2) (v.2 * w.1)

/-- Scaling the first direction scales the pairing by the absolute value of the scalar. -/
@[simp]
theorem absDet_smul_left (c : ℝ) (d e : TorusWeightedDirection) :
    absDet (c • d) e = |c| * absDet d e := by
  obtain ⟨v, rfl⟩ := isOpenQuotientMap_ofVector.surjective d
  obtain ⟨w, rfl⟩ := isOpenQuotientMap_ofVector.surjective e
  rw [← ofVector_smul]
  simpa only [absDet, ofVector_def, Quotient.liftOn₂'_mk, Matrix.vecCons, Fin.update_cons_zero,
    smul_eq_mul, abs_mul] using
    congrArg (abs : ℝ → ℝ) ((Module.Basis.finTwoProd ℝ).det.map_update_smul ![v, w] 0 c v)

/-- Scaling the second direction scales the pairing by the absolute value of the scalar. -/
@[simp]
theorem absDet_smul_right (c : ℝ) (d e : TorusWeightedDirection) :
    absDet d (c • e) = |c| * absDet d e := by
  rw [absDet_comm d (c • e), absDet_smul_left, absDet_comm e d]

/-- The pairing is zero when its first argument is the zero class. -/
@[simp]
theorem absDet_ofVector_zero_left (d : TorusWeightedDirection) : absDet (ofVector 0) d = 0 := by
  rw [← TorusWeightedDirection.zero_smul d, absDet_smul_left, abs_zero, zero_mul]

/-- The pairing is zero when its second argument is the zero class. -/
@[simp]
theorem absDet_ofVector_zero_right (d : TorusWeightedDirection) : absDet d (ofVector 0) = 0 :=
  (absDet_comm d (ofVector 0)).trans (absDet_ofVector_zero_left d)

/-- The absolute determinant of a direction with itself is zero. -/
@[simp]
theorem absDet_self (d : TorusWeightedDirection) : absDet d d = 0 := by
  obtain ⟨v, rfl⟩ := isOpenQuotientMap_ofVector.surjective d
  simp only [absDet_ofVector, mul_comm, sub_self, abs_zero]

/-- The meridian `(1, 0)` and longitude `(0, 1)` have absolute determinant one. -/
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
