/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import TauCeti.Topology.Algebra.MulAction.Discrete
public import TauCeti.Topology.MetricSpace.IsometricSMul
public import TauCeti.Topology.MetricSpace.Orbit.Quotient
import TauCeti.GroupTheory.GroupAction.Orbit.IntUnits

/-!
# The orbit metric of an isometric sign action

For an isometric action of `ℤˣ = {1, -1}` on a pseudometric space, the orbit pseudometric is the
smaller of two distances: `dist ⟦x⟧ ⟦y⟧ = min (dist x y) (dist x (-1 • y))`.

In an additive group `-1` acts by negation, which is an isometry for a bi-invariant pseudometric,
such as that of a normed space (`Int.instIsIsometricSMulUnits`). The orbit space is the space of
vectors up to sign, with `dist ⟦x⟧ ⟦y⟧ = min (dist x y) (dist x (-y))`. This is the metric on the
fibres of the bundle in which two-valued sections of a vector bundle take their values. Two vectors
have the same class exactly when they are equal or opposite (`MulAction.orbitRel_intUnits_iff`).

The general orbit-space results provide the quotient topology, the nonexpanding projection
(`MulAction.orbitRel.Quotient.lipschitzWith_mk`), the description of balls
(`MulAction.orbitRel.Quotient.ball_mk`) and, over a metric space, the metric space structure.

## Main results

* `MulAction.orbitRel.Quotient.dist_mk_mk_eq_min_neg_one_smul`: the distance between orbits of an
  isometric action of `ℤˣ`.
* `MulAction.orbitRel.Quotient.dist_mk_mk_eq_min_neg`: the distance between vectors up to sign.
* `MulAction.orbitRel.Quotient.dist_mk_mk_eq_zero_iff_eq_or_eq_neg`: over a metric space,
  the distance vanishes exactly for equal or opposite vectors.
-/

public section

namespace MulAction.orbitRel.Quotient

/-- The distance between two orbits of an isometric action of `ℤˣ` is the smaller of the two
distances from a representative of the first to the representatives of the second. -/
theorem dist_mk_mk_eq_min_neg_one_smul {X : Type*} [PseudoMetricSpace X] [MulAction ℤˣ X]
    [IsIsometricSMul ℤˣ X] (x y : X) :
    dist (⟦x⟧ : orbitRel.Quotient ℤˣ X) ⟦y⟧ = min (dist x y) (dist x ((-1 : ℤˣ) • y)) := by
  rw [dist_mk_mk, ← Finset.inf'_univ_eq_ciInf]
  simp [UnitsInt.univ]

/-- The distance between two vectors up to sign is the smaller of the two distances between
representatives. -/
theorem dist_mk_mk_eq_min_neg {E : Type*} [AddGroup E] [PseudoMetricSpace E]
    [IsIsometricSMul ℤˣ E] (x y : E) :
    dist (⟦x⟧ : orbitRel.Quotient ℤˣ E) ⟦y⟧ = min (dist x y) (dist x (-y)) := by
  simp [dist_mk_mk_eq_min_neg_one_smul, Units.smul_def]

/-- Over a metric space, two vectors up to sign are at distance zero exactly when their
representatives are equal or opposite. -/
theorem dist_mk_mk_eq_zero_iff_eq_or_eq_neg {E : Type*} [AddGroup E] [MetricSpace E]
    [IsIsometricSMul ℤˣ E] {x y : E} :
    dist (⟦x⟧ : orbitRel.Quotient ℤˣ E) ⟦y⟧ = 0 ↔ x = y ∨ x = -y := by
  rw [dist_eq_zero, Quotient.eq, orbitRel_intUnits_iff]

end MulAction.orbitRel.Quotient
