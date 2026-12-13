/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Log.Basic
public import TauCeti.RingTheory.PowerSeries.PiTopology
public import TauCeti.Topology.Algebra.TopologicallyNilpotent.ExpLog

/-!
# The logarithm of a power series in the coefficientwise topology

Let `R` be a complete, separated, linearly topologized commutative `ℚ`-algebra. With the
coefficientwise topology, `R⟦X⟧` is again such an algebra, and a power series `f` with constant
coefficient one has `f - 1` topologically nilpotent. So Mathlib's `NormedSpace.log f`, the sum of
the series `∑ (-1)ⁿ⁺¹ (f - 1)ⁿ / n` in `R⟦X⟧`, is defined. This file shows that it is the formal
logarithm `PowerSeries.logOf f` (`PowerSeries.WithPiTopology.log_eq_logOf`).

Both have constant coefficient zero, and both have logarithmic derivative `f' / f`: for the
formal logarithm this is `PowerSeries.logDeriv_mul`, and for `NormedSpace.log` it is
`IsTopologicallyNilpotent.mul_derivation_log` applied to the formal derivative, which is
continuous (`PowerSeries.WithPiTopology.continuous_derivative`). Over a `ℚ`-algebra a power series
is determined by its derivative and its constant coefficient (`PowerSeries.derivative.ext`).

The identity transports formal identities about `logOf`, such as the trace–determinant formula
`Matrix.logOf_charpolyRev`, to logarithms in power series rings over topological coefficient rings.
-/

public section

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace PowerSeries.WithPiTopology

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
  [IsLinearTopology R R] [T2Space R] [CompleteSpace R] [Algebra ℚ R]

/-- **The logarithm of a power series is its formal logarithm.** For a power series `f` with
constant coefficient one over a complete, separated, linearly topologized commutative
`ℚ`-algebra, the logarithm `NormedSpace.log f` in the coefficientwise topology is the formal
logarithm `PowerSeries.logOf f`. -/
theorem log_eq_logOf {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    NormedSpace.log f = logOf f := by
  have hu : IsTopologicallyNilpotent (f - 1) :=
    isTopologicallyNilpotent_of_constantCoeff_zero (by simp [hf])
  have : HasUniqueDiv R := .of_module_rat R
  have hunit : IsUnit f := isUnit_iff_constantCoeff.mpr (hf ▸ isUnit_one)
  refine derivative.ext ?_ ?_
  · rw [← logDeriv_def]
    refine hunit.mul_left_cancel ?_
    rw [hu.mul_derivation_log derivative continuous_derivative, mul_comm, logDeriv_mul f hf]
  · rw [constantCoeff_logOf hf]
    simpa using hu.log_mem (I := RingHom.ker (constantCoeff (R := R))) (by simp [hf])

end PowerSeries.WithPiTopology
