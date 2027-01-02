/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.Analysis.Normed.Module.Normalize.Measurable
public import TauCeti.Topology.ComplexProjectiveSpace.OfVector

/-!
# The Borel σ-algebra of complex projective space

Complex projective space `CPⁿ` carries its Borel σ-algebra. The projection `mk n` from the unit
sphere is measurable, and measurability of a function on `CPⁿ` can be tested on unit vectors.

As the action of the unitary group `U(n + 1)` on `CPⁿ` is continuous and `CPⁿ` is second countable,
Mathlib's `ContinuousSMul.measurableSMul₂` makes the action jointly measurable for the Borel
σ-algebra that `U(n + 1)` inherits from matrices (`Mathlib.Analysis.Matrix.MeasurableSpace`).

## Main results

* `TauCeti.ComplexProjectiveSpace.measurable_mk`: the projection from the sphere is measurable.
* `TauCeti.ComplexProjectiveSpace.measurable_iff_measurable_comp_mk`: a function on `CPⁿ` is
  measurable exactly when its composition with the projection is.
* `TauCeti.ComplexProjectiveSpace.measurable_ofVector`: the ray map is measurable.
-/

public section

open Metric

namespace TauCeti.ComplexProjectiveSpace

variable (n : ℕ)

/-- Complex projective space carries its Borel σ-algebra. -/
instance instMeasurableSpace : MeasurableSpace (ComplexProjectiveSpace n) := borel _

/-- The σ-algebra of complex projective space is the Borel σ-algebra. -/
instance instBorelSpace : BorelSpace (ComplexProjectiveSpace n) := ⟨rfl⟩

/-- The projection from the unit sphere onto complex projective space is measurable. -/
@[fun_prop]
theorem measurable_mk : Measurable (mk n) :=
  (continuous_mk n).measurable

/-- The ray map is measurable. -/
@[fun_prop]
theorem measurable_ofVector : Measurable (ofVector n) := by
  rw [funext (ofVector_eq_mk_sphereDirection n)]
  exact (measurable_mk n).comp (measurable_sphereDirection _)

variable {n}

/-- **Measurability on `CPⁿ` is tested on unit vectors**: a function to any measurable space is
measurable exactly when its composition with the projection from the sphere is. -/
theorem measurable_iff_measurable_comp_mk {α : Type*} [MeasurableSpace α]
    {f : ComplexProjectiveSpace n → α} : Measurable f ↔ Measurable (f ∘ mk n) :=
  ((measurable_mk n).measurable_comp_iff_of_surjective (mk_surjective n)).symm

end TauCeti.ComplexProjectiveSpace
