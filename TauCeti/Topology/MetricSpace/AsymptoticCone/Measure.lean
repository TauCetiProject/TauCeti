/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticCone.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Borel structure of the asymptotic metric cone

The cone carries the Borel measurable space of its metric.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/
public section

noncomputable section
namespace TauCeti
variable {X : Type*} [MetricSpace X] {p : X}
/-- The measurable sets of the asymptotic cone are its Borel sets. -/
instance instMeasurableSpaceAsymptoticCone (hcomparison : RayComparison p) :
    MeasurableSpace (AsymptoticCone p hcomparison) := borel _

/-- The cone's measurable space agrees with its metric topology. -/
instance asymptoticCone_borelSpace (hcomparison : RayComparison p) :
    BorelSpace (AsymptoticCone p hcomparison) := ⟨rfl⟩
end TauCeti
