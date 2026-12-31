/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticCone.Angular.Chord
public import TauCeti.Topology.MetricSpace.Intrinsic.Basic
import TauCeti.Topology.Instances.ENNReal

/-!
# Angular lower bound for the intrinsic chord distance

By subdividing a path, its chord length bounds the angle between its endpoints. On short
chords the ratio of angle to chord length tends to one, so there is no loss in this bound.

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [MetricSpace X] {p : X} {hc : RayComparison p}

/-- The angular distance is a lower bound for the intrinsic distance of the chordal link. -/
theorem ofReal_asymptoticConeUnitAngle_le_intrinsicEDist (x y : AsymptoticConeUnitSlice p hc) :
    ENNReal.ofReal (asymptoticConeUnitAngle x y) ≤ intrinsicEDist x y := by
  refine ENNReal.le_of_forall_one_lt_le_ofReal_pow_mul 1 fun c hc₁ ↦ ?_
  rw [pow_one]
  refine le_mul_intrinsicEDist_of_locally_le
    (d := fun a b ↦ ENNReal.ofReal (asymptoticConeUnitAngle a b))
    (fun a b d ↦ ?_) (by positivity)
    (exists_open_ofReal_asymptoticConeUnitAngle_le_mul_edist hc₁) x y
  · rw [← ENNReal.ofReal_add (asymptoticConeUnitAngle_nonneg a b)
      (asymptoticConeUnitAngle_nonneg b d)]
    exact ENNReal.ofReal_le_ofReal (asymptoticConeUnitAngle_triangle a b d)

end TauCeti
