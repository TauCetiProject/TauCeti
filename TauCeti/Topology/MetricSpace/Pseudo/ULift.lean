/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ULift
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Closed balls in a universe lift

The distance on `ULift X` is the distance of the underlying points, so `Homeomorph.ulift`
restricts to a homeomorphism from the closed ball of `ULift X` about `x` onto the closed ball of
`X` about `x.down` (`Homeomorph.uliftClosedBall`). It moves a disk such as the closed unit ball
of `Fin n → ℝ` to a higher universe without changing it as a space.

`TauCeti.closedBallOnePoint c hc` is the point `(c)` of the lifted closed unit ball of `ℝ¹`, for
`|c| ≤ 1`; it depends continuously on `c` (`TauCeti.continuous_closedBallOnePoint`).
-/

public section

universe u

open Metric

namespace Homeomorph

variable {X : Type*} [PseudoMetricSpace X]

/-- The closed ball of `ULift X` about `x` is homeomorphic to the closed ball of `X` about
`x.down` of the same radius, by forgetting the universe lift. -/
def uliftClosedBall (x : ULift X) (r : ℝ) : closedBall x r ≃ₜ closedBall x.down r :=
  Homeomorph.ulift.subtype fun _ ↦ Iff.rfl

@[simp]
lemma coe_uliftClosedBall_apply (x : ULift X) (r : ℝ) (y : closedBall x r) :
    (uliftClosedBall x r y : X) = (y : ULift X).down :=
  (rfl)

@[simp]
lemma coe_uliftClosedBall_symm_apply (x : ULift X) (r : ℝ) (y : closedBall x.down r) :
    ((uliftClosedBall x r).symm y : ULift X) = ULift.up (y : X) :=
  (rfl)

end Homeomorph

namespace TauCeti

/-- The point `(c)` of the closed unit ball of `ℝ¹`, lifted to the universe `u`. -/
def closedBallOnePoint (c : ℝ) (hc : |c| ≤ 1) : closedBall (0 : ULift.{u} (Fin 1 → ℝ)) 1 :=
  ⟨ULift.up fun _ ↦ c, by
    rw [mem_closedBall, ULift.dist_eq, ULift.zero_down, Pi.zero_def, dist_pi_const,
      Real.dist_0_eq_abs]
    exact hc⟩

/-- The coordinate of `closedBallOnePoint c hc` is the constant `c`. -/
@[simp]
lemma closedBallOnePoint_down (c : ℝ) (hc : |c| ≤ 1) :
    ((closedBallOnePoint.{u} c hc : ULift.{u} (Fin 1 → ℝ))).down = fun _ ↦ c :=
  (rfl)

/-- `closedBallOnePoint` depends continuously on its coordinate. -/
@[fun_prop]
lemma continuous_closedBallOnePoint {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (h : ∀ x, |f x| ≤ 1) :
    Continuous fun x ↦ closedBallOnePoint.{u} (f x) (h x) :=
  (continuous_uliftUp.comp (continuous_pi fun _ ↦ hf)).subtype_mk _

end TauCeti
