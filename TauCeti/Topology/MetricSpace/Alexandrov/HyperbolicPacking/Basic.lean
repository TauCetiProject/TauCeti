/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.Alexandrov.HyperbolicAngle
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Finite packing bounds for comparison angles

The strict separation threshold permits passage of the same bound to metric
limits. Configurations consist of finitely many points distinct from a
chosen center, with their hyperbolic comparison angles measured at that center.
-/

public noncomputable section

namespace TauCeti

/-- A uniform cardinal bound for finite families whose comparison angles at
one center are all strictly greater than `α`. -/
def HyperbolicAnglePackingBound (X : Type*) [MetricSpace X] (α : ℝ) (N : ℕ) : Prop :=
  ∀ (k : ℕ) (p : X) (q : Fin k → X),
    (∀ i, q i ≠ p) →
    (∀ i j, i ≠ j →
      α < hyperbolicComparisonAngle (dist p (q i)) (dist p (q j)) (dist (q i) (q j))) →
    k ≤ N

/-- The angular packing bound controls the size of a finite family measured at any center. -/
theorem HyperbolicAnglePackingBound.card_fin_le {X : Type*} [MetricSpace X] {α : ℝ} {N : ℕ}
    (hX : HyperbolicAnglePackingBound X α N) {k : ℕ} {p : X} {q : Fin k → X}
    (hq : ∀ i, q i ≠ p)
    (hangle : ∀ i j, i ≠ j →
      α < hyperbolicComparisonAngle (dist p (q i)) (dist p (q j)) (dist (q i) (q j))) :
    k ≤ N := hX k p q hq hangle

/-- A cardinality bound for every comparison-angle separated family gives a packing bound. -/
theorem HyperbolicAnglePackingBound.of_card_fin_le {X : Type*} [MetricSpace X] {α : ℝ} {N : ℕ}
    (h : ∀ (k : ℕ) (p : X) (q : Fin k → X),
      (∀ i, q i ≠ p) →
      (∀ i j, i ≠ j →
        α < hyperbolicComparisonAngle (dist p (q i)) (dist p (q j)) (dist (q i) (q j))) →
      k ≤ N) : HyperbolicAnglePackingBound X α N := h

/-- Comparison-angle packing bounds restrict along isometric embeddings. -/
theorem HyperbolicAnglePackingBound.of_isometry
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] {α : ℝ} {N : ℕ}
    (hY : HyperbolicAnglePackingBound Y α N) {f : X → Y} (hf : Isometry f) :
    HyperbolicAnglePackingBound X α N := by
  intro k p q hq hangle
  apply hY k (f p) (f ∘ q)
  · intro i
    exact hf.injective.ne (hq i)
  · intro i j hij
    simpa only [Function.comp_apply, hf.dist_eq] using hangle i j hij

end TauCeti
