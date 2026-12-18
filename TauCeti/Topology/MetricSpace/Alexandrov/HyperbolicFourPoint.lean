/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.Alexandrov.HyperbolicAngle
public import Mathlib.Data.Fintype.Basic

/-!
# The curvature minus one four-point condition

The condition is expressed entirely in distances. Its stability under
convergence of finite configurations uses positivity of the limiting adjacent
sides; it does not require nondegenerate comparison triangles.

Reference: Burago--Gromov--Perelman (1992), Definition 2.3, p. 5.
-/

open Filter Topology

public noncomputable section

namespace TauCeti

/-- The curvature minus one Alexandrov four-point comparison condition. -/
def HasHyperbolicFourPointComparison (X : Type*) [MetricSpace X] : Prop :=
  ∀ q : Fin 4 → X, Function.Injective q →
    hyperbolicComparisonAngle (dist (q 0) (q 1)) (dist (q 0) (q 2)) (dist (q 1) (q 2)) +
      hyperbolicComparisonAngle (dist (q 0) (q 1)) (dist (q 0) (q 3)) (dist (q 1) (q 3)) +
      hyperbolicComparisonAngle (dist (q 0) (q 2)) (dist (q 0) (q 3)) (dist (q 2) (q 3)) ≤
      2 * Real.pi

/-- The three comparison angles at the first point of a distinct quadruple sum to at most `2π`.
-/
theorem HasHyperbolicFourPointComparison.angle_sum_le {X : Type*} [MetricSpace X]
    (hX : HasHyperbolicFourPointComparison X) (q : Fin 4 → X) (hq : Function.Injective q) :
    hyperbolicComparisonAngle (dist (q 0) (q 1)) (dist (q 0) (q 2)) (dist (q 1) (q 2)) +
      hyperbolicComparisonAngle (dist (q 0) (q 1)) (dist (q 0) (q 3)) (dist (q 1) (q 3)) +
      hyperbolicComparisonAngle (dist (q 0) (q 2)) (dist (q 0) (q 3)) (dist (q 2) (q 3)) ≤
      2 * Real.pi := hX q hq

/-- To verify hyperbolic four-point comparison, bound the angle sum for each distinct quadruple. -/
theorem HasHyperbolicFourPointComparison.of_angle_sum_le {X : Type*} [MetricSpace X]
    (hX : ∀ q : Fin 4 → X, Function.Injective q →
      hyperbolicComparisonAngle (dist (q 0) (q 1)) (dist (q 0) (q 2)) (dist (q 1) (q 2)) +
        hyperbolicComparisonAngle (dist (q 0) (q 1)) (dist (q 0) (q 3)) (dist (q 1) (q 3)) +
        hyperbolicComparisonAngle (dist (q 0) (q 2)) (dist (q 0) (q 3)) (dist (q 2) (q 3)) ≤
        2 * Real.pi) : HasHyperbolicFourPointComparison X := hX

/-- Four-point comparison restricts along isometric embeddings. -/
theorem HasHyperbolicFourPointComparison.of_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hY : HasHyperbolicFourPointComparison Y) {f : X → Y} (hf : Isometry f) :
    HasHyperbolicFourPointComparison X := by
  intro q hq
  simpa only [Function.comp_apply, hf.dist_eq] using hY (f ∘ q) (hf.injective.comp hq)

private theorem eventually_injective_of_tendsto_dist
    {ι κ : Type*} [Finite κ] {l : Filter ι} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {Y : Type*} [MetricSpace Y] {q : κ → Y} {f : ∀ i, κ → X i} (hq : Function.Injective q)
    (hf : ∀ a b, Tendsto (fun i ↦ dist (f i a) (f i b)) l (𝓝 (dist (q a) (q b)))) :
    ∀ᶠ i in l, Function.Injective (f i) := by
  have hpair (a b : κ) : ∀ᶠ i in l, f i a = f i b → a = b := by
    by_cases hab : a = b
    · exact .of_forall (fun _ _ ↦ hab)
    · have hpos : 0 < dist (q a) (q b) := dist_pos.mpr (hq.ne hab)
      filter_upwards [(hf a b).eventually_const_lt hpos] with i hi heq
      simp [heq] at hi
  simpa only [Function.Injective, Filter.eventually_all] using
    (Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr (hpair a))

/-- A distance limit of quadruples satisfying the four-point inequality
satisfies that inequality, provided the limiting points are distinct. -/
theorem HasHyperbolicFourPointComparison.angle_sum_le_of_tendsto_dist
    {ι : Type*} {l : Filter ι} [l.NeBot] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {Y : Type*} [MetricSpace Y] {q : Fin 4 → Y} {f : ∀ i, Fin 4 → X i}
    (hX : ∀ᶠ i in l, HasHyperbolicFourPointComparison (X i)) (hq : Function.Injective q)
    (hf : ∀ a b, Tendsto (fun i ↦ dist (f i a) (f i b)) l (𝓝 (dist (q a) (q b)))) :
    hyperbolicComparisonAngle (dist (q 0) (q 1)) (dist (q 0) (q 2)) (dist (q 1) (q 2)) +
      hyperbolicComparisonAngle (dist (q 0) (q 1)) (dist (q 0) (q 3)) (dist (q 1) (q 3)) +
      hyperbolicComparisonAngle (dist (q 0) (q 2)) (dist (q 0) (q 3)) (dist (q 2) (q 3)) ≤
      2 * Real.pi := by
  have h01 : dist (q 0) (q 1) ≠ 0 := dist_ne_zero.mpr (hq.ne (by decide))
  have h02 : dist (q 0) (q 2) ≠ 0 := dist_ne_zero.mpr (hq.ne (by decide))
  have h03 : dist (q 0) (q 3) ≠ 0 := dist_ne_zero.mpr (hq.ne (by decide))
  apply le_of_tendsto (((tendsto_hyperbolicComparisonAngle (hf 0 1) (hf 0 2) (hf 1 2) h01 h02).add
    (tendsto_hyperbolicComparisonAngle (hf 0 1) (hf 0 3) (hf 1 3) h01 h03)).add
    (tendsto_hyperbolicComparisonAngle (hf 0 2) (hf 0 3) (hf 2 3) h02 h03))
  filter_upwards [hX, eventually_injective_of_tendsto_dist hq hf] with i hi hi_inj
  exact hi.angle_sum_le (f i) hi_inj

end TauCeti
