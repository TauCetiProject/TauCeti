/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticCone.RayDistance

/-!
# The compact asymptotic unit link

The link identifies based rays at zero asymptotic distance. The quotient
is compact whenever the based ray space is compact in the pointwise topology.

Reference: Kleiner--Lott, Theorem 41.2, Case 2, p. 2677, and Appendix G,
p. 2852 (corrected 2013).

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincare conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace TauCeti

variable {X : Type*} [MetricSpace X] {p : X}

/-- The metric quotient of minimizing rays by zero asymptotic distance. -/
def AsymptoticLink (p : X) (hcomparison : RayComparison p) :=
  @SeparationQuotient (basedMinimizingRays p)
    (asymptoticRayPseudoMetric hcomparison).toUniformSpace.toTopologicalSpace

/-- The separation quotient carries the metric induced by the asymptotic ray distance. -/
@[no_expose] instance instMetricSpaceAsymptoticLink (hcomparison : RayComparison p) :
    MetricSpace (AsymptoticLink p hcomparison) :=
  @SeparationQuotient.instMetricSpace (basedMinimizingRays p)
    (asymptoticRayPseudoMetric hcomparison)

/-- Send a based ray to its separation class in the asymptotic link. -/
def asymptoticLinkProjection (hcomparison : RayComparison p)
    (γ : basedMinimizingRays p) : AsymptoticLink p hcomparison :=
  @SeparationQuotient.mk (basedMinimizingRays p)
    (asymptoticRayPseudoMetric hcomparison).toUniformSpace.toTopologicalSpace γ

/-- The distance between two link points is the asymptotic distance between their rays. -/
@[simp] theorem dist_asymptoticLinkProjection (hcomparison : RayComparison p)
    (γ η : basedMinimizingRays p) :
    dist (asymptoticLinkProjection hcomparison γ) (asymptoticLinkProjection hcomparison η) =
      asymptoticRayDistance γ η := by
  unfold asymptoticLinkProjection instMetricSpaceAsymptoticLink
  exact (@SeparationQuotient.dist_mk (basedMinimizingRays p)
    (asymptoticRayPseudoMetric hcomparison) γ η).trans
      (asymptoticRayPseudoMetric_dist hcomparison γ η)

/-- Two projected rays agree if and only if their asymptotic distance vanishes. -/
theorem asymptoticLinkProjection_eq_iff (hcomparison : RayComparison p)
    (γ η : basedMinimizingRays p) :
    asymptoticLinkProjection hcomparison γ = asymptoticLinkProjection hcomparison η ↔
      asymptoticRayDistance γ η = 0 := by
  rw [← dist_asymptoticLinkProjection hcomparison, dist_eq_zero]

/-- Every link point has a based-ray representative. -/
theorem surjective_asymptoticLinkProjection (hcomparison : RayComparison p) :
    Function.Surjective (asymptoticLinkProjection hcomparison) := by
  exact @SeparationQuotient.surjective_mk (basedMinimizingRays p)
    (asymptoticRayPseudoMetric hcomparison).toUniformSpace.toTopologicalSpace

/-- A based minimizing ray supplies a point of the asymptotic link. -/
instance nonempty_asymptoticLink (hcomparison : RayComparison p)
    [Nonempty (basedMinimizingRays p)] : Nonempty (AsymptoticLink p hcomparison) :=
  Nonempty.map (asymptoticLinkProjection hcomparison) inferInstance

/-- The link is nonempty exactly when a based minimizing ray exists. -/
theorem nonempty_asymptoticLink_iff (hcomparison : RayComparison p) :
    Nonempty (AsymptoticLink p hcomparison) ↔ Nonempty (basedMinimizingRays p) :=
  ⟨fun ⟨l⟩ ↦ by
    obtain ⟨γ, _⟩ := surjective_asymptoticLinkProjection hcomparison l
    exact ⟨γ⟩, fun h ↦ Nonempty.map (asymptoticLinkProjection hcomparison) h⟩

/-- The quotient projection from rays with the pointwise topology is continuous. -/
theorem continuous_asymptoticLinkProjection (hcomparison : RayComparison p) :
    Continuous (asymptoticLinkProjection hcomparison) := by
  apply continuous_iff_continuousAt.mpr
  intro γ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have heval : Continuous (fun η : basedMinimizingRays p ↦ η.val 1) :=
    (continuous_apply 1).comp continuous_subtypeVal
  filter_upwards [heval.continuousAt.eventually (Metric.ball_mem_nhds (γ.val 1) hε)] with η hη
  rw [dist_asymptoticLinkProjection]
  exact (asymptoticRayDistance_le_dist_one hcomparison η γ).trans_lt hη

/-- Compactness of the based ray space makes the quotient link compact. -/
instance asymptoticLink_compactSpace [CompactSpace (basedMinimizingRays p)]
    (hcomparison : RayComparison p) :
    CompactSpace (AsymptoticLink p hcomparison) :=
  (surjective_asymptoticLinkProjection hcomparison).compactSpace
    (continuous_asymptoticLinkProjection hcomparison)

end TauCeti
