/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ProjectiveRepresentation.IntegratedConjugation.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Integral

/-!
# Testing integrated conjugation against trace-class operators

The bilinear trace pairing with a bounded operator average is the integral of
the pairings. This remains valid for orbits that are only strongly continuous.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace TauCeti.ProjectiveUnitaryLift

open OperatorIdealFamily

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (D : ProjectiveUnitaryLift G H) {μ : Measure G}
  [μ.InnerRegularCompactLTTop]

/-- Testing against a trace-class operator commutes with integrated conjugation.
The trace-class factor is on the left, and the weight is not conjugated. -/
theorem trace_comp_integratedConjugation (f : G →₁[μ] ℂ) (A : H →L[ℂ] H)
    (T : OperatorGauge.Carrier ((traceClass ℂ).operatorGauge H H)) :
    Integrable (fun x ↦ f x * (T.toContinuousLinearMap ∘L D.conjStarAlgAut x A).trace) μ ∧
      (T.toContinuousLinearMap ∘L D.integratedConjugation μ f A).trace =
        ∫ x, f x * (T.toContinuousLinearMap ∘L D.conjStarAlgAut x A).trace ∂μ := by
  have h := trace_comp_eq_integral_of_inner_eq_integral
    (K := fun x ↦ f x • D.conjStarAlgAut x A) (A := D.integratedConjugation μ f A)
    T.mem_finiteSubmodule
    (fun u v ↦ by
      simp only [smul_apply, inner_smul_right]
      exact (D.integrable_mul_inner_conjStarAlgAut_apply (L1.integrable_coeFn f) A v u).1)
    ((L1.integrable_coeFn f).norm.mul_const ‖A‖)
    (fun v ↦ .of_forall fun x ↦ (f x • D.conjStarAlgAut x A).le_of_opNorm_le
      (by rw [norm_smul, norm_conjStarAlgAut_apply]) v)
    (fun u v ↦ by simpa only [smul_apply, inner_smul_right] using
      D.inner_integratedConjugation_apply f A v u)
  simpa only [comp_smul, trace_smul] using h

end TauCeti.ProjectiveUnitaryLift
