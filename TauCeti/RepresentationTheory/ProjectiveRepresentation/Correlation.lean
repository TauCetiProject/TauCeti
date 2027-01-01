/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ProjectiveRepresentation.IdealAction
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.RankOne
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Trace correlations for projective unitary lifts

Pairing a trace-class operator `T` with translates of a bounded operator `A` gives the
bounded continuous function `x ↦ tr(T αₓ(A))`. Moving the translate across the trace
reduces continuity to the trace norm continuity of the orbit of `T`.

Compare Halvdansson, *Quantum harmonic analysis on locally compact groups*, Definition 3.7
and Lemmas 3.8 and 3.10, p. 11. Our left action replaces his argument by its inverse.
We take the inner product linear in the second variable.
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped BoundedContinuousFunction ComplexConjugate InnerProductSpace

namespace TauCeti.ProjectiveUnitaryLift

open OperatorIdealFamily

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : ProjectiveUnitaryLift G H)

local notation "B" => H →L[ℂ] H
local notation "S" => OperatorGauge.Carrier (operatorGauge (traceClass ℂ) H H)

/-- Transfer a translate across the trace pairing by applying the inverse action.
This identity also holds for the zero extension of trace off the trace class. -/
theorem trace_comp_conjStarAlgAut_eq (T A : B) (x : G) :
    (T ∘L D.conjStarAlgAut x A).trace = (D.conjStarAlgAut x⁻¹ T ∘L A).trace := by
  rw [← D.trace_conjStarAlgAut x⁻¹, ← mul_def, map_mul, ← D.conjStarAlgAut_mul_apply,
    inv_mul_cancel, _root_.map_one, StarAlgEquiv.one_apply, mul_def]

private theorem continuous_trace_comp_conjStarAlgAut (T : S) (A : B) :
    Continuous fun x ↦ (T.toContinuousLinearMap ∘L D.conjStarAlgAut x A).trace := by
  simpa only [D.trace_comp_conjStarAlgAut_eq, Function.comp_def, traceClassTraceCLM_apply,
    toContinuousLinearMap_compRight, toContinuousLinearMap_traceAction] using
    (traceClassTraceCLM ℂ H).continuous.comp
      (((traceClass ℂ).compRight A).continuous.comp (D.continuous_traceAction_inv T))

private theorem norm_trace_comp_conjStarAlgAut_le (T : S) (A : B) (x : G) :
    ‖(T.toContinuousLinearMap ∘L D.conjStarAlgAut x A).trace‖ ≤ ‖T‖ * ‖A‖ := by
  rw [D.trace_comp_conjStarAlgAut_eq, ← toContinuousLinearMap_traceAction, mul_comm]
  have h := (traceClassTraceCLM ℂ H).le_of_opNorm_le norm_traceClassTraceCLM_le
    ((traceClass ℂ).compRight A (D.traceAction x⁻¹ T))
  rw [traceClassTraceCLM_apply, toContinuousLinearMap_compRight, one_mul] at h
  refine h.trans ?_
  simpa using ((traceClass ℂ).compRight A).le_of_opNorm_le
    ((traceClass ℂ).norm_compRight_le A) (D.traceAction x⁻¹ T)

private def correlationLinear : S →ₗ[ℂ] B →ₗ[ℂ] (G →ᵇ ℂ) :=
  LinearMap.mk₂ ℂ (fun T A ↦ BoundedContinuousFunction.ofNormedAddCommGroup _
    (D.continuous_trace_comp_conjStarAlgAut T A) _ (D.norm_trace_comp_conjStarAlgAut_le T A))
    (fun T U A ↦ BoundedContinuousFunction.ext fun x ↦ by
      simp only [_root_.add_apply, BoundedContinuousFunction.ofNormedAddCommGroup,
        OperatorGauge.Carrier.toContinuousLinearMap_add, add_comp]
      exact trace_add (comp_right_mem_finiteSubmodule T.mem_finiteSubmodule _)
        (comp_right_mem_finiteSubmodule U.mem_finiteSubmodule _))
    (fun c T A ↦ BoundedContinuousFunction.ext fun x ↦ by
      simp [BoundedContinuousFunction.ofNormedAddCommGroup])
    (fun T A B' ↦ BoundedContinuousFunction.ext fun x ↦ by
      simp only [_root_.add_apply, BoundedContinuousFunction.ofNormedAddCommGroup,
        map_add, comp_add]
      exact trace_add (comp_right_mem_finiteSubmodule T.mem_finiteSubmodule _)
        (comp_right_mem_finiteSubmodule T.mem_finiteSubmodule _))
    (fun c T A ↦ BoundedContinuousFunction.ext fun x ↦ by
      simp [BoundedContinuousFunction.ofNormedAddCommGroup])

/-- The trace correlation `x ↦ tr(T αₓ(A))` as a continuous bilinear map. -/
def correlation : S →L[ℂ] B →L[ℂ] (G →ᵇ ℂ) :=
  D.correlationLinear.mkContinuous₂ 1 fun T A ↦ by
    rw [correlationLinear, LinearMap.mk₂_apply, one_mul]
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _

@[simp] theorem correlation_apply (T : S) (A : B) (x : G) :
    D.correlation T A x = (T.toContinuousLinearMap ∘L D.conjStarAlgAut x A).trace := by
  rw [correlation, LinearMap.mkContinuous₂_apply, correlationLinear, LinearMap.mk₂_apply]
  rfl

/-- A pointwise bound with the trace norm on the first argument. -/
theorem norm_correlation_apply_le (T : S) (A : B) (x : G) :
    ‖D.correlation T A x‖ ≤ ‖T‖ * ‖A‖ := by
  rw [correlation_apply]
  exact D.norm_trace_comp_conjStarAlgAut_le T A x

/-- Each correlation is uniformly bounded by the product of the two norms. -/
theorem norm_correlation_le (T : S) (A : B) :
    ‖D.correlation T A‖ ≤ ‖T‖ * ‖A‖ :=
  (BoundedContinuousFunction.norm_le (by positivity)).mpr (D.norm_correlation_apply_le T A)

/-- Inversion exchanges the trace-class and bounded slots. -/
theorem correlation_inv (T : S) (A : B) (x : G) :
    D.correlation T A x⁻¹ = (A ∘L D.conjStarAlgAut x T.toContinuousLinearMap).trace := by
  rw [correlation_apply, D.trace_comp_conjStarAlgAut_eq, inv_inv,
    ← toContinuousLinearMap_traceAction, trace_comp_comm A (D.traceAction x T).mem_finiteSubmodule]

/-- Translating the first argument left translates the correlation. -/
theorem correlation_traceAction (T : S) (A : B) (x y : G) :
    D.correlation (D.traceAction y T) A x = D.correlation T A (y⁻¹ * x) := by
  rw [correlation_apply, correlation_apply, conjStarAlgAut_mul_apply,
    D.trace_comp_conjStarAlgAut_eq T.toContinuousLinearMap, inv_inv,
    toContinuousLinearMap_traceAction]

/-- Translating the second argument right translates the correlation. -/
theorem correlation_conjStarAlgAut (T : S) (A : B) (x y : G) :
    D.correlation T (D.conjStarAlgAut y A) x = D.correlation T A (x * y) := by
  rw [correlation_apply, correlation_apply, conjStarAlgAut_mul_apply]

/-- Taking both adjoints conjugates the correlation. -/
theorem correlation_adjoint (T : S) (A : B) (x : G) :
    (adjoint T.toContinuousLinearMap ∘L D.conjStarAlgAut x (adjoint A)).trace =
      conj (D.correlation T A x) := by
  rw [correlation_apply, ← trace_comp_comm _ T.mem_finiteSubmodule,
    ← trace_adjoint_eq_conj_trace, adjoint_comp, conjStarAlgAut_adjoint]

/-- Rank-one tests give matrix elements of the translated operator. -/
theorem correlation_rankOne (u v : H) (A : B) (x : G) :
    D.correlation (traceClassRankOne ℂ u v) A x = ⟪v, D.conjStarAlgAut x A u⟫_ℂ := by
  rw [correlation_apply, toContinuousLinearMap_traceClassRankOne, trace_rankOne_comp]

/-- The correlation of two rank-one operators has a separate coefficient for each vector. -/
theorem correlation_rankOne_rankOne (u v a b : H) (x : G) :
    D.correlation (traceClassRankOne ℂ u v) (rankOne ℂ a b) x =
      ⟪v, D x a⟫_ℂ * ⟪D x b, u⟫_ℂ := by
  rw [correlation_rankOne, conjStarAlgAut_rankOne, rankOne_apply, inner_smul_right, mul_comm]

end TauCeti.ProjectiveUnitaryLift
