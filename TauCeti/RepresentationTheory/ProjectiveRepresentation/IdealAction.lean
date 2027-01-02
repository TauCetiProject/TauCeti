/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Unitary
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.RankOne
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Density
import TauCeti.Topology.MetricSpace.Isometry.Group

/-!
# Projective conjugation on Schatten classes

Conjugation by a strongly continuous projective unitary lift acts by surjective
linear isometries on every Schatten class, including compact operators at infinity.
The action is jointly continuous in the ideal norm. At exponent one we transport
it to the nuclear norm carrier using `traceClassEquivSchattenClass`.

Compare Luef–Skrettingland, *Convolutions for localization operators*, Proposition 3.3,
p. 10, for translations on Euclidean phase space, and Fulsche–Galke, *Quantum harmonic
analysis on locally compact abelian groups*, Lemma 4.1, p. 16, for trace-class orbits.
-/

public section

noncomputable section

open Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.ProjectiveUnitaryLift

open OperatorIdealFamily

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : ProjectiveUnitaryLift G H) (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "S" => OperatorGauge.Carrier (operatorGauge (traceClass ℂ) H H)
local notation "B" => H →L[ℂ] H

private def schattenEmbedding (x : G) : SchattenClass ℂ p H H →ₗᵢ[ℂ] SchattenClass ℂ p H H :=
  let U := (StrongUnitary.linearIsometryEquiv (D x)).toLinearIsometry
  U.schattenClassMap U

private theorem toContinuousLinearMap_schattenEmbedding (x : G) (T : SchattenClass ℂ p H H) :
    (D.schattenEmbedding p x T).toContinuousLinearMap =
      D.conjStarAlgAut x T.toContinuousLinearMap := by
  simp only [schattenEmbedding, LinearIsometry.toContinuousLinearMap_schattenClassMap,
    conjStarAlgAut_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
    StrongUnitary.toCLM_inv, LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
    StrongUnitary.coe_linearIsometryEquiv]

private theorem surjective_schattenEmbedding (x : G) :
    Function.Surjective (D.schattenEmbedding p x) := by
  intro T
  refine ⟨D.schattenEmbedding p x⁻¹ T, OperatorGauge.Carrier.ext ?_⟩
  rw [toContinuousLinearMap_schattenEmbedding, toContinuousLinearMap_schattenEmbedding,
    ← symm_conjStarAlgAut, StarAlgEquiv.apply_symm_apply]

/-- Conjugation on the Schatten class for `1 ≤ p ≤ ∞`. The endpoint `p = ∞`
is the space of compact operators with its operator norm. -/
def schattenAction : G →* (SchattenClass ℂ p H H ≃ₗᵢ[ℂ] SchattenClass ℂ p H H) where
  toFun x :=
    LinearIsometryEquiv.ofSurjective (D.schattenEmbedding p x) (D.surjective_schattenEmbedding p x)
  map_one' := by
    ext T : 1
    apply OperatorGauge.Carrier.ext
    rw [LinearIsometryEquiv.coe_ofSurjective, toContinuousLinearMap_schattenEmbedding]
    simp
  map_mul' x y := by
    ext T : 1
    apply OperatorGauge.Carrier.ext
    simp only [LinearIsometryEquiv.coe_ofSurjective, LinearIsometryEquiv.coe_mul,
      Function.comp_apply, toContinuousLinearMap_schattenEmbedding, conjStarAlgAut_mul_apply]

-- Simplify the underlying operator before `map_inv` rewrites an inverse translate.
@[simp↓]
theorem toContinuousLinearMap_schattenAction (x : G) (T : SchattenClass ℂ p H H) :
    (D.schattenAction p x T).toContinuousLinearMap =
      D.conjStarAlgAut x T.toContinuousLinearMap := by
  simp only [schattenAction, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearIsometryEquiv.coe_ofSurjective, toContinuousLinearMap_schattenEmbedding]

theorem symm_schattenAction (x : G) :
    (D.schattenAction p x).symm = D.schattenAction p x⁻¹ := by
  rw [map_inv, LinearIsometryEquiv.inv_def]

@[simp]
theorem toContinuousLinearMap_schattenAction_symm (x : G) (T : SchattenClass ℂ p H H) :
    ((D.schattenAction p x).symm T).toContinuousLinearMap =
      (D.conjStarAlgAut x).symm T.toContinuousLinearMap := by
  rw [symm_schattenAction, toContinuousLinearMap_schattenAction, symm_conjStarAlgAut]

/-- Inclusions between Schatten classes intertwine the actions. -/
@[simp↓]
theorem schattenAction_inclusion {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (x : G) (T : SchattenClass ℂ p H H) :
    D.schattenAction q x (SchattenClass.inclusion hpq T) =
      SchattenClass.inclusion hpq (D.schattenAction p x T) := by
  apply OperatorGauge.Carrier.ext
  simp

/-- Conjugation on the trace-class carrier with its nuclear norm. -/
def traceClassAction : G →* (S ≃ₗᵢ[ℂ] S) where
  toFun x :=
    let e := traceClassEquivSchattenClass ℂ H H
    (e.trans (D.schattenAction 1 x)).trans e.symm
  map_one' := by
    ext T : 1
    simp
  map_mul' x y := by
    ext T : 1
    simp

@[simp↓]
theorem toContinuousLinearMap_traceClassAction (x : G) (T : S) :
    (D.traceClassAction x T).toContinuousLinearMap =
      D.conjStarAlgAut x T.toContinuousLinearMap := by
  simp [traceClassAction]

theorem symm_traceClassAction (x : G) : (D.traceClassAction x).symm = D.traceClassAction x⁻¹ := by
  rw [map_inv, LinearIsometryEquiv.inv_def]

@[simp]
theorem toContinuousLinearMap_traceClassAction_symm (x : G) (T : S) :
    ((D.traceClassAction x).symm T).toContinuousLinearMap =
      (D.conjStarAlgAut x).symm T.toContinuousLinearMap := by
  rw [symm_traceClassAction, toContinuousLinearMap_traceClassAction, symm_conjStarAlgAut]

/-- The identification with Schatten class one intertwines the two actions. -/
@[simp↓]
theorem traceClassEquivSchattenClass_traceClassAction (x : G) (T : S) :
    traceClassEquivSchattenClass ℂ H H (D.traceClassAction x T) =
      D.schattenAction 1 x (traceClassEquivSchattenClass ℂ H H T) := by
  simp [traceClassAction]

/-- The trace-class action moves both vectors of a rank-one operator. -/
@[simp↓]
theorem traceClassAction_traceClassRankOne (x : G) (u v : H) :
    D.traceClassAction x (traceClassRankOne ℂ u v) = traceClassRankOne ℂ (D x u) (D x v) :=
  OperatorGauge.Carrier.ext (by simp)

/-- Conjugation by a projective lift preserves the trace. Outside the trace class,
both sides are zero. -/
@[simp↓]
theorem trace_conjStarAlgAut (x : G) (A : B) : (D.conjStarAlgAut x A).trace = A.trace := by
  by_cases hA : A ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule
  · rw [conjStarAlgAut_apply, mul_assoc, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.trace_comp_comm _
        (comp_right_mem_finiteSubmodule hA (D x)⁻¹.toCLM)]
    congr 1
    ext v
    simp
  · have h : D.conjStarAlgAut x A ∉ ((traceClass ℂ).operatorGauge H H).finiteSubmodule := by
      simpa only [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply, conjStarAlgAut_def,
        ← Unitary.conjStarAlgEquiv_unitaryLinearIsometryEquiv, gauge_conjStarAlgEquiv] using hA
    rw [ContinuousLinearMap.trace_of_notMem h, ContinuousLinearMap.trace_of_notMem hA]

/-- Each orbit `x ↦ αₓ(T)` is continuous in the Schatten norm. For `p = ∞` this is operator-norm
continuity for compact `T`. -/
@[fun_prop]
theorem continuous_schattenAction (T : SchattenClass ℂ p H H) :
    Continuous fun x ↦ D.schattenAction p x T := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  let U := fun y ↦ D y * (D x)⁻¹
  have hlim (v : H) : Tendsto (fun y ↦ (U y).toCLM v) (𝓝 x) (𝓝 v) := by
    simpa [U] using (D.continuous_apply ((D x)⁻¹ v)).tendsto x
  have hT : schattenGauge p (D.schattenAction p x T).toContinuousLinearMap < ∞ :=
    (schattenOperatorGauge_apply _ _).symm.trans_lt (D.schattenAction p x T).gauge_lt_top
  have h := tendsto_schattenGauge_sub_comp_comp p hT
    (P := fun y ↦ (U y)⁻¹.toCLM) (Q := fun y ↦ (U y).toCLM) (C := 1) (D := 1)
    (fun y ↦ by exact_mod_cast (U y)⁻¹.norm_toCLM_le_one)
    (fun y ↦ by exact_mod_cast (U y).norm_toCLM_le_one)
    (fun v ↦ by simpa only [StrongUnitary.toCLM_inv, ContinuousLinearMap.adjoint_adjoint]
      using hlim v) hlim
  refine (SchattenClass.tendsto_iff_tendsto_schattenGauge_sub p).mpr (h.congr fun y ↦ ?_)
  have he : (U y).toCLM ∘L (D.schattenAction p x T).toContinuousLinearMap ∘L (U y)⁻¹.toCLM =
      (D.schattenAction p y T).toContinuousLinearMap := by
    ext v
    simp [U]
  rw [he, ← neg_sub, ← schattenOperatorGauge_apply, OperatorGauge.map_neg,
    schattenOperatorGauge_apply]

/-- Inverse orbits are continuous even when no continuity of inversion on `G` is assumed. -/
@[fun_prop]
theorem continuous_schattenAction_inv (T : SchattenClass ℂ p H H) :
    Continuous fun x ↦ D.schattenAction p x⁻¹ T := by
  have h : Continuous (fun x ↦ (D.schattenAction p x).toIsometryEquiv) :=
    IsometryEquiv.continuous_iff.mpr (D.continuous_schattenAction p)
  simp only [← D.symm_schattenAction]
  exact IsometryEquiv.continuous_iff.mp (IsometryEquiv.continuous_symm.comp h) T

/-- The Schatten action is jointly continuous in the group element and the operator. -/
@[fun_prop]
theorem continuous_schattenAction_uncurry :
    Continuous (fun z : G × SchattenClass ℂ p H H ↦ D.schattenAction p z.1 z.2) :=
  continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun x ↦ (D.schattenAction p x).isometry.lipschitzWith) (D.continuous_schattenAction p)

/-- Each orbit is continuous in trace norm. -/
@[fun_prop]
theorem continuous_traceClassAction (T : S) : Continuous fun x ↦ D.traceClassAction x T := by
  simpa [traceClassAction, Function.comp_def] using
    (traceClassEquivSchattenClass ℂ H H).symm.continuous.comp
      (D.continuous_schattenAction 1 (traceClassEquivSchattenClass ℂ H H T))

/-- Inverse orbits are continuous in trace norm, without assuming that inversion on `G` is
continuous. -/
@[fun_prop]
theorem continuous_traceClassAction_inv (T : S) : Continuous fun x ↦ D.traceClassAction x⁻¹ T := by
  simpa [traceClassAction, Function.comp_def] using
    (traceClassEquivSchattenClass ℂ H H).symm.continuous.comp
      (D.continuous_schattenAction_inv 1 (traceClassEquivSchattenClass ℂ H H T))

/-- The trace-class action is jointly continuous in the group element and the operator. -/
@[fun_prop]
theorem continuous_traceClassAction_uncurry :
    Continuous (fun z : G × S ↦ D.traceClassAction z.1 z.2) :=
  continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun x ↦ (D.traceClassAction x).isometry.lipschitzWith) D.continuous_traceClassAction

end TauCeti.ProjectiveUnitaryLift
