/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Unitary
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Parity for projective unitary lifts

A parity implements inversion by a unitary involution. Conjugating a bounded
operator by parity reflects its translates, preserves the order and preserves
the trace on trace-class operators. Reflection of a function is precomposition
by inversion.

Compare Fulsche–Galke, *Quantum harmonic analysis on locally compact abelian
groups*, Assumption 2 and Example 2.10, p. 9. We take the implementing
involution as data and derive symmetry of the multiplier on a nonzero space.
-/

public section

noncomputable section

namespace TauCeti.ProjectiveUnitaryLift

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A unitary involution implementing inversion of the lifted family. -/
@[ext]
structure Parity (D : ProjectiveUnitaryLift G H) where
  /-- The implementing unitary. -/
  P : StrongUnitary ℂ H
  /-- The unitary squares to the identity. -/
  square : P * P = 1
  /-- Conjugation takes the lift at a point to the lift at its inverse. -/
  reflect : ∀ x, P * D x * P = D x⁻¹

namespace Parity

variable {D : ProjectiveUnitaryLift G H} (R : D.Parity)
local notation "B" => H →L[ℂ] H

@[simp] theorem inv_eq : R.P⁻¹ = R.P :=
  (eq_inv_of_mul_eq_one_left R.square).symm

/-- Parity intertwines the lifts at inverse group elements. -/
theorem mul_apply (x : G) : R.P * D x = D x⁻¹ * R.P := by
  rw [← R.reflect, mul_assoc _ R.P R.P, R.square, mul_one]

/-- On a nonzero space, parity forces symmetry of the multiplier under inversion. -/
theorem multiplier_inv_inv {X : Type*} [CommGroup X] [TopologicalSpace X]
    {D : ProjectiveUnitaryLift X H} [Nontrivial H] (R : D.Parity) (x y : X) :
    D.multiplier x⁻¹ y⁻¹ = D.multiplier x y := by
  have h : D x⁻¹ * D y⁻¹ = R.P * (D x * D y) * R.P := by
    rw [← mul_assoc, R.mul_apply, mul_assoc (D x⁻¹) R.P (D y),
      mul_assoc (D x⁻¹), R.reflect]
  rw [D.mul_eq, D.mul_eq x, mul_smul_comm, smul_mul_assoc] at h
  rw [R.reflect, mul_inv] at h
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  apply Circle.ext
  apply smul_left_injective ℂ hv
  simpa using congr($(h) ((D (x⁻¹ * y⁻¹))⁻¹ v))

/-- Rephasing preserves this parity exactly for inversion-invariant phases. -/
theorem reflect_rephase_iff [ContinuousMul G] [Nontrivial H] (c : G → Circle)
    (hc : Continuous c) (hc₁ : c 1 = 1) :
    (∀ x, R.P * D.rephase c hc hc₁ x * R.P = D.rephase c hc hc₁ x⁻¹) ↔
      ∀ x, c x⁻¹ = c x := by
  simp only [rephase_apply, mul_smul_comm, smul_mul_assoc, R.reflect]
  refine ⟨fun h x => ?_, fun h x => by rw [h x]⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  apply Circle.ext
  apply smul_left_injective ℂ hv
  simpa using congr($(h x) ((D x⁻¹)⁻¹ v)).symm

/-- The same unitary implements parity after an even rephasing. -/
def rephase [ContinuousMul G] (c : G → Circle) (hc : Continuous c) (hc₁ : c 1 = 1)
    (he : ∀ x, c x⁻¹ = c x) : (D.rephase c hc hc₁).Parity where
  P := R.P
  square := R.square
  reflect x := by rw [rephase_apply, rephase_apply, mul_smul_comm, smul_mul_assoc, R.reflect, he]

@[simp] theorem rephase_P [ContinuousMul G] (c : G → Circle) (hc : Continuous c)
    (hc₁ : c 1 = 1) (he : ∀ x, c x⁻¹ = c x) : (R.rephase c hc hc₁ he).P = R.P :=
  (rfl)

/-- Reflection of bounded operators by parity. -/
def reflection : B ≃⋆ₐ[ℂ] B := Unitary.conjStarAlgAut ℂ B R.P.toUnitary

theorem reflection_def : R.reflection = Unitary.conjStarAlgAut ℂ B R.P.toUnitary :=
  (rfl)

theorem reflection_apply (A : B) :
    R.reflection A = R.P.toCLM * A * R.P.toCLM := by
  simp [reflection_def, StrongUnitary.coe_toUnitary, StrongUnitary.star_toCLM]

@[simp] theorem reflection_apply_apply (A : B) (v : H) :
    R.reflection A v = R.P (A (R.P v)) := by
  simp [reflection_apply]

/-- Parity interchanges lifted operators at inverse elements. -/
@[simp] theorem reflection_toCLM (x : G) : R.reflection (D x).toCLM = (D x⁻¹).toCLM := by
  rw [reflection_apply, ← StrongUnitary.toCLM_mul, ← StrongUnitary.toCLM_mul, R.reflect]

@[simp] theorem reflection_reflection (A : B) : R.reflection (R.reflection A) = A := by
  rw [reflection_def, ← Unitary.conjStarAlgAut_mul_apply,
    ← StrongUnitary.toUnitary_mul, R.square]
  simp

@[simp] theorem symm_reflection : R.reflection.symm = R.reflection := by
  ext A : 1
  rw [StarAlgEquiv.symm_apply_eq, R.reflection_reflection]

@[simp] theorem norm_reflection (A : B) : ‖R.reflection A‖ = ‖A‖ :=
  StarAlgEquiv.norm_map _ _

theorem reflection_adjoint (A : B) :
    R.reflection (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.adjoint (R.reflection A) :=
  map_star R.reflection A

@[simp] theorem reflection_le_reflection_iff (A T : B) :
    R.reflection A ≤ R.reflection T ↔ A ≤ T :=
  map_le_map_iff R.reflection

/-- Reflecting a translate is translating the reflection by the inverse. -/
theorem reflection_conjStarAlgAut (x : G) (A : B) :
    R.reflection (D.conjStarAlgAut x A) = D.conjStarAlgAut x⁻¹ (R.reflection A) := by
  simp only [reflection_def, conjStarAlgAut_def, ← Unitary.conjStarAlgAut_mul_apply,
    ← StrongUnitary.toUnitary_mul, R.mul_apply]

open OperatorIdealFamily ContinuousLinearMap

/-- An operator is trace class exactly when its reflection is. -/
@[simp] theorem reflection_mem_traceClass_iff (T : B) :
    R.reflection T ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule ↔
      T ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  have h : ∀ {A : B}, A ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule →
      R.reflection A ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    intro A hA
    rw [reflection_apply, mul_assoc]
    exact comp_comp_mem_traceClass _ hA _
  exact ⟨fun hT => by simpa only [reflection_reflection] using h hT, h⟩

/-- Reflection preserves the trace, including its zero value outside the trace class. -/
@[simp] theorem trace_reflection (T : B) : (R.reflection T).trace = T.trace := by
  by_cases hT : T ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule
  · have h : T ∘L R.P.toCLM ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule := by
      simpa using comp_comp_mem_traceClass (.id ℂ H) hT R.P.toCLM
    rw [reflection_apply, mul_assoc, mul_def, mul_def, trace_comp_comm _ h]
    rw [← mul_def, ← mul_def, mul_assoc, ← StrongUnitary.toCLM_mul, R.square]
    simp
  · rw [trace_of_notMem (mt (R.reflection_mem_traceClass_iff T).mp hT), trace_of_notMem hT]

end Parity

end TauCeti.ProjectiveUnitaryLift
