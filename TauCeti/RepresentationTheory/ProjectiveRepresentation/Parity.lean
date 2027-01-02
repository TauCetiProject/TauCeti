/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Unitary
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Parity for projective unitary lifts

A parity implements inversion by a unitary involution. Conjugating a bounded
operator by parity reflects its translates, preserves the order and preserves
the trace on trace-class operators.

Compare Fulsche–Galke, *Quantum harmonic analysis on locally compact abelian
groups*, Assumption 2 and Example 2.10, p. 9. We take the implementing
involution as data. For a lift of an abelian group on a nonzero space we derive
symmetry of the multiplier under inversion.
-/

public section

noncomputable section

namespace TauCeti.ProjectiveUnitaryLift

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On a nonzero space a phase is determined by its product with a fixed unitary. -/
private theorem circle_smul_left_injective [Nontrivial H] (U : StrongUnitary ℂ H) :
    Function.Injective fun z : Circle ↦ z • U := fun z w h ↦ by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  exact Circle.ext <| smul_left_injective ℂ hv <| by simpa using congr($h (U⁻¹ v))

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

attribute [simp] Parity.square

@[simp] theorem inv_eq : R.P⁻¹ = R.P :=
  (eq_inv_of_mul_eq_one_left R.square).symm

/-- The implementing unitary is an involution of the Hilbert space. -/
@[simp] theorem P_apply_P_apply (v : H) : R.P (R.P v) = v := by
  rw [← StrongUnitary.mul_apply, R.square, StrongUnitary.one_apply]

/-- Parity intertwines the lifts at inverse group elements. -/
theorem mul_apply (x : G) : R.P * D x = D x⁻¹ * R.P := by
  rw [← R.reflect, mul_assoc _ R.P R.P, R.square, mul_one]

/-- For a lift of an abelian group on a nonzero space, parity forces symmetry of the multiplier
under inversion. -/
theorem multiplier_inv_inv {X : Type*} [CommGroup X] [TopologicalSpace X]
    {D : ProjectiveUnitaryLift X H} [Nontrivial H] (R : D.Parity) (x y : X) :
    D.multiplier x⁻¹ y⁻¹ = D.multiplier x y := by
  have h : D x⁻¹ * D y⁻¹ = R.P * (D x * D y) * R.P := by
    rw [← mul_assoc, R.mul_apply, mul_assoc (D x⁻¹) R.P (D y),
      mul_assoc (D x⁻¹), R.reflect]
  rw [D.mul_eq, D.mul_eq x, mul_smul_comm, smul_mul_assoc] at h
  rw [R.reflect, mul_inv] at h
  exact circle_smul_left_injective _ h

/-- On a nonzero space, rephasing preserves this parity exactly for inversion-invariant phases. -/
theorem reflect_rephase_iff [ContinuousMul G] [Nontrivial H] (c : G → Circle)
    (hc : Continuous c) (hc₁ : c 1 = 1) :
    (∀ x, R.P * D.rephase c hc hc₁ x * R.P = D.rephase c hc hc₁ x⁻¹) ↔
      ∀ x, c x⁻¹ = c x := by
  simp only [rephase_apply, mul_smul_comm, smul_mul_assoc, R.reflect]
  exact ⟨fun h x => (circle_smul_left_injective _ (h x)).symm, fun h x => by rw [h x]⟩

/-- The same unitary implements parity after an even rephasing. -/
def rephase [ContinuousMul G] (c : G → Circle) (hc : Continuous c) (hc₁ : c 1 = 1)
    (he : ∀ x, c x⁻¹ = c x) : (D.rephase c hc hc₁).Parity where
  P := R.P
  square := R.square
  reflect x := by rw [rephase_apply, rephase_apply, mul_smul_comm, smul_mul_assoc, R.reflect, he]

@[simp] theorem rephase_P [ContinuousMul G] (c : G → Circle) (hc : Continuous c)
    (hc₁ : c 1 = 1) (he : ∀ x, c x⁻¹ = c x) : (R.rephase c hc hc₁ he).P = R.P :=
  (rfl)

/-- Reflection of bounded operators by parity. As a star algebra equivalence it
reflects and preserves order by `map_le_map_iff R.reflection`. -/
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

/-- Reflecting a translate is translating the reflection by the inverse. -/
theorem reflection_conjStarAlgAut (x : G) (A : B) :
    R.reflection (D.conjStarAlgAut x A) = D.conjStarAlgAut x⁻¹ (R.reflection A) := by
  simp only [reflection_def, conjStarAlgAut_def, ← Unitary.conjStarAlgAut_mul_apply,
    ← StrongUnitary.toUnitary_mul, R.mul_apply]

open OperatorIdealFamily ContinuousLinearMap

/-- An operator is trace class exactly when its reflection is. -/
theorem reflection_mem_traceClass_iff (T : B) :
    R.reflection T ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule ↔
      T ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  rw [reflection_def, conjStarAlgAut_mem_finiteSubmodule_iff]

/-- Reflection preserves the trace, including its zero value outside the trace class. -/
@[simp] theorem trace_reflection (T : B) : (R.reflection T).trace = T.trace := by
  rw [reflection_def, Unitary.trace_conjStarAlgAut]

end Parity

end TauCeti.ProjectiveUnitaryLift
