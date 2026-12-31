/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import TauCeti.NumberTheory.Padics.LogarithmBranch
public import TauCeti.RingTheory.Robba.Differentiation
public import TauCeti.RingTheory.Robba.LogarithmicPrimitive
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Pointwise realization of logarithmic Laurent series

A polynomial over the Laurent algebra of an annulus is realized by evaluating its coefficients
and substituting a branch of the logarithm for its variable. This is a homomorphism to functions
on the annulus. At a nonzero point of interior radius, differentiation of these functions agrees
with the formal derivation that sends the logarithm to the inverse coordinate.

This is the local realization used by A. Besser, *Coleman integration using the Tannakian
formalism*, §5, and H. Furusho, *p-adic multiple zeta values I*, §2.1.
-/

public section

open Filter Polynomial Topology
open scoped Polynomial

namespace TauCeti.LaurentOn

variable {K L : Type*} {I : Set ℝ} [Fact (I ∩ Set.Ioi 0).Nonempty]

section TotalEvaluation

variable [NormedRing K] [IsUltrametricDist K] [CompleteSpace K]
  [DivisionRing L] [TopologicalSpace L]

/-- The value of a polynomial in a logarithm at `z`, obtained by evaluating its Laurent
coefficients at `z` and substituting `ℓ z` for the variable. Use `realizeAdjoinLog` for the
algebra homomorphism on points of convergence. -/
noncomputable def adjoinLogEval [SMul K L] (ℓ : L → L) (F : (LaurentOn K I)[X]) (z : L) : L :=
  F.sum fun n f ↦ laurentSeriesEval f.val z * (ℓ z) ^ n

/-- The value is the finite sum obtained by evaluating each coefficient and multiplying by
the corresponding power of `ℓ z`. -/
theorem adjoinLogEval_def [SMul K L] (ℓ : L → L) (F : (LaurentOn K I)[X]) (z : L) :
    adjoinLogEval ℓ F z = F.sum fun n f ↦ laurentSeriesEval f.val z * (ℓ z) ^ n :=
  (rfl)

/-- Total evaluation of a constant polynomial is evaluation of its Laurent coefficient. -/
@[simp]
theorem adjoinLogEval_C [SMulWithZero K L] (ℓ : L → L) (f : LaurentOn K I) (z : L) :
    adjoinLogEval ℓ (C f) z = laurentSeriesEval f.val z := by
  rw [adjoinLogEval_def, Polynomial.sum_C_index] <;> simp

/-- Total evaluation of the logarithmic variable is the chosen logarithm. -/
@[simp]
theorem adjoinLogEval_X [MulActionWithZero K L] (ℓ : L → L) (z : L) :
    adjoinLogEval (K := K) (I := I) ℓ X z = ℓ z := by
  rw [adjoinLogEval_def, Polynomial.sum_X_index] <;> simp

end TotalEvaluation

variable [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

section Evaluation

variable [NormedField L] [NormedAlgebra K L] [IsUltrametricDist L] [CompleteSpace L]

/-- Pointwise realization of a polynomial in a logarithm as a function on the nonzero points with
norm in the convergence set, using `ℓ` for the logarithm. -/
noncomputable def realizeAdjoinLog (ℓ : L → L) :
    (LaurentOn K I)[X] →ₐ[K] ({z : L // ‖z‖ ∈ I ∧ z ≠ 0} → L) :=
  AlgHom.pi fun z ↦ aevalTower (eval K I (z : L) z.property.1 z.property.2) (ℓ z)

/-- The realized value at a point of convergence is polynomial evaluation after evaluating
the Laurent coefficients. -/
theorem realizeAdjoinLog_apply (ℓ : L → L) (F : (LaurentOn K I)[X])
    (z : {z : L // ‖z‖ ∈ I ∧ z ≠ 0}) :
    realizeAdjoinLog ℓ F z =
      F.eval₂ (eval K I (z : L) z.property.1 z.property.2).toRingHom (ℓ z) := by
  simp only [realizeAdjoinLog, AlgHom.pi_apply, Polynomial.aevalTower, Polynomial.eval₂AlgHom_apply,
    AlgHom.toRingHom_eq_coe]

/-- At a point of convergence the total evaluation agrees with the realization homomorphism. -/
theorem adjoinLogEval_eq_realizeAdjoinLog (ℓ : L → L) (F : (LaurentOn K I)[X])
    {z : L} (hz : ‖z‖ ∈ I ∧ z ≠ 0) : adjoinLogEval ℓ F z = realizeAdjoinLog ℓ F ⟨z, hz⟩ := by
  simp only [realizeAdjoinLog_apply, Polynomial.eval₂_eq_sum, adjoinLogEval_def,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, eval_apply]

/-- Realization on constant polynomials is Laurent evaluation. -/
@[simp]
theorem realizeAdjoinLog_C (ℓ : L → L) (f : LaurentOn K I)
    (z : {z : L // ‖z‖ ∈ I ∧ z ≠ 0}) :
    realizeAdjoinLog ℓ (C f) z = eval K I (z : L) z.property.1 z.property.2 f := by
  simp [realizeAdjoinLog_apply]

/-- The logarithmic variable is realized as the chosen logarithm. -/
@[simp]
theorem realizeAdjoinLog_X (ℓ : L → L) (z : {z : L // ‖z‖ ∈ I ∧ z ≠ 0}) :
    realizeAdjoinLog (K := K) ℓ X z = ℓ z := by
  simp [realizeAdjoinLog_apply]

/-- Realization commutes with restriction to a smaller annulus. -/
@[simp]
theorem realizeAdjoinLog_map_restrict (ℓ : L → L) {J : Set ℝ}
    [Fact (J ∩ Set.Ioi 0).Nonempty] (h : J ⊆ I) (F : (LaurentOn K I)[X])
    (z : {z : L // ‖z‖ ∈ J ∧ z ≠ 0}) :
    realizeAdjoinLog ℓ (F.map (restrict (R := K) h : LaurentOn K I →+* LaurentOn K J)) z =
      realizeAdjoinLog ℓ F ⟨z, h z.property.1, z.property.2⟩ := by
  simp only [realizeAdjoinLog_apply, Polynomial.eval₂_map]
  congr 1
  ext f
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, eval_restrict]

end Evaluation

variable [NontriviallyNormedField L] [NormedAlgebra K L] [IsUltrametricDist L] [CompleteSpace L]

/-- Realizing a polynomial in a logarithm commutes with the formal derivation at each nonzero
point of interior radius where the chosen logarithm has derivative `1 / z`. -/
theorem hasDerivAt_adjoinLogEval {ℓ : L → L} {x : L} (hx : x ≠ 0) (hI : ‖x‖ ∈ interior I)
    (hℓ : HasDerivAt ℓ x⁻¹ x) (F : (LaurentOn K I)[X]) :
    HasDerivAt (adjoinLogEval ℓ F) (adjoinLogEval ℓ (derivativeAdjoinLog K I F) x) x := by
  let e := realizeAdjoinLog (K := K) (I := I) ℓ
  have hxI : ‖x‖ ∈ I ∧ x ≠ 0 := ⟨interior_subset hI, hx⟩
  have hnear : ∀ᶠ z : L in 𝓝 x, ‖z‖ ∈ I ∧ z ≠ 0 :=
    (continuous_norm.continuousAt.eventually (mem_interior_iff_mem_nhds.1 hI)).and
      (eventually_ne_nhds hx)
  have he (P : (LaurentOn K I)[X]) {z : L} (hz : ‖z‖ ∈ I ∧ z ≠ 0) :
      adjoinLogEval ℓ P z = e P ⟨z, hz⟩ := adjoinLogEval_eq_realizeAdjoinLog ℓ P hz
  have hX : HasDerivAt (adjoinLogEval ℓ (X : (LaurentOn K I)[X]))
      (adjoinLogEval ℓ (derivativeAdjoinLog K I X) x) x := by
    refine (hℓ.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp [he _ hxI, e]
    · filter_upwards [hnear] with z hz
      simp [he _ hz, e]
  induction F using Polynomial.induction_on with
  | C f =>
    refine ((hasDerivAt_eval f hx hI).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp [he _ hxI, e]
    · filter_upwards [hnear] with z hz
      simp [he _ hz, e, eval_apply]
  | add P Q hP hQ =>
    refine ((hP.add hQ).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [map_add, he _ hxI, Pi.add_apply]
    · filter_upwards [hnear] with z hz
      simp only [he _ hz, map_add, Pi.add_apply]
  | monomial n f hP =>
    rw [pow_succ, ← mul_assoc]
    refine ((hP.mul hX).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Derivation.leibniz, smul_eq_mul, he _ hxI, map_add, map_mul, Pi.add_apply,
        Pi.mul_apply]
      ring
    · filter_upwards [hnear] with z hz
      simp only [he _ hz, map_mul, Pi.mul_apply]

/-- For a branch of the p-adic logarithm, the derivative of a realized polynomial in the logarithm
with convergent Laurent series coefficients is the realization of its formal derivative. -/
theorem hasDerivAt_adjoinLogEval_of_isLogBranch [CharZero L] {p : ℕ} {a : L} {ℓ : L → L}
    (hℓ : IsLogBranch p a ℓ) {x : L} (hx : x ≠ 0) (hI : ‖x‖ ∈ interior I)
    (F : (LaurentOn K I)[X]) :
    HasDerivAt (adjoinLogEval ℓ F) (adjoinLogEval ℓ (derivativeAdjoinLog K I F) x) x :=
  hasDerivAt_adjoinLogEval hx hI (hℓ.hasDerivAt hx) F

end TauCeti.LaurentOn
