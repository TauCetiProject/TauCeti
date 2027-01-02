/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.RingTheory.Kaehler.LieDeriv
public import TauCeti.RingTheory.Kaehler.Trace.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.Derivation.Matrix.Basic

/-!
# The double contraction of polynomial derivations

The Jacobian matrix of a derivation `D` of `R[x_i]` is `J_D = (∂_b (D x_a))_{a, b}`. For finitely
many variables, two derivations have the **double contraction** `tr (J_D J_E)`, a symmetric pairing
with values in polynomials, and the one-form `tr (dJ_D · J_E)`. These are the double-pole and
simple-pole anomalies of the normal-ordered lift of polynomial vector fields to the beta-gamma
system.

The pairing and the one-form are tied by the identities of a two-cocycle, which are the
consistency conditions forced on the two poles by the Jacobi identity. With `L` the Lie derivative
and `ι` the contraction,

* `tr (dJ_D · J_E) + tr (dJ_E · J_D) = d tr (J_D J_E)`
  (`Derivation.doubleContractionForm_add_swap`);
* `A ⟨D, E⟩ = ⟨[A, D], E⟩ + ⟨D, [A, E]⟩ + ι_E α(A, D) + ι_D α(A, E)`
  (`Derivation.apply_doubleContraction`);
* `L_A α(D, E) + α(A, [D, E]) = α([A, D], E) + α(D, [A, E]) + L_D α(A, E) - L_E α(A, D) +
  d ι_E α(A, D)` (`Derivation.doubleContractionForm_cocycle`),

where `⟨D, E⟩ = tr (J_D J_E)` and `α(D, E) = tr (dJ_D · J_E)`. They follow from
`J_{[D, E]} = D(J_E) - E(J_D) + [J_E, J_D]` (`Derivation.jacobianMatrix_lie`) and the calculus of
the one-forms `tr (N · dM)` of matrices over any commutative algebra (`Derivation.traceDerivForm`
for the universal derivation).

Both anomalies vanish on derivations which are strictly triangular for a common weight of the
variables (`Derivation.doubleContraction_eq_zero_of_triangular`,
`Derivation.doubleContractionForm_eq_zero_of_triangular`).

## Main definitions

* `Derivation.jacobianMatrix`: the Jacobian matrix of a polynomial derivation.
* `Derivation.doubleContraction`: the pairing `tr (J_D J_E)`.
* `Derivation.doubleContractionForm`: the one-form `tr (dJ_D · J_E)`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press (2007),
  §5.5.2, for the two-cocycle of double contractions.
* V. Gorbounov, F. Malikov, V. Schechtman, *Gerbes of chiral differential operators*,
  Math. Res. Lett. 7 (2000), for the identities satisfied by the two poles.
-/

public section

noncomputable section

open MvPolynomial

/-! ### Jacobian matrices and double contractions of polynomial derivations -/

namespace Derivation

variable {R ι : Type*}

local notation "𝒟" => Derivation R (MvPolynomial ι R) (MvPolynomial ι R)

section CommSemiring

variable [CommSemiring R]

/-- The Jacobian matrix `(∂_b (D x_a))_{a, b}` of a polynomial derivation `D`. -/
def jacobianMatrix : 𝒟 →ₗ[R] Matrix ι ι (MvPolynomial ι R) where
  toFun D := .of fun a b ↦ pderiv b (D (X a))
  map_add' D E := by ext; simp
  map_smul' r D := by ext; simp

/-- The entries of the Jacobian matrix. -/
@[simp]
theorem jacobianMatrix_apply (D : 𝒟) (a b : ι) : jacobianMatrix D a b = pderiv b (D (X a)) := (rfl)

variable [Fintype ι]

/-- The double contraction `tr (J_D J_E)` of two polynomial derivations. -/
def doubleContraction : 𝒟 →ₗ[R] 𝒟 →ₗ[R] MvPolynomial ι R :=
  ((LinearMap.mul R (Matrix ι ι (MvPolynomial ι R))).compr₂
    (Matrix.traceLinearMap ι R (MvPolynomial ι R))).compl₁₂ jacobianMatrix jacobianMatrix

/-- The double contraction is the trace of the product of the Jacobian matrices. -/
theorem doubleContraction_apply (D E : 𝒟) :
    doubleContraction D E = (jacobianMatrix D * jacobianMatrix E).trace := (rfl)

/-- The double contraction in terms of partial derivatives. -/
theorem doubleContraction_eq_sum (D E : 𝒟) :
    doubleContraction D E = ∑ a, ∑ b, pderiv b (D (X a)) * pderiv a (E (X b)) := by
  simp [doubleContraction_apply, Matrix.trace, Matrix.mul_apply, jacobianMatrix_apply]

/-- The double contraction is symmetric. -/
theorem doubleContraction_comm (D E : 𝒟) : doubleContraction D E = doubleContraction E D := by
  rw [doubleContraction_apply, doubleContraction_apply, Matrix.trace_mul_comm]

end CommSemiring

section CommRing

variable [CommRing R] [Fintype ι]

/-- The Jacobian matrix of a bracket: `J_{[D, E]} = D(J_E) - E(J_D) + [J_E, J_D]`. -/
theorem jacobianMatrix_lie (D E : 𝒟) :
    jacobianMatrix ⁅D, E⁆ = (jacobianMatrix E).map D - (jacobianMatrix D).map E +
      (jacobianMatrix E * jacobianMatrix D - jacobianMatrix D * jacobianMatrix E) := by
  -- The commutator of `∂_b` with a derivation `A` is `∑ c, ∂_b (A x_c) ∂_c`.
  have key (A : 𝒟) (b : ι) (f : MvPolynomial ι R) :
      pderiv b (A f) = A (pderiv b f) + ∑ c, pderiv c f * pderiv b (A (X c)) := by
    simp only [derivation_apply_eq_sum A f, derivation_apply_eq_sum A (pderiv b f), map_sum,
      smul_eq_mul, Derivation.leibniz, Finset.sum_add_distrib, pderiv_comm b]
    rw [add_comm]
    simp only [mul_comm]
  ext1 a b
  simp only [jacobianMatrix_apply, commutator_apply, map_sub, Matrix.add_apply, Matrix.sub_apply,
    Matrix.map_apply, Matrix.mul_apply]
  rw [key D b (E (X a)), key E b (D (X a))]
  ring

/-- The one-form `tr (dJ_D · J_E)` of two polynomial derivations. -/
def doubleContractionForm : 𝒟 →ₗ[R] 𝒟 →ₗ[R] Ω[MvPolynomial ι R⁄R] :=
  LinearMap.mk₂ R
    (fun D E ↦ traceDerivForm (KaehlerDifferential.D R _) (jacobianMatrix E) (jacobianMatrix D))
    (fun D D' E ↦ by rw [map_add, traceDerivForm_add_right])
    (fun r D E ↦ by rw [_root_.map_smul, traceDerivForm_smul_right])
    (fun D E E' ↦ by rw [map_add, traceDerivForm_add_left])
    (fun r D E ↦ by
      rw [_root_.map_smul, ← algebraMap_smul (MvPolynomial ι R) r, traceDerivForm_smul_left,
        algebraMap_smul])

/-- The one-form of the double contraction in terms of the Jacobian matrices. -/
theorem doubleContractionForm_apply (D E : 𝒟) : doubleContractionForm D E =
    traceDerivForm (KaehlerDifferential.D R _) (jacobianMatrix E) (jacobianMatrix D) := (rfl)

/-- The one-form of the double contraction in terms of partial derivatives. -/
theorem doubleContractionForm_eq_sum (D E : 𝒟) : doubleContractionForm D E =
    ∑ a, ∑ b, pderiv a (E (X b)) • KaehlerDifferential.D R _ (pderiv b (D (X a))) := by
  rw [doubleContractionForm_apply, traceDerivForm_def, Finset.sum_comm]
  simp only [jacobianMatrix_apply]

/-- The one-form of the double contraction is antisymmetric up to the differential of the double
contraction. -/
theorem doubleContractionForm_add_swap (D E : 𝒟) :
    doubleContractionForm D E + doubleContractionForm E D =
      KaehlerDifferential.D R _ (doubleContraction D E) := by
  classical
  rw [doubleContraction_apply, ← traceDerivForm_one_left, traceDerivForm_mul_right, one_mul,
    mul_one, add_comm, doubleContractionForm_apply, doubleContractionForm_apply]

/-- The double contraction of two derivations which are strictly triangular for a common weight `w`
of the variables, so that the partial derivatives of `D x_i` and `E x_i` by `x_j` are zero unless
the weight of `x_j` is less than that of `x_i`, is zero. -/
theorem doubleContraction_eq_zero_of_triangular {α : Type*} [LinearOrder α] (w : ι → α) {D E : 𝒟}
    (hD : ∀ i j, w i ≤ w j → pderiv j (D (X i)) = 0)
    (hE : ∀ i j, w i ≤ w j → pderiv j (E (X i)) = 0) : doubleContraction D E = 0 := by
  rw [doubleContraction_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rcases le_total (w i) (w j) with h | h
  · rw [hD i j h, zero_mul]
  · rw [hE j i h, mul_zero]

/-- The one-form of the double contraction of two derivations which are strictly triangular for a
common weight `w` of the variables is zero. -/
theorem doubleContractionForm_eq_zero_of_triangular {α : Type*} [LinearOrder α] (w : ι → α)
    {D E : 𝒟} (hD : ∀ i j, w i ≤ w j → pderiv j (D (X i)) = 0)
    (hE : ∀ i j, w i ≤ w j → pderiv j (E (X i)) = 0) : doubleContractionForm D E = 0 := by
  rw [doubleContractionForm_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rcases le_total (w i) (w j) with h | h
  · rw [hD i j h, map_zero, smul_zero]
  · rw [hE j i h, zero_smul]

/-- The double contraction is invariant under derivations up to contractions of its one-form. -/
theorem apply_doubleContraction (A D E : 𝒟) :
    A (doubleContraction D E) = doubleContraction ⁅A, D⁆ E + doubleContraction D ⁅A, E⁆ +
      E.liftKaehlerDifferential (doubleContractionForm A D) +
      D.liftKaehlerDifferential (doubleContractionForm A E) := by
  simp only [doubleContraction_apply, doubleContractionForm_apply, jacobianMatrix_lie,
    liftKaehlerDifferential_traceDerivForm, traceDerivForm_eq_trace_mul]
  have h : A (jacobianMatrix D * jacobianMatrix E).trace =
      ((jacobianMatrix D * jacobianMatrix E).map A).trace := by simp [Matrix.trace]
  rw [h, map_matrix_mul]
  simp only [add_mul, sub_mul, mul_add, mul_sub, Matrix.trace_add, Matrix.trace_sub]
  rw [Matrix.trace_mul_comm (jacobianMatrix E) ((jacobianMatrix A).map D),
    ← mul_assoc (jacobianMatrix D) (jacobianMatrix E),
    Matrix.trace_mul_cycle (jacobianMatrix D) (jacobianMatrix E), mul_assoc (jacobianMatrix D)]
  ring

local notation "𝓛[" D "]" => kaehlerLieDeriv D (D_apply_algebraMap_eq_zero D)

/-- **The cocycle identity** for the one-form of the double contraction. -/
theorem doubleContractionForm_cocycle (A D E : 𝒟) :
    𝓛[A] (doubleContractionForm D E) + doubleContractionForm A ⁅D, E⁆ =
      doubleContractionForm ⁅A, D⁆ E + doubleContractionForm D ⁅A, E⁆ +
        𝓛[D] (doubleContractionForm A E) - 𝓛[E] (doubleContractionForm A D) +
        KaehlerDifferential.D R _ (E.liftKaehlerDifferential (doubleContractionForm A D)) := by
  classical
  simp only [doubleContractionForm_apply, jacobianMatrix_lie,
    liftKaehlerDifferential_traceDerivForm, traceDerivForm_eq_trace_mul,
    kaehlerLieDeriv_traceDerivForm, ← traceDerivForm_one_left, traceDerivForm_mul_right, one_mul,
    mul_one, traceDerivForm_add_left, traceDerivForm_add_right, traceDerivForm_sub_left,
    traceDerivForm_sub_right]
  abel

end CommRing

end Derivation
