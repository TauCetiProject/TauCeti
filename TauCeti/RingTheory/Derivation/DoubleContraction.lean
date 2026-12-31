/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.RingTheory.Kaehler.LieDeriv
public import TauCeti.RingTheory.Kaehler.MvPolynomial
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
the one-forms `tr (dM · N)` of square matrices over any commutative algebra
(`KaehlerDifferential.traceDMul`).

## Main definitions

* `KaehlerDifferential.traceDMul`: the one-form `tr (dM · N)` of two square matrices.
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

/-! ### The one-form `tr (dM · N)` -/

namespace KaehlerDifferential

variable {R S n : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype n]

variable (R) in
/-- The one-form `tr (dM · N) = ∑ a b, N b a • d (M a b)` of two square matrices `M` and `N`. -/
def traceDMul : Matrix n n S →ₗ[R] Matrix n n S →ₗ[R] Ω[S⁄R] :=
  LinearMap.mk₂ R (fun M N ↦ ∑ a, ∑ b, N b a • D R S (M a b))
    (fun M M' N ↦ by simp [Finset.sum_add_distrib])
    (fun r M N ↦ by simp [Finset.smul_sum, smul_comm r])
    (fun M N N' ↦ by simp [Finset.sum_add_distrib, add_smul])
    (fun r M N ↦ by simp [Finset.smul_sum])

/-- The one-form `tr (dM · N)` in terms of the entries. -/
theorem traceDMul_apply (M N : Matrix n n S) :
    traceDMul R M N = ∑ a, ∑ b, N b a • D R S (M a b) := (rfl)

/-- The Leibniz rule `tr (dM · N) + tr (dN · M) = d tr (M N)`. -/
theorem traceDMul_add_swap (M N : Matrix n n S) :
    traceDMul R M N + traceDMul R N M = D R S (M * N).trace := by
  rw [traceDMul_apply, traceDMul_apply, Finset.sum_comm (f := fun a b ↦ M b a • D R S (N a b))]
  simp [Matrix.trace, Matrix.mul_apply, map_sum, Finset.sum_add_distrib, add_comm]

/-- The Leibniz rule in the first argument, with the factors rotated under the trace:
`tr (d(M N) · P) = tr (dM · N P) + tr (dN · P M)`. -/
theorem traceDMul_mul_left (M N P : Matrix n n S) :
    traceDMul R (M * N) P = traceDMul R M (N * P) + traceDMul R N (P * M) := by
  simp only [traceDMul_apply, Matrix.mul_apply, map_sum, Derivation.leibniz, smul_add,
    Finset.smul_sum, Finset.sum_smul, Finset.sum_add_distrib, smul_smul]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  · rw [Finset.sum_comm_cycle]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- The Lie derivative acts on `tr (dM · N)` through the entries of `M` and `N`. -/
theorem _root_.Derivation.kaehlerLieDeriv_traceDMul (δ : Derivation R S S) (M N : Matrix n n S) :
    δ.kaehlerLieDeriv δ.D_apply_algebraMap_eq_zero (traceDMul R M N) =
      traceDMul R (M.map δ) N + traceDMul R M (N.map δ) := by
  simp only [traceDMul_apply, map_sum, Derivation.kaehlerLieDeriv_smul,
    Derivation.kaehlerLieDeriv_D, Finset.sum_add_distrib, Matrix.map_apply]
  exact add_comm _ _

/-- The contraction of `tr (dM · N)` with a derivation `δ` is `tr (δ(M) N)`. -/
theorem _root_.Derivation.liftKaehlerDifferential_traceDMul (δ : Derivation R S S)
    (M N : Matrix n n S) :
    δ.liftKaehlerDifferential (traceDMul R M N) = (M.map δ * N).trace := by
  simp [traceDMul_apply, Matrix.trace, Matrix.mul_apply, mul_comm]

end KaehlerDifferential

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
  (KaehlerDifferential.traceDMul R).compl₁₂ jacobianMatrix jacobianMatrix

/-- The one-form of the double contraction in terms of the Jacobian matrices. -/
theorem doubleContractionForm_apply (D E : 𝒟) : doubleContractionForm D E =
    KaehlerDifferential.traceDMul R (jacobianMatrix D) (jacobianMatrix E) := (rfl)

/-- The one-form of the double contraction in terms of partial derivatives. -/
theorem doubleContractionForm_eq_sum (D E : 𝒟) : doubleContractionForm D E =
    ∑ a, ∑ b, pderiv a (E (X b)) • KaehlerDifferential.D R _ (pderiv b (D (X a))) := by
  simp [doubleContractionForm_apply, KaehlerDifferential.traceDMul_apply, jacobianMatrix_apply]

/-- The one-form of the double contraction is antisymmetric up to the differential of the double
contraction. -/
theorem doubleContractionForm_add_swap (D E : 𝒟) :
    doubleContractionForm D E + doubleContractionForm E D =
      KaehlerDifferential.D R _ (doubleContraction D E) :=
  KaehlerDifferential.traceDMul_add_swap _ _

/-- The double contraction is invariant under derivations up to contractions of its one-form. -/
theorem apply_doubleContraction (A D E : 𝒟) :
    A (doubleContraction D E) = doubleContraction ⁅A, D⁆ E + doubleContraction D ⁅A, E⁆ +
      E.liftKaehlerDifferential (doubleContractionForm A D) +
      D.liftKaehlerDifferential (doubleContractionForm A E) := by
  simp only [doubleContraction_apply, doubleContractionForm_apply, jacobianMatrix_lie,
    liftKaehlerDifferential_traceDMul]
  have h : A (jacobianMatrix D * jacobianMatrix E).trace =
      ((jacobianMatrix D * jacobianMatrix E).map A).trace := by simp [Matrix.trace]
  rw [h, map_matrix_mul]
  simp only [add_mul, sub_mul, mul_add, mul_sub, Matrix.trace_add, Matrix.trace_sub]
  rw [Matrix.trace_mul_comm (jacobianMatrix D) ((jacobianMatrix A).map E),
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
  simp only [doubleContractionForm_apply, jacobianMatrix_lie, liftKaehlerDifferential_traceDMul,
    kaehlerLieDeriv_traceDMul, ← KaehlerDifferential.traceDMul_add_swap, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply, KaehlerDifferential.traceDMul_mul_left]
  abel

end CommRing

end Derivation
