/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.Ring.LaurentQInteger
public import TauCeti.RingTheory.QCalculus.Framing.Logarithmic

/-!
# The framed q-de Rham complex of the Laurent polynomial ring

On the algebraic one-dimensional torus, the automorphism scaling the coordinate by
`q` acts diagonally on signed powers. Its logarithmic difference quotient has
eigenvalues the Laurent q-integers and satisfies the twisted Leibniz rule, including
at `q = 1`. When `q - 1` acts injectively, these operators realize the q-framing.
-/

public section

open TauCeti TauCeti.QCrys
open scoped LaurentPolynomial

namespace LaurentPolynomial

variable {R : Type*} [CommRing R] (q : Rˣ)

private noncomputable def diagonal (a : ℤ → R) : Module.End R R[T;T⁻¹] :=
  Finsupp.lift R[T;T⁻¹] R ℤ (fun i ↦ a i • T i) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

private lemma diagonal_T (a : ℤ → R) (n : ℤ) :
    diagonal a (T n) = a n • T n := by
  change Finsupp.lift R[T;T⁻¹] R ℤ (fun i ↦ a i • T i) (Finsupp.single n 1) = _
  simp

private lemma diagonal_mul (a : ℤ → R) (ha : ∀ i j, a (i + j) = a i * a j)
    (x y : R[T;T⁻¹]) : diagonal a (x * y) = diagonal a x * diagonal a y := by
  induction x using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [add_mul, map_add, map_add, hp, hr, add_mul]
  | C_mul_T i b =>
    induction y using LaurentPolynomial.induction_on' with
    | add p r hp hr => rw [mul_add, map_add, map_add, hp, hr, mul_add]
    | C_mul_T j c =>
      simp only [← smul_eq_C_mul, smul_mul_smul_comm, ← T_add, map_smul, diagonal_T, ha]

private lemma diagonal_inverse (x : R[T;T⁻¹]) :
    diagonal (fun i ↦ ↑(q⁻¹ ^ i)) (diagonal (fun i ↦ ↑(q ^ i)) x) = x := by
  induction x using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, hp, hr]
  | C_mul_T i b =>
    rw [← smul_eq_C_mul, map_smul, diagonal_T, map_smul, map_smul, diagonal_T,
      ← mul_smul (↑(q ^ i) : R), ← Units.val_mul, ← mul_zpow, mul_inv_cancel, one_zpow,
      Units.val_one, one_smul]

private def equivOfInverse {A : Type*} [CommRing A] [Algebra R A] (f g : Module.End R A)
    (hf : ∀ x, g (f x) = x) (hg : ∀ x, f (g x) = x)
    (hm : ∀ x y, f (x * y) = f x * f y) : A ≃ₐ[R] A :=
  AlgEquiv.ofLinearEquiv { f with invFun := g, left_inv := hf, right_inv := hg } hm

/-- The algebra automorphism substituting `q T` for the Laurent variable. -/
noncomputable def qDilation : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹] :=
  equivOfInverse (diagonal (fun i ↦ ↑(q ^ i))) (diagonal (fun i ↦ ↑(q⁻¹ ^ i)))
    (diagonal_inverse q) (by simpa only [inv_inv] using diagonal_inverse q⁻¹)
    (diagonal_mul _ (fun i j ↦ by rw [zpow_add, Units.val_mul]))

@[simp]
lemma qDilation_T (n : ℤ) : qDilation q (T n) = (↑(q ^ n) : R) • T n :=
  diagonal_T _ n

/-- The logarithmic q-differential in the basis `dlog_q T`. -/
noncomputable def qLogDerivative : Module.End R R[T;T⁻¹] :=
  diagonal (laurentQInteger q)

@[simp]
lemma qLogDerivative_T (n : ℤ) : qLogDerivative q (T n) = laurentQInteger q n • T n :=
  diagonal_T _ n

lemma sub_one_smul_qLogDerivative (x : R[T;T⁻¹]) :
    ((q : R) - 1) • qLogDerivative q x = qDilation q x - x := by
  induction x using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [map_add, smul_add, hp, hr, map_add, add_sub_add_comm]
  | C_mul_T n a =>
    rw [← smul_eq_C_mul, map_smul, map_smul, smul_comm, qLogDerivative_T,
      qDilation_T, ← mul_smul ((q : R) - 1), sub_one_mul_laurentQInteger, sub_smul,
      one_smul, smul_sub]

/-- The skew Leibniz identity valid without cancellation of `q - 1`. -/
lemma qLogDerivative_mul (x y : R[T;T⁻¹]) :
    qLogDerivative q (x * y) = qLogDerivative q x * y + qDilation q x * qLogDerivative q y := by
  induction x using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [add_mul, map_add, hp, hr, map_add, map_add, add_mul, add_mul,
      add_add_add_comm]
  | C_mul_T i b =>
    induction y using LaurentPolynomial.induction_on' with
    | add p r hp hr => rw [mul_add, map_add, hp, hr, map_add, mul_add, mul_add, add_add_add_comm]
    | C_mul_T j c =>
      simp only [← smul_eq_C_mul, smul_mul_smul_comm, ← T_add, map_smul, qLogDerivative_T,
        qDilation_T, laurentQInteger_add, add_smul, smul_add]
      rw [smul_mul_assoc, ← T_add]

lemma isSMulRegular_laurent {r : R} (hr : IsSMulRegular R r) : IsSMulRegular R[T;T⁻¹] r := by
  intro x y h
  ext n
  apply hr
  exact DFunLike.congr_fun (congrArg AddMonoidAlgebra.coeff h) n

/-- The Laurent variable gives the framing of the algebraic torus. -/
noncomputable def qFraming (hq : IsSMulRegular R ((q : R) - 1)) :
    QFraming Unit R[T;T⁻¹] (q : R) where
  coord _ := T 1
  gamma _ := qDilation q
  gamma_comm _ _ _ := rfl
  gamma_coord_self _ := by rw [qDilation_T, zpow_one]
  gamma_coord_of_ne h := (h (Subsingleton.elim _ _)).elim
  smul_coord_mem_nonZeroDivisors _ := by
    rw [← isRegular_iff_mem_nonZeroDivisors, Commute.isRegular_iff (fun b ↦ mul_comm _ b)]
    intro x y h
    beta_reduce at h
    rw [smul_mul_assoc, smul_mul_assoc] at h
    exact (isUnit_T 1).mul_left_cancel (isSMulRegular_laurent hq h)
  smul_coord_dvd _ x := by
    refine ⟨T (-1) * qLogDerivative q x, ?_⟩
    rw [smul_mul_assoc, ← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul,
      sub_one_smul_qLogDerivative]

lemma qFraming_logQDeriv (hq : IsSMulRegular R ((q : R) - 1)) :
    (qFraming q hq).logQDeriv () = qLogDerivative q := by
  refine LinearMap.ext fun x ↦ ?_
  apply isSMulRegular_laurent hq
  beta_reduce
  rw [QFraming.sub_one_smul_logQDeriv, sub_one_smul_qLogDerivative]
  rfl

@[simp]
lemma qFraming_gamma (hq : IsSMulRegular R ((q : R) - 1)) :
    (qFraming q hq).gamma () = qDilation q := (rfl)

@[simp]
lemma qFraming_coord (hq : IsSMulRegular R ((q : R) - 1)) :
    (qFraming q hq).coord () = T 1 := (rfl)

/-- On the algebraic torus, décalage of the difference complex identifies with the
Koszul complex of the Laurent q-derivative, with the signed monomial formula above. -/
noncomputable def principalDecalageQDilationIso (hq : IsSMulRegular R ((q : R) - 1)) :
    (koszulCochainComplex (fun _ : Unit ↦ (qDilation q).toLinearMap - 1)
      (fun _ _ _ ↦ Commute.refl _)).principalDecalage ((q : R) - 1)
        (isSMulRegular_koszulCochainComplex_X _ _ (isSMulRegular_laurent hq)) ≅
    koszulCochainComplex (fun _ : Unit ↦ qLogDerivative q) (fun _ _ _ ↦ Commute.refl _) :=
  principalDecalageKoszulCochainComplexIso (isSMulRegular_laurent hq) _ _
    (fun _ ↦ LinearMap.ext fun x ↦ (sub_one_smul_qLogDerivative q x).symm) _

end LaurentPolynomial
