/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Invariants of forms

Let `SLₙ(K)` act on the forms of degree `d` in `n` variables by linear substitution, and hence on
polynomials in their coefficients. A form of degree `d` in `n` variables is recorded by its
coefficients, indexed by the exponents of degree `d` (`TauCeti.FormIndex n d`), and an invariant
is a polynomial `P` in these coefficients with `P(coefficients of φ(g x)) = P(coefficients of φ)`
for every form `φ` of degree `d` and every `g ∈ SLₙ(K)`, where `φ(g x)` is
`MvPolynomial.linearSubst g φ`.

The substitution by a matrix `g` acts on the coefficient polynomials through an algebra
endomorphism `TauCeti.formAction K n d g`; over an infinite domain a polynomial is an invariant
exactly when it is fixed by these endomorphisms (`TauCeti.mem_formInvariants_iff_formAction`).

## Main definitions

* `TauCeti.FormIndex n d`: the exponents of the monomials of degree `d` in `n` variables.
* `TauCeti.formCoeffs K n d φ`: the coefficient vector of `φ` in degree `d`.
* `TauCeti.formInvariants K n d`: the invariants of forms of degree `d` in `n` variables.
* `TauCeti.formAction K n d g`: the action of the substitution `x ↦ g x` on the polynomials in the
  coefficients.

## Main results

* `TauCeti.eval_formAction`: evaluating `formAction g P` at `c` evaluates `P` at the coefficients
  of the substituted form.
* `TauCeti.mem_formInvariants_iff_formAction`: invariants are the fixed points of the action.

## References

* B. Sturmfels, *Algorithms in Invariant Theory*, 2nd ed., Springer, 2008, Theorem 4.3.1, p. 155.
* P. J. Olver, *Classical Invariant Theory*, Cambridge University Press, 1999, Definition 2.41,
  p. 39.
* Adapted from B. Braams, `lean-POLY`, file `POLY/Invariants/FormInvariants.lean`
  (<https://github.com/bjbraams/lean-POLY>).
-/

public section

open MvPolynomial

namespace TauCeti

/-- The exponents of the monomials of degree `d` in `n` variables, which index the coefficients
of a form of degree `d`. -/
abbrev FormIndex (n d : ℕ) : Type := {e : Fin n →₀ ℕ // e.degree = d}

section CommSemiring

variable (K : Type*) [CommSemiring K] (n d : ℕ)

/-- The coefficient vector of a polynomial at the monomials of degree `d`. -/
def formCoeffs (φ : MvPolynomial (Fin n) K) : FormIndex n d → K :=
  fun e ↦ φ.coeff e.val

/-- The coefficient vector of a polynomial at an exponent of degree `d` is its coefficient. -/
@[simp]
theorem formCoeffs_apply (φ : MvPolynomial (Fin n) K) (e : FormIndex n d) :
    formCoeffs K n d φ e = φ.coeff e.val :=
  (rfl)

/-- The action of the substitution `x ↦ g x` on the polynomials in the coefficients of a form of
degree `d`: the coefficient `aₑ` goes to the coefficient of `xᵉ` in `φ(g x)`, for the generic
form `φ = ∑ₑ aₑ xᵉ`. -/
noncomputable def formAction (g : Matrix (Fin n) (Fin n) K) :
    MvPolynomial (FormIndex n d) K →ₐ[K] MvPolynomial (FormIndex n d) K :=
  let b := homogeneousMonomialBasis (σ := Fin n) (R := K) d
  linearSubst (LinearMap.toMatrix b b (linearSubstRep (Fin n) K d (MulOpposite.op g)))

variable {K n d}

/-- The action of a substitution on a coefficient variable. -/
@[simp]
theorem formAction_X (g : Matrix (Fin n) (Fin n) K) (e' : FormIndex n d) :
    formAction K n d g (X e') = ∑ e, C ((linearSubst g (monomial e.val 1)).coeff e'.val) * X e := by
  simp [formAction, linearSubst_X, LinearMap.toMatrix_apply]

/-- The identity substitution fixes the coefficient ring. -/
@[simp]
theorem formAction_one :
    formAction K n d 1 = AlgHom.id K _ := by
  simp [formAction]

/-- Substitution on coefficients composes in the order of matrix multiplication. -/
theorem formAction_mul (g h : Matrix (Fin n) (Fin n) K) :
    formAction K n d (g * h) = (formAction K n d g).comp (formAction K n d h) := by
  simp only [formAction, MulOpposite.op_mul, map_mul, LinearMap.toMatrix_mul, linearSubst_mul]

/-- Evaluating `formAction g P` at a coefficient vector `c` evaluates `P` at the coefficients of
the substituted form. -/
theorem eval_formAction (g : Matrix (Fin n) (Fin n) K) (c : FormIndex n d → K)
    (P : MvPolynomial (FormIndex n d) K) :
    eval c (formAction K n d g P) =
      eval (formCoeffs K n d (linearSubst g ((homogeneousMonomialBasis d).equivFun.symm c))) P := by
  simp only [formAction, eval_linearSubst, LinearMap.toMatrix_mulVec_eq_repr,
    ← Module.Basis.equivFun_symm_apply]
  refine congrArg (fun v ↦ eval v P) (funext fun e ↦ ?_)
  simp [formCoeffs]

end CommSemiring

section CommRing

variable (K : Type*) [CommRing K] (n d : ℕ)

/-- The algebra of invariants of forms of degree `d` in `n` variables: the polynomials `P` in the
coefficients with `P(coefficients of φ(g x)) = P(coefficients of φ)` for every form `φ` of degree
`d` and every `g ∈ SLₙ(K)`, where `φ(g x)` is `MvPolynomial.linearSubst g φ`. -/
def formInvariants : Subalgebra K (MvPolynomial (FormIndex n d) K) where
  carrier := {P | ∀ φ ∈ homogeneousSubmodule (Fin n) K d,
    ∀ g : Matrix.SpecialLinearGroup (Fin n) K,
      eval (formCoeffs K n d (linearSubst (g : Matrix (Fin n) (Fin n) K) φ)) P =
        eval (formCoeffs K n d φ) P}
  mul_mem' hP hQ φ hφ g := by simp only [eval_mul, hP φ hφ g, hQ φ hφ g]
  add_mem' hP hQ φ hφ g := by simp only [eval_add, hP φ hφ g, hQ φ hφ g]
  algebraMap_mem' r φ _ g := by simp only [algebraMap_eq, eval_C]

variable {K n d}

/-- Membership in the algebra of invariants of forms. -/
theorem mem_formInvariants {P : MvPolynomial (FormIndex n d) K} :
    P ∈ formInvariants K n d ↔ ∀ φ ∈ homogeneousSubmodule (Fin n) K d,
      ∀ g : Matrix.SpecialLinearGroup (Fin n) K,
        eval (formCoeffs K n d (linearSubst (g : Matrix (Fin n) (Fin n) K) φ)) P =
          eval (formCoeffs K n d φ) P :=
  Iff.rfl

variable [IsDomain K] [Infinite K]

/-- **Invariants as fixed points.** Over an infinite domain, a polynomial in the coefficients is
an invariant exactly when it is fixed by the action of every matrix of determinant one. -/
theorem mem_formInvariants_iff_formAction {P : MvPolynomial (FormIndex n d) K} :
    P ∈ formInvariants K n d ↔
      ∀ g : Matrix.SpecialLinearGroup (Fin n) K, formAction K n d g P = P := by
  rw [mem_formInvariants]
  let b := (homogeneousMonomialBasis (σ := Fin n) (R := K) d).equivFun
  have hc (p : homogeneousSubmodule (Fin n) K d) : formCoeffs K n d p = b p := by
    funext e
    simp [b, Module.Basis.equivFun_apply]
  refine ⟨fun h g ↦ MvPolynomial.funext fun c ↦ ?_, fun h φ hφ g ↦ ?_⟩
  · rw [eval_formAction, h _ (b.symm c).property, hc, b.apply_symm_apply]
  · have he := eval_formAction (g : Matrix (Fin n) (Fin n) K) (b ⟨φ, hφ⟩) P
    rw [h g, b.symm_apply_apply, ← hc] at he
    exact he.symm

end CommRing

end TauCeti
