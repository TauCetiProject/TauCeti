/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Norm.Basic
import Mathlib.Algebra.Ring.Hom.InjSurj
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Homogeneous.Basic

/-!
# The norm form of a finite free algebra

Let `K` be a commutative ring and `L` a `K`-algebra, not necessarily commutative, with a basis `b`
indexed by `Fin n`. The norm form is the determinant of the matrix of left multiplication by the
generic element `∑ Xᵢ bᵢ`, a polynomial in `n` variables over `K`. It is homogeneous of degree `n`
and evaluates at `x` to the norm of `∑ xᵢ bᵢ`. If `L` has no zero divisors, the norm of a nonzero
element is nonzero, so the only zero of the norm form is `0`.

## Main definitions

* `MvPolynomial.normForm b`: the norm form of a basis `b` of `L/K`.

## Main results

* `MvPolynomial.eval_normForm`: the norm form evaluates to the norm of `∑ xᵢ bᵢ`.
* `MvPolynomial.isHomogeneous_normForm`: the norm form is homogeneous of degree `n`.
* `MvPolynomial.eval_normForm_eq_zero_iff`: if `L` is a domain, the only zero of the norm form
  is `0`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1997,
  Example 6.7, pp. 272–273, for extensions of finite fields.
* The definitions and proofs are adapted from B. Braams, `lean-POLY`, file
  `POLY/FiniteField/ChevalleyWarning.lean`, <https://github.com/bjbraams/lean-POLY>.
-/

public section

namespace MvPolynomial

variable {K L : Type*} [CommRing K] [Ring L] [Algebra K L] {n : ℕ}

/-- The **norm form** of a basis `b` of `L/K`: the determinant of the matrix of left multiplication
by the generic element `∑ Xᵢ bᵢ`, a polynomial in `n` variables over `K`. -/
noncomputable def normForm (b : Module.Basis (Fin n) K L) : MvPolynomial (Fin n) K :=
  (Matrix.of fun j k ↦ ∑ i, C (Algebra.leftMulMatrix b (b i) j k) * X i).det

/-- The norm form is the determinant of the matrix of left multiplication by `∑ Xᵢ bᵢ`. -/
theorem normForm_def (b : Module.Basis (Fin n) K L) :
    normForm b = (Matrix.of fun j k ↦ ∑ i, C (Algebra.leftMulMatrix b (b i) j k) * X i).det :=
  (rfl)

/-- The norm form evaluates to the norm of `∑ xᵢ bᵢ`. -/
@[simp]
theorem eval_normForm (b : Module.Basis (Fin n) K L) (x : Fin n → K) :
    eval x (normForm b) = Algebra.norm K (∑ i, x i • b i) := by
  rw [normForm_def, RingHom.map_det, Algebra.norm_apply, ← LinearMap.det_toMatrix b]
  congr 1
  ext j k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
    eval_C, eval_X, Algebra.leftMulMatrix_apply]
  simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- The norm form is homogeneous of degree `n`. -/
theorem isHomogeneous_normForm (b : Module.Basis (Fin n) K L) :
    (normForm b).IsHomogeneous n := by
  rw [normForm_def]
  have h := Matrix.isHomogeneous_det (k := 1)
    (Matrix.of fun j k ↦ ∑ i, C (Algebra.leftMulMatrix b (b i) j k) * X i) fun j k ↦ by
      rw [Matrix.of_apply]
      exact IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X _ _
  rwa [Fintype.card_fin, mul_one] at h

/-- The only zero of the norm form of a domain `L` is `0`: the norm of a nonzero element is
nonzero, and `∑ xᵢ bᵢ = 0` only for `x = 0`. It is a `simp↓` lemma, to apply before
`MvPolynomial.eval_normForm` rewrites the left-hand side. -/
@[simp↓]
theorem eval_normForm_eq_zero_iff [IsDomain L] (b : Module.Basis (Fin n) K L) (x : Fin n → K) :
    eval x (normForm b) = 0 ↔ x = 0 := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  -- `K` embeds in the nontrivial free algebra `L`, so it is a domain
  have := Function.Injective.isDomain (algebraMap K L) (FaithfulSMul.algebraMap_injective K L)
  rw [eval_normForm, Algebra.norm_eq_zero_iff]
  refine ⟨fun h ↦ funext (Fintype.linearIndependent_iff.mp b.linearIndependent x h), ?_⟩
  rintro rfl
  simp

end MvPolynomial
