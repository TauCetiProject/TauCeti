/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Norm.Basic
public import TauCeti.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# The norm form of a finite free algebra

Let `K` be a commutative ring and `L` a `K`-algebra, not necessarily commutative, with a basis `b`
indexed by `Fin n`. The norm form is the determinant of the matrix of left multiplication by the
generic element `∑ Xᵢ bᵢ`, a polynomial in `n` variables over `K`. It is homogeneous of degree `n`
and evaluates at `x` to the norm of `∑ xᵢ bᵢ`. If `L` has no zero divisors, the norm of a nonzero
element is nonzero, so the only zero of the norm form is `0`.

The norm form is Tau Ceti's determinant polynomial `LinearMap.detPoly` of left multiplication
(`MvPolynomial.normForm_eq_detPoly`), and its evaluation and homogeneity are derived from that API.

## Main definitions

* `MvPolynomial.normForm b`: the norm form of a basis `b` of `L/K`.

## Main results

* `MvPolynomial.normForm_eq_detPoly`: the norm form is the determinant polynomial of left
  multiplication `Algebra.lmul K L`.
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

/-- The norm form is the determinant polynomial `LinearMap.detPoly` of left multiplication. -/
theorem normForm_eq_detPoly [Module.Free K L] [Module.Finite K L]
    (b : Module.Basis (Fin n) K L) :
    normForm b = LinearMap.detPoly (Algebra.lmul K L).toLinearMap b := by
  rw [LinearMap.detPoly_eq_det_sum_X_smul,
    ← LinearMap.det_toMatrix (Algebra.TensorProduct.basis (MvPolynomial (Fin n) K) b), normForm_def]
  congr 1
  ext j k
  simp only [Matrix.of_apply, map_sum, LinearEquiv.map_smul, LinearMap.toMatrix_baseChange,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, algebraMap_eq,
    Algebra.leftMulMatrix_apply, AlgHom.toLinearMap_apply, mul_comm]

/-- The norm form evaluates to the norm of `∑ xᵢ bᵢ`. -/
@[simp]
theorem eval_normForm (b : Module.Basis (Fin n) K L) (x : Fin n → K) :
    eval x (normForm b) = Algebra.norm K (∑ i, x i • b i) := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  rw [normForm_eq_detPoly, LinearMap.eval_detPoly_eq_det, Module.Basis.equivFun_symm_apply,
    Algebra.norm_apply, AlgHom.toLinearMap_apply]

/-- The norm form is homogeneous of degree `n`. -/
theorem isHomogeneous_normForm (b : Module.Basis (Fin n) K L) :
    (normForm b).IsHomogeneous n := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · rw [Subsingleton.elim (normForm b) 0]
    exact isHomogeneous_zero _ _ _
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have h := LinearMap.isHomogeneous_detPoly (Algebra.lmul K L).toLinearMap b
  rwa [← normForm_eq_detPoly, Module.finrank_eq_card_basis b, Fintype.card_fin] at h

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
