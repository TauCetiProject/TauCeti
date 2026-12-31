/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.RingTheory.DifferentialPolynomial.LambdaBracket.Heisenberg
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Basis.Bilinear

/-!
# The affine λ-bracket

Let `L` be a Lie algebra over a commutative ring `k` with a basis `b` indexed by `ι`, and let `κ` be
a bilinear form on `L`. An element `x` of `L` defines a linear differential polynomial `J_x` in the
indeterminates `yᵢ = J_(b i)`. The *affine λ-bracket* is the λ-bracket with

`{J_x λ J_y} = J_[x,y] + κ(x, y) λ`.

If `κ` is invariant and symmetric, then this λ-bracket computes the affine Poisson bracket on the
functions on tuples of Laurent series; see `TauCeti.CurrentAlgebra.isModeBracket_affinePoisson`.

## Main definitions

* `TauCeti.DifferentialPolynomial.currentPolynomial b`: the linear map `x ↦ J_x`.
* `TauCeti.DifferentialPolynomial.affineMatrix b κ`: the matrix of the affine λ-bracket.

## Main results

* `TauCeti.DifferentialPolynomial.lambdaBracket_affineMatrix_currentPolynomial`: the formula for the
  bracket of `J_x` and `J_y`.
* `TauCeti.DifferentialPolynomial.formalAdjoint_affineMatrix`: for a symmetric form `κ` the matrix
  is skew-adjoint. Hence the λ-bracket is skew-symmetric, by
  `TauCeti.DifferentialPolynomial.formalAdjoint_lambdaBracket`.
* `TauCeti.DifferentialPolynomial.affineMatrix_of_isLieAbelian`: for an abelian Lie algebra the
  affine λ-bracket is a Heisenberg λ-bracket.

## References

* A. Barakat, A. De Sole and V. G. Kac, *Poisson vertex algebras in the theory of Hamiltonian
  equations*, Jpn. J. Math. **4** (2009), 141–252.
-/

public section

noncomputable section

open Module MvPolynomial

namespace TauCeti.DifferentialPolynomial

open Derivation.OperatorRing

-- The commutator bracket on endomorphisms, for the adjoint representation `LieAlgebra.ad`.
attribute [local instance 100] LieRing.ofAssociativeRing

section CurrentPolynomial

variable {ι k L : Type*} [CommSemiring k] [AddCommMonoid L] [Module k L] (b : Basis ι k L)

/-- **The linear differential polynomial `J_x` of a vector `x`**: the linear map with
`J_(b i) = yᵢ`. -/
def currentPolynomial : L →ₗ[k] DifferentialPolynomial k ι :=
  b.constr k fun i ↦ X (i, 0)

/-- The differential polynomials of the basis vectors are the indeterminates. -/
@[simp]
theorem currentPolynomial_basis (i : ι) : currentPolynomial b (b i) = X (i, 0) :=
  b.constr_basis k _ i

end CurrentPolynomial

variable {ι k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] (b : Basis ι k L)
  (κ : LinearMap.BilinForm k L)

/-- **The matrix of the affine λ-bracket** `{yᵢ_λ yⱼ} = J_[b i, b j] + κ(b i, b j) λ`. The bracket
itself is `lambdaBracket (affineMatrix b κ)`. -/
def affineMatrix : Matrix ι ι (deriv k ι).OperatorRing :=
  .of fun i j ↦ OreExtension.C (currentPolynomial b ⁅b i, b j⁆) + κ (b i) (b j) • OreExtension.X

/-- The entries of the matrix of the affine λ-bracket. -/
@[simp]
theorem affineMatrix_apply (i j : ι) : affineMatrix b κ i j =
    OreExtension.C (currentPolynomial b ⁅b i, b j⁆) + κ (b i) (b j) • OreExtension.X :=
  (rfl)

/-- For an abelian Lie algebra the affine λ-bracket is the Heisenberg λ-bracket of the matrix of
the form `κ`. -/
theorem affineMatrix_of_isLieAbelian [IsLieAbelian L] :
    affineMatrix b κ = heisenbergMatrix (.of fun i j ↦ κ (b i) (b j)) := by
  ext i j : 2
  simp [trivial_lie_zero]

/-- **The affine λ-bracket** of linear differential polynomials:
`{J_x λ J_y} = J_[x,y] + κ(x, y) λ`. -/
@[simp]
theorem lambdaBracket_affineMatrix_currentPolynomial (x y : L) :
    lambdaBracket (affineMatrix b κ) (currentPolynomial b x) (currentPolynomial b y) =
      OreExtension.C (currentPolynomial b ⁅x, y⁆) + κ x y • OreExtension.X := by
  let β : L →ₗ[k] L →ₗ[k] (deriv k ι).OperatorRing := .mk₂ k
    (fun x y ↦ lambdaBracket (affineMatrix b κ) (currentPolynomial b x) (currentPolynomial b y))
    (by simp) (by simp) (by simp) (by simp)
  let γ : L →ₗ[k] L →ₗ[k] (deriv k ι).OperatorRing :=
    (LieAlgebra.ad k L).toLinearMap.compr₂ (OreExtension.C ∘ₗ currentPolynomial b) +
      κ.compr₂ (.toSpanSingleton k _ OreExtension.X)
  have h : β = γ := LinearMap.ext_basis b b fun i j ↦ by simp [β, γ]
  simpa [β, γ] using LinearMap.congr_fun₂ h x y

variable {κ}

/-- The matrix of the affine λ-bracket of a symmetric form is skew-adjoint. -/
theorem formalAdjoint_affineMatrix (hκs : κ.IsSymm) (i j : ι) :
    formalAdjoint (affineMatrix b κ i j) = -affineMatrix b κ j i := by
  rw [affineMatrix_apply, affineMatrix_apply, ← lie_skew (b i) (b j), map_neg, hκs.eq (b i) (b j)]
  simp [add_comm]

end TauCeti.DifferentialPolynomial
