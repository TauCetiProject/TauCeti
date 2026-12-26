/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import TauCeti.RingTheory.Grassmannian.Chart.Basic

/-!
# Polynomial coordinates on the charts of the Grassmannian

Let `b` be a basis of an `R`-module `M`, indexed by `ι ⊕ Fin k`. The points of the chart of
`G(k, M)` at the last `k` vectors of `b` are the `ι × k` matrices
(`Module.Grassmannian.chartBasisEquiv`). Hence the coordinate ring of this chart is the polynomial
ring in the entries of such a matrix. The index type `ι` may be infinite.

## Main definitions

* `Module.Grassmannian.ChartAlgebra.equivMvPolynomial b`: the isomorphism of `R`-algebras from the
  coordinate ring of the chart to `MvPolynomial (ι × Fin k) R`.

## Main results

* `Module.Grassmannian.ChartAlgebra.equivMvPolynomial_universalLinearMap_inl`: the isomorphism sends
  the entries of the universal matrix to the variables.
* `Module.Grassmannian.chartHomEquiv_aeval_comp_equivMvPolynomial`: evaluation of polynomials at a
  matrix `Φ` classifies the point of the chart with matrix `Φ`.

## References

* N. Nitsure, *Construction of Hilbert and Quot schemes* (2005),
  [arXiv:math/0504590](https://arxiv.org/abs/math/0504590), §1, "Construction by gluing together
  affine patches", p. 8, over `ℤ`.
-/

public section

universe u v w

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}
  {ι : Type*} (b : Basis (ι ⊕ Fin k) R M)

namespace ChartAlgebra

/-- **The coordinate ring of a basis chart is a polynomial ring.** For a basis `b` of `M` indexed by
`ι ⊕ Fin k`, the coordinate ring of the chart at the vectors `b (inr j)` is the polynomial ring with
one variable for each entry of an `ι × k` matrix. The variable `(i, j)` corresponds to the `j`-th
coordinate of the universal linear map at `b (inl i)`. -/
noncomputable def equivMvPolynomial :
    ChartAlgebra R (fun j ↦ b (Sum.inr j)) ≃ₐ[R] MvPolynomial (ι × Fin k) R :=
  AlgEquiv.ofAlgHom
    ((homEquiv R _).symm ((b.constrSumInrEquiv fun j ↦ Pi.single j 1).symm
      fun i j ↦ MvPolynomial.X (i, j)))
    (MvPolynomial.aeval fun p ↦ universalLinearMap R _ (b (Sum.inl p.1)) p.2)
    (MvPolynomial.algHom_ext fun p ↦ by simp)
    ((homEquiv R _).injective <| Subtype.ext <| b.ext fun i ↦ by
      rcases i with i | j
      · ext j
        simp
      · exact ((homEquiv R _ _).property j).trans ((homEquiv R _ _).property j).symm)

/-- The isomorphism with the polynomial ring sends the `(i, j)` entry of the universal matrix to the
variable `(i, j)`. -/
@[simp]
theorem equivMvPolynomial_universalLinearMap_inl (i : ι) (j : Fin k) :
    equivMvPolynomial b (universalLinearMap R _ (b (Sum.inl i)) j) = MvPolynomial.X (i, j) := by
  simp [equivMvPolynomial]

/-- The inverse isomorphism sends each variable to the corresponding entry of the universal
matrix. -/
@[simp]
theorem equivMvPolynomial_symm_X (p : ι × Fin k) :
    (equivMvPolynomial b).symm (MvPolynomial.X p) =
      universalLinearMap R _ (b (Sum.inl p.1)) p.2 := by
  simp [equivMvPolynomial]

end ChartAlgebra

/-- The point of the chart with matrix `Φ` is classified by the evaluation of polynomials at the
entries of `Φ`. -/
theorem chartHomEquiv_aeval_comp_equivMvPolynomial {A : Type w} [CommRing A] [Algebra R A]
    (Φ : Matrix ι (Fin k) A) :
    chartHomEquiv R _ A ((MvPolynomial.aeval fun p ↦ Φ p.1 p.2).comp
      (ChartAlgebra.equivMvPolynomial b).toAlgHom) = (chartBasisEquiv b A).symm Φ := by
  rw [Equiv.eq_symm_apply]
  ext i j
  simp

end Module.Grassmannian
