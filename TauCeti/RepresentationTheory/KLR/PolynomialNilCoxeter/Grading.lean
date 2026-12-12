/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.PolynomialNilCoxeter.Basic
public import TauCeti.GroupTheory.Coxeter.NilCoxeter.Grading
public import TauCeti.Algebra.DirectSum.RestrictScalars

/-!
# Crossing degrees in the polynomial–nilCoxeter model

The polynomial–nilCoxeter algebra is graded by permutation length: polynomial families
have degree zero, and `f e(i) T_w` has degree `length w`. This is the grading that
corresponds to crossing number in the associated graded of a quiver Hecke algebra.
It is independent of the dot degrees and of all KLR parameters.

The construction specializes the length grading of a skew nilCoxeter algebra, then
restricts scalars from polynomial families to the coefficient semiring. In particular
it does not require that the polynomial families be central. It also works with
infinitely many colours, where polynomial families form a product.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR

open MvPolynomial

variable (R I : Type*) [CommSemiring R] (n : ℕ)

/-- The degree-`d` part of the polynomial–nilCoxeter algebra for crossing number.
All polynomial coefficients have degree zero. -/
def polynomialNilCoxeterLengthPiece (d : ℕ) :
    Submodule R (polynomialNilCoxeterAlgebra R I n) :=
  Submodule.restrictScalars R
    ((permCoxeterSystem n).skewNilCoxeterLengthPiece (sequencePolynomialAction R I n) d)

/-- An element has crossing degree `d` precisely when its nonzero permutation
coordinates all have Coxeter length `d`. -/
@[simp]
theorem mem_polynomialNilCoxeterLengthPiece_iff (d : ℕ)
    (x : polynomialNilCoxeterAlgebra R I n) :
    x ∈ polynomialNilCoxeterLengthPiece R I n d ↔
      ∀ w, ((permCoxeterSystem n).skewNilCoxeterBasis
        (sequencePolynomialAction R I n)).repr x w ≠ 0 → (permCoxeterSystem n).length w = d := by
  rw [polynomialNilCoxeterLengthPiece, Submodule.restrictScalars_mem]
  exact (permCoxeterSystem n).mem_skewNilCoxeterLengthPiece_iff _ d x

/-- The crossing-degree pieces form an internal direct sum over the coefficient semiring. -/
theorem isInternal_polynomialNilCoxeterLengthPiece :
    DirectSum.IsInternal (polynomialNilCoxeterLengthPiece R I n) :=
  ((permCoxeterSystem n).isInternal_skewNilCoxeterLengthPiece
    (sequencePolynomialAction R I n)).restrictScalars

instance : SetLike.GradedMonoid (polynomialNilCoxeterLengthPiece R I n) where
  one_mem := by
    rw [polynomialNilCoxeterLengthPiece, Submodule.restrictScalars_mem]
    exact SetLike.one_mem_graded
      ((permCoxeterSystem n).skewNilCoxeterLengthPiece (sequencePolynomialAction R I n))
  mul_mem {_ _} _ _ hx hy := by
    rw [polynomialNilCoxeterLengthPiece, Submodule.restrictScalars_mem] at hx hy ⊢
    exact SetLike.mul_mem_graded hx hy

/-- The polynomial–nilCoxeter model is graded by crossing number as an `R`-algebra. -/
instance : GradedAlgebra (polynomialNilCoxeterLengthPiece R I n) :=
  { (isInternal_polynomialNilCoxeterLengthPiece R I n).chooseDecomposition with }

/-- A polynomial on one colour summand followed by `T_w` has crossing degree `length w`. -/
theorem polynomialNilCoxeterTerm_mem_lengthPiece (i : Fin n → I)
    (w : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) R) :
    polynomialNilCoxeterTerm R I n i w p ∈
      polynomialNilCoxeterLengthPiece R I n ((permCoxeterSystem n).length w) := by
  classical
  rw [polynomialNilCoxeterLengthPiece, Submodule.restrictScalars_mem,
    polynomialNilCoxeterTerm_apply]
  exact Submodule.smul_mem _ _ ((permCoxeterSystem n).skewNilCoxeterT_mem_lengthPiece
    (sequencePolynomialAction R I n) w)

/-- The monomial–permutation basis is homogeneous for crossing degree. -/
theorem polynomialNilCoxeterBasis_mem_lengthPiece [Finite I]
    (b : (Σ _ : Fin n → I, Fin n →₀ ℕ) × Equiv.Perm (Fin n)) :
    polynomialNilCoxeterBasis R I n b ∈
      polynomialNilCoxeterLengthPiece R I n ((permCoxeterSystem n).length b.2) := by
  obtain ⟨⟨i, a⟩, w⟩ := b
  rw [polynomialNilCoxeterBasis_apply]
  exact polynomialNilCoxeterTerm_mem_lengthPiece R I n i w _

/-- Homogeneous projection keeps exactly the monomial–permutation coordinates whose
permutation has the chosen crossing degree. -/
@[simp]
theorem polynomialNilCoxeterBasis_repr_decompose [Finite I]
    (x : polynomialNilCoxeterAlgebra R I n) (d : ℕ)
    (b : (Σ _ : Fin n → I, Fin n →₀ ℕ) × Equiv.Perm (Fin n)) :
    (polynomialNilCoxeterBasis R I n).repr
        (DirectSum.decompose (polynomialNilCoxeterLengthPiece R I n) x d) b =
      if (permCoxeterSystem n).length b.2 = d then
        (polynomialNilCoxeterBasis R I n).repr x b else 0 :=
  (polynomialNilCoxeterBasis R I n).repr_decompose_apply
    (polynomialNilCoxeterBasis_mem_lengthPiece R I n) x d b

end TauCeti.KLR
