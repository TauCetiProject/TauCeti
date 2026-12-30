/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Linear systems over a polynomial ring modulo a monic polynomial

Let `g` be a monic polynomial over a commutative ring `S`. A vector of polynomials modulo `g` is
given by the coefficients of its remainders, which have degree less than `g.natDegree`. In these
coordinates, multiplication by a matrix `A` of polynomials is multiplication by a matrix over `S`
with `g.natDegree` times as many rows and columns. So solving a linear system `A *ᵥ r = b` modulo
`g` is the same as solving a linear system over `S`.

## Main definitions

* `Polynomial.mulModByMonicMatrix`: the matrix over `S` of multiplication by `A` modulo `g`.

## Main results

* `Polynomial.mulModByMonicMatrix_mulVec_apply`: its product with a vector of coefficients gives the
  coefficients of the remainders of the product with `A`.
* `Polynomial.mulModByMonicMatrix_mulVec_eq_iff`: solving `A *ᵥ r = b` modulo `g` is solving the
  linear system over `S` given by this matrix.
-/

public section

open Matrix

namespace Polynomial

variable {S m n : Type*} [CommRing S]

/-- The matrix over `S` of multiplication by the polynomial matrix `A` on vectors of remainders
modulo `g`, in the monomials of degree less than `g.natDegree`: its entry at `(i, t)` and `(j, s)`
is the coefficient of `Xᵗ` in the remainder of `A i j * Xˢ`. -/
noncomputable def mulModByMonicMatrix (g : S[X]) (A : Matrix m n S[X]) :
    Matrix (m × Fin g.natDegree) (n × Fin g.natDegree) S :=
  .of fun i j ↦ ((A i.1 j.1 * X ^ (j.2 : ℕ)) %ₘ g).coeff i.2

@[simp]
theorem mulModByMonicMatrix_apply (g : S[X]) (A : Matrix m n S[X]) (i : m × Fin g.natDegree)
    (j : n × Fin g.natDegree) :
    mulModByMonicMatrix g A i j = ((A i.1 j.1 * X ^ (j.2 : ℕ)) %ₘ g).coeff i.2 :=
  (rfl)

variable [Fintype n]

/-- The product of `mulModByMonicMatrix g A` with the vector of coefficients of polynomials `r j` of
degree less than `g.natDegree` consists of the coefficients of the remainders of `A *ᵥ r`. -/
theorem mulModByMonicMatrix_mulVec_apply (g : S[X]) (A : Matrix m n S[X])
    (c : n × Fin g.natDegree → S) (i : m × Fin g.natDegree) :
    (mulModByMonicMatrix g A *ᵥ c) i =
      ((A *ᵥ fun j ↦ ∑ s : Fin g.natDegree, monomial s (c (j, s))) i.1 %ₘ g).coeff i.2 := by
  simp only [mulVec, dotProduct, mulModByMonicMatrix_apply, Fintype.sum_prod_type,
    Finset.mul_sum, ← modByMonicHom_apply, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← smul_eq_C_mul, map_smul,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_comm]

/-- **Linear systems modulo a monic polynomial.** The coefficients `c` of polynomials `r j` of
degree less than `g.natDegree` solve the system over `S` with matrix `mulModByMonicMatrix g A` and
right-hand side the coefficients of the remainders of `b` if and only if `r` solves `A *ᵥ r = b`
modulo `g`. -/
theorem mulModByMonicMatrix_mulVec_eq_iff {g : S[X]} (hg : g.Monic) {A : Matrix m n S[X]}
    {b : m → S[X]} {c : n × Fin g.natDegree → S} :
    mulModByMonicMatrix g A *ᵥ c = (fun i ↦ (b i.1 %ₘ g).coeff i.2) ↔
      ∀ i, g ∣ (A *ᵥ fun j ↦ ∑ s : Fin g.natDegree, monomial s (c (j, s))) i - b i := by
  simp_rw [← modByMonic_eq_zero_iff_dvd hg, sub_modByMonic, sub_eq_zero]
  refine ⟨fun h i ↦ ?_, fun h ↦ _root_.funext fun i ↦ by
    rw [mulModByMonicMatrix_mulVec_apply, h]⟩
  rw [← sum_modByMonic_coeff hg degree_le_natDegree,
    ← sum_modByMonic_coeff (p := b i) hg degree_le_natDegree]
  exact Finset.sum_congr rfl fun t _ ↦
    congrArg _ ((mulModByMonicMatrix_mulVec_apply g A c (i, t)).symm.trans (congrFun h (i, t)))

end Polynomial
