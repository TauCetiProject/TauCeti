/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Scalars

/-!
# Central polynomials for the cyclotomic resolution

The product `∏_(r : iᵣ ≠ c) Q_(c,iᵣ)(T, yᵣ)`, summed over the sequence idempotents, is a
polynomial with central coefficients. Here `T` is an indeterminate, independent of all
dots. This product is the parameter factor in the composite of the two maps in
the cyclotomic resolution. After passing to fixed content and the cyclotomic quotient,
it combines with the cyclotomic factor to give a central scalar in `R^Λ(β)[T]`.
Right multiplication by this scalar is `R^Λ(β)[T]`-linear. Kang–Kashiwara Theorem 4.15
identifies that multiplication map with the composite `Q ∘ P`.

This construction works over any commutative coefficient ring and for all parameters.
No polynomial representation or basis theorem is used.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, Theorem 4.15 and Remark 4.20(i).
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open _root_.MvPolynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) {n : ℕ}

/-- The parameter product `∏_(r : iᵣ ≠ c) Q_(c,iᵣ)(T, yᵣ)` on each sequence.
Equal-colour strands contribute one. -/
def resolutionParameterPolynomial (n : ℕ) (c : I) : Polynomial (QuiverHeckeAlgebra P n) :=
  centralColorPolynomial P n (fun j => if j = c then 1 else P.Q c j)

/-- The sequence projection of the whole resolution parameter polynomial. -/
@[simp]
theorem resolutionParameterPolynomial_mul_C_e (c : I) (i : Fin n → I) :
    resolutionParameterPolynomial P n c * Polynomial.C (e i) =
      (∏ r : Fin n, if i r = c then 1 else
        eval₂ (Polynomial.C.comp C) ![Polynomial.X, Polynomial.C (X r)]
          (P.Q c (i r))).map (aevalOfCommute (y (P := P)) commute_y).toRingHom *
        Polynomial.C (e i) := by
  simp only [resolutionParameterPolynomial, centralColorPolynomial_mul_C_e,
    colorPolynomialProduct_def, apply_ite, eval₂_one]

/-- The defining sequence formula for the coefficients of the resolution parameter product. -/
@[simp]
theorem coeff_resolutionParameterPolynomial_mul_e (c : I) (m : ℕ) (i : Fin n → I) :
    (resolutionParameterPolynomial P n c).coeff m * e i =
      orderedProdEval y ((∏ r : Fin n, if i r = c then 1 else
        eval₂ (Polynomial.C.comp C) ![Polynomial.X, Polynomial.C (X r)]
          (P.Q c (i r))).coeff m) * e i := by
  simpa only [Polynomial.coeff_mul_C, Polynomial.coeff_map,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aevalOfCommute_y] using
    congrArg (fun p => p.coeff m) (resolutionParameterPolynomial_mul_C_e (P := P) c i)

/-- The resolution parameter polynomial belongs to the polynomial algebra's centre. -/
theorem resolutionParameterPolynomial_mem_center (c : I) :
    resolutionParameterPolynomial P n c ∈
      Subalgebra.center k (Polynomial (QuiverHeckeAlgebra P n)) :=
  centralColorPolynomial_mem_center _

/-- The parameter polynomial in the cyclotomic resolution has central coefficients. -/
theorem coeff_resolutionParameterPolynomial_mem_center (c : I) (m : ℕ) :
    (resolutionParameterPolynomial P n c).coeff m ∈
      Subalgebra.center k (QuiverHeckeAlgebra P n) :=
  (Polynomial.mem_center_iff_coeff _).mp (resolutionParameterPolynomial_mem_center (P := P) c) m

end TauCeti.KLR.QuiverHeckeAlgebra
