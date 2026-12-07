/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.Data.Fin.Basic

/-!
# Coefficients of a power times the Vandermonde product

`MvPolynomial.coeff_sum_X_pow_mul_vandermonde_mul_prod_factorial` computes the
coefficient of the monomial with exponents `c` in
`(∑ i, X i) ^ m * ∏ i, ∏ j ∈ Ioi i, (X j - X i)`. When the exponents sum to
`m + r.choose 2`, that coefficient times the product of the exponent factorials
equals `m.factorial` times the Vandermonde product in the exponents.
This formula is used to establish the coefficient nonvanishing needed for
restricted-sumset bounds via the Combinatorial Nullstellensatz.

This is Lemma 4.4 of [Alon][alon1999].

## References

* [Noga Alon, *Combinatorial Nullstellensatz*, Combin. Probab. Comput. 8 (1999), 7–29][alon1999]
* [N. Alon, M. B. Nathanson, I. Ruzsa, *The polynomial method and restricted sums of congruence
  classes*, J. Number Theory 56 (1996), 404–417][alonNathansonRuzsa1996]

[alon1999]: https://doi.org/10.1017/S0963548398003411
[alonNathansonRuzsa1996]: https://doi.org/10.1006/jnth.1996.0029
-/

public section

open Finset

namespace MvPolynomial

/-- The coefficient formula of [Alon, Lemma 4.4][alon1999]:
if the exponents sum to `m + r.choose 2`, scaling the coefficient of `X ^ c` in the
`m`th power of the sum of variables times the Vandermonde product by `∏ i, (c i).factorial`
gives `m.factorial` times the Vandermonde product in the exponents.

The proof follows [Alon–Nathanson–Ruzsa][alonNathansonRuzsa1996] by expanding the
Vandermonde determinant and identifying the scaled terms with the determinant
of the falling factorials.

[alon1999]: https://doi.org/10.1017/S0963548398003411
[alonNathansonRuzsa1996]: https://doi.org/10.1006/jnth.1996.0029
-/
theorem coeff_sum_X_pow_mul_vandermonde_mul_prod_factorial {R : Type*} [CommRing R]
    {r m : ℕ} (c : Fin r → ℕ)
    (hc : ∑ i, c i = m + r.choose 2) :
    ((∑ i, X i) ^ m * ∏ i, ∏ j ∈ Ioi i, (X j - X i) : MvPolynomial (Fin r) R).coeff
        (Finsupp.equivFunOnFinite.symm c) * ∏ i, ((c i).factorial : R) =
      (m.factorial : R) * ∏ i, ∏ j ∈ Ioi i, ((c j : R) - (c i : R)) := by
  classical
  have hsum (π : Equiv.Perm (Fin r)) : ∑ i, (π i : ℕ) = r.choose 2 := by
    rw [Equiv.sum_comp π Fin.val, Fin.sum_val_eq_choose_two]
  have hv : (∏ i : Fin r, ∏ j ∈ Ioi i, (X j - X i) : MvPolynomial (Fin r) R) =
      ∑ π : Equiv.Perm (Fin r), Equiv.Perm.sign π • ∏ i, X i ^ (π i : ℕ) := by
    rw [← Matrix.det_vandermonde, ← Matrix.det_transpose, Matrix.det_apply]
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply]
  have hd : (∏ i : Fin r, ∏ j ∈ Ioi i, ((c j : R) - (c i : R))) =
      ∑ π : Equiv.Perm (Fin r), Equiv.Perm.sign π •
        ∏ i, ((c i).descFactorial (π i : ℕ) : R) := by
    -- The Pochhammer degree and monicity lemmas require a nontrivial ring without zero divisors.
    have hdInt : (∏ i : Fin r, ∏ j ∈ Ioi i, ((c j : ℤ) - c i)) =
        ∑ π : Equiv.Perm (Fin r), Equiv.Perm.sign π •
          ∏ i, ((c i).descFactorial (π i : ℕ) : ℤ) := by
      rw [← Matrix.det_vandermonde,
        Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
          (fun i ↦ (c i : ℤ)) (fun j ↦ descPochhammer ℤ j)
          (fun j ↦ descPochhammer_natDegree ℤ j) (fun j ↦ monic_descPochhammer ℤ j),
        ← Matrix.det_transpose, Matrix.det_apply]
      simp only [Matrix.transpose_apply, Matrix.of_apply, descPochhammer_eval_eq_descFactorial]
    simpa only [map_prod, map_sub, map_sum, map_zsmul_unit, map_natCast] using
      congrArg (Int.castRingHom R) hdInt
  simp only [hv, hd, Finset.mul_sum, coeff_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hdeg : ∑ i, c i = m + ∑ i, (π i : ℕ) := (hsum π) ▸ hc
  have hπ := coeff_sum_X_pow_mul_prod_X_pow_mul_prod_factorial (R := R)
    (Finsupp.equivFunOnFinite.symm c) (Finsupp.equivFunOnFinite.symm fun i ↦ (π i : ℕ))
    (m := m) (by simpa only [Finsupp.coe_equivFunOnFinite_symm] using hdeg)
  simp only [Finsupp.coe_equivFunOnFinite_symm] at hπ
  rw [mul_smul_comm]
  simp [smul_mul_assoc, mul_smul_comm, hπ]

end MvPolynomial
