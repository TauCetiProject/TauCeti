/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Discriminant

/-!
# The polynomial symmetrizer

The signed sum of the variable permutations of a polynomial is divisible by the Vandermonde
polynomial over every commutative ring, including rings with 2-torsion. Dividing by the alternant
of the descending staircase gives the polynomial symmetrizer, with value one on that staircase
monomial. The quotient is symmetric and is linear over symmetric polynomials.

This constructs the integral operator appearing in the longest-element formula for polynomial
Demazure operators. It does not identify it with a product of simple Demazure operators.

The denominator is the alternant with exponents `n - 1, …, 0`; this chooses the sign convention
of differences `X i - X j` for `i < j`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 (the longest divided difference and its staircase normalization).
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, Chapter I, §3 (alternants).
-/

public section

open TauCeti Finset Equiv

namespace MvPolynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The signed sum of all variable permutations of a polynomial. -/
noncomputable def antisymmetrization (n : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R where
  toFun p := ∑ w : Perm (Fin n), Perm.sign w • rename w p
  map_add' p q := by simp [smul_add, sum_add_distrib]
  map_smul' r p := by simp [smul_sum, smul_comm r]

/-- The defining signed-permutation formula for antisymmetrization. -/
theorem antisymmetrization_apply (p : MvPolynomial (Fin n) R) :
    antisymmetrization n R p = ∑ w : Perm (Fin n), Perm.sign w • rename w p :=
  (rfl)

/-- Antisymmetrization takes a monomial to its coefficient times the corresponding alternant. -/
theorem antisymmetrization_monomial (d : Fin n →₀ ℕ) (r : R) :
    antisymmetrization n R (monomial d r) = C r * alternant (Fin n) R d := by
  rw [antisymmetrization_apply, alternant_eq_sum, mul_sum]
  apply sum_congr rfl
  intro w _
  rw [monomial_eq, d.prod_fintype _ (fun _ => pow_zero _)]
  simp [mul_smul_comm]

/-- Permuting the output of antisymmetrization multiplies it by the permutation's sign. -/
@[simp]
theorem rename_antisymmetrization (w : Perm (Fin n))
    (p : MvPolynomial (Fin n) R) :
    rename w (antisymmetrization n R p) =
      Perm.sign w • antisymmetrization n R p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r => simp [antisymmetrization_monomial, mul_smul_comm]
  | add p q hp hq => simp [hp, hq, smul_add]

/-- The Vandermonde product divides antisymmetrization even when `2` is a zero divisor. -/
theorem vandermonde_dvd_antisymmetrization (p : MvPolynomial (Fin n) R) :
    (∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i)) ∣ antisymmetrization n R p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [antisymmetrization_monomial]
    apply dvd_mul_of_dvd_right
    apply vandermonde_dvd_of_forall_dvd
    intro i j hij
    apply X_sub_X_dvd_iff.mpr
    rw [alternant_def, AlgHom.map_det]
    apply Matrix.det_zero_of_row_eq hij.ne'
    funext k
    simp [Function.update_of_ne hij.ne]
  | add p q hp hq => simpa using dvd_add hp hq

private theorem isRegular_staircaseAlternant :
    IsRegular (alternant (Fin n) R (fun i => (Fin.rev i).val)) := by
  rw [alternant_rev_fin_val_eq_vandermonde]
  exact IsRegular.prod fun _ _ => IsRegular.prod fun _ hj =>
    TauCeti.isRegular_X_sub_X (mem_Ioi.mp hj).ne

private theorem staircaseAlternant_dvd (p : MvPolynomial (Fin n) R) :
    alternant (Fin n) R (fun i => (Fin.rev i).val) ∣ antisymmetrization n R p := by
  have h := vandermonde_dvd_antisymmetrization p
  rw [← alternant_fin_val_eq_vandermonde] at h
  have he : alternant (Fin n) R (fun i => (Fin.rev i).val) =
      Perm.sign Fin.revPerm • alternant (Fin n) R (fun i => i.val) :=
    alternant_comp_perm Fin.revPerm _
  rw [he]
  obtain ⟨q, hq⟩ := h
  refine ⟨(Perm.sign (Fin.revPerm : Perm (Fin n)))⁻¹ • q, ?_⟩
  rw [smul_mul_smul_comm, mul_inv_cancel, one_smul]
  exact hq

/-- The polynomial symmetrizer: antisymmetrization divided exactly by the alternant of the
descending staircase. Its denominator is regular, so this quotient is unique. -/
noncomputable def symmetrizer (n : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R where
  toFun p := (staircaseAlternant_dvd p).choose
  map_add' p q := by
    apply (isRegular_staircaseAlternant (R := R) (n := n)).left
    dsimp only
    rw [mul_add, ← (staircaseAlternant_dvd (p + q)).choose_spec,
      ← (staircaseAlternant_dvd p).choose_spec, ← (staircaseAlternant_dvd q).choose_spec,
      map_add]
  map_smul' r p := by
    apply (isRegular_staircaseAlternant (R := R) (n := n)).left
    dsimp only
    rw [mul_smul_comm, ← (staircaseAlternant_dvd (r • p)).choose_spec,
      ← (staircaseAlternant_dvd p).choose_spec, map_smul, RingHom.id_apply]

/-- Exact division characterizes the polynomial symmetrizer. -/
theorem alternant_mul_symmetrizer (p : MvPolynomial (Fin n) R) :
    alternant (Fin n) R (fun i => (Fin.rev i).val) * symmetrizer n R p =
      antisymmetrization n R p :=
  (staircaseAlternant_dvd p).choose_spec.symm

/-- A polynomial is the symmetrizer's value exactly when it solves the exact-division equation. -/
theorem symmetrizer_eq_iff {p q : MvPolynomial (Fin n) R} :
    symmetrizer n R p = q ↔
      alternant (Fin n) R (fun i => (Fin.rev i).val) * q =
        antisymmetrization n R p := by
  rw [← alternant_mul_symmetrizer p,
    (isRegular_staircaseAlternant (R := R) (n := n)).left.eq_iff, eq_comm]

/-- The polynomial symmetrizer has symmetric values. -/
@[simp]
theorem isSymmetric_symmetrizer (p : MvPolynomial (Fin n) R) :
    (symmetrizer n R p).IsSymmetric := by
  intro w
  apply (isRegular_staircaseAlternant (R := R) (n := n)).left
  have h := congrArg (rename w) (alternant_mul_symmetrizer p)
  rw [map_mul, rename_alternant, rename_antisymmetrization,
    smul_mul_assoc] at h
  rw [← alternant_mul_symmetrizer p] at h
  exact smul_left_cancel (Perm.sign w) h

/-- Antisymmetrization is linear with respect to symmetric polynomial factors. -/
theorem antisymmetrization_mul_of_isSymmetric {a : MvPolynomial (Fin n) R}
    (ha : a.IsSymmetric) (p : MvPolynomial (Fin n) R) :
    antisymmetrization n R (a * p) = a * antisymmetrization n R p := by
  simp only [antisymmetrization_apply, map_mul, mul_sum, mul_smul_comm]
  exact sum_congr rfl fun w _ => by rw [ha w]

/-- The polynomial symmetrizer is linear with respect to symmetric polynomial factors. -/
theorem symmetrizer_mul_of_isSymmetric {a : MvPolynomial (Fin n) R}
    (ha : a.IsSymmetric) (p : MvPolynomial (Fin n) R) :
    symmetrizer n R (a * p) = a * symmetrizer n R p := by
  apply symmetrizer_eq_iff.mpr
  rw [mul_left_comm, alternant_mul_symmetrizer,
    antisymmetrization_mul_of_isSymmetric ha]

/-- The descending staircase monomial has symmetrizer equal to one, over every coefficient ring. -/
@[simp]
theorem symmetrizer_staircase :
    symmetrizer n R (∏ i : Fin n, X i ^ (n - (i.val + 1))) = 1 := by
  apply symmetrizer_eq_iff.mpr
  simp only [mul_one, antisymmetrization_apply, map_prod, map_pow, rename_X]
  simpa only [Fin.val_rev] using
    (alternant_eq_sum (R := R) (fun i : Fin n => i.rev.val))

/-- Every symmetric polynomial is in the image of the polynomial symmetrizer. -/
theorem symmetrizer_mul_staircase {a : MvPolynomial (Fin n) R}
    (ha : a.IsSymmetric) :
    symmetrizer n R (a * ∏ i : Fin n, X i ^ (n - (i.val + 1))) = a := by
  rw [symmetrizer_mul_of_isSymmetric ha, symmetrizer_staircase, mul_one]

/-- The symmetrizer as a map to symmetric polynomials, linear over their own ring. -/
noncomputable def symmetrizerLinear (n : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R →ₗ[symmetricSubalgebra (Fin n) R] symmetricSubalgebra (Fin n) R where
  toFun p := ⟨symmetrizer n R p, isSymmetric_symmetrizer p⟩
  map_add' p q := Subtype.ext (map_add _ p q)
  map_smul' a p := Subtype.ext <| by
    simpa only [Subalgebra.smul_def, RingHom.id_apply, smul_eq_mul, Subalgebra.coe_mul] using
      symmetrizer_mul_of_isSymmetric a.property p

/-- Coercing the symmetric-valued symmetrizer recovers its polynomial-valued form. -/
@[simp]
theorem coe_symmetrizerLinear (p : MvPolynomial (Fin n) R) :
    (symmetrizerLinear n R p : MvPolynomial (Fin n) R) = symmetrizer n R p :=
  (rfl)

/-- The symmetrizer surjects onto symmetric polynomials over every commutative coefficient ring. -/
theorem symmetrizerLinear_surjective : Function.Surjective (symmetrizerLinear n R) := by
  intro a
  exact ⟨a.val * ∏ i : Fin n, X i ^ (n - (i.val + 1)),
    Subtype.ext (symmetrizer_mul_staircase a.property)⟩

/-- A polynomial lies in the image of the symmetrizer precisely when it is symmetric. -/
@[simp]
theorem exists_symmetrizer_eq_iff {p : MvPolynomial (Fin n) R} :
    (∃ q, symmetrizer n R q = p) ↔ p.IsSymmetric := by
  constructor
  · rintro ⟨q, rfl⟩
    exact isSymmetric_symmetrizer q
  · intro hp
    exact ⟨p * ∏ i : Fin n, X i ^ (n - (i.val + 1)), symmetrizer_mul_staircase hp⟩

/-- Antisymmetrization commutes with change of the coefficient ring. -/
@[simp]
theorem map_antisymmetrization {S : Type*} [CommRing S] (f : R →+* S)
    (p : MvPolynomial (Fin n) R) :
    map f (antisymmetrization n R p) = antisymmetrization n S (map f p) := by
  simp [antisymmetrization_apply, map_rename]

/-- The polynomial symmetrizer commutes with change of the coefficient ring. -/
@[simp]
theorem map_symmetrizer {S : Type*} [CommRing S] (f : R →+* S)
    (p : MvPolynomial (Fin n) R) :
    map f (symmetrizer n R p) = symmetrizer n S (map f p) := by
  symm
  apply symmetrizer_eq_iff.mpr
  have h := congrArg (map f) (alternant_mul_symmetrizer p)
  have ha : map f (alternant (Fin n) R (fun i => (Fin.rev i).val)) =
      alternant (Fin n) S (fun i => (Fin.rev i).val) := by
    simp only [alternant_rev_fin_val_eq_vandermonde, map_prod, map_sub, map_X]
  simpa only [map_mul, ha, map_antisymmetrization] using h

end MvPolynomial
