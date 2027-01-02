/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.GroupTheory.Perm.Fin
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Discriminant
import TauCeti.Data.Fin.Basic
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.PDeriv

/-!
# The polynomial symmetrizer

The signed sum of the variable permutations of a polynomial is divisible by the Vandermonde
polynomial over every commutative ring, including rings with 2-torsion. Dividing by the alternant
of the descending staircase gives the polynomial symmetrizer, with value one on that staircase
monomial. The quotient is symmetric and is linear over symmetric polynomials.

This constructs the integral operator appearing in the longest-element formula for polynomial
Demazure operators. Its identification with the divided difference of the longest permutation,
that is with any reduced product of simple Demazure operators, is
`TauCeti.demazurePerm_revPerm_apply` (and `TauCeti.restrictScalars_demazurePerm_revPerm`) in
`TauCeti.RingTheory.MvPolynomial.Demazure.Symmetrizer`.

In a field over the polynomial ring in which the variables have distinct images, the symmetrizer of
`p` is the sum of the images of `p / ∏_{i < j} (X i - X j)` under the permutations of the variables
(`MvPolynomial.algebraMap_symmetrizer`). Over every commutative ring, the symmetrizer lowers the
degree of a homogeneous polynomial by `n.choose 2` (`MvPolynomial.IsHomogeneous.symmetrizer`).

Two results relate the alphabets of `n` and `n + 1` variables. Antisymmetrizing over all the
variables is antisymmetrizing over the first `n` and then over the choice of the last variable
(`MvPolynomial.antisymmetrization_rename_castSucc_mul`), and setting the last variable to zero turns
the symmetrizer of `X 0 ⋯ X (n - 1) p` into the symmetrizer, in `n` variables, of `p` with its last
variable set to zero (`MvPolynomial.aeval_snoc_zero_symmetrizer_prod_X_castSucc_mul`).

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

variable {R : Type*} [CommRing R] {n : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The signed sum of all variable permutations of a polynomial. -/
noncomputable def _root_.TauCeti.antisymmetrization (σ : Type*) [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommRing R] : MvPolynomial σ R →ₗ[R] MvPolynomial σ R where
  toFun p := ∑ w : Perm σ, Perm.sign w • rename w p
  map_add' p q := by simp [smul_add, sum_add_distrib]
  map_smul' r p := by simp [smul_sum, smul_comm r]

/-- The defining signed-permutation formula for antisymmetrization. -/
theorem antisymmetrization_apply (p : MvPolynomial σ R) :
    antisymmetrization σ R p = ∑ w : Perm σ, Perm.sign w • rename w p :=
  (rfl)

/-- Antisymmetrization takes a monomial to its coefficient times the corresponding alternant. -/
theorem antisymmetrization_monomial (d : σ →₀ ℕ) (r : R) :
    antisymmetrization σ R (monomial d r) = C r * alternant σ R d := by
  rw [antisymmetrization_apply, alternant_eq_sum, mul_sum]
  apply sum_congr rfl
  intro w _
  rw [monomial_eq, d.prod_fintype _ (fun _ => pow_zero _)]
  simp [mul_smul_comm]

/-- Permuting the output of antisymmetrization multiplies it by the permutation's sign. -/
@[simp]
theorem rename_antisymmetrization (w : Perm σ)
    (p : MvPolynomial σ R) :
    rename w (antisymmetrization σ R p) =
      Perm.sign w • antisymmetrization σ R p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r => simp [antisymmetrization_monomial, mul_smul_comm]
  | add p q hp hq => simp [hp, hq, smul_add]

/-- Permuting the input of antisymmetrization multiplies it by the permutation's sign. -/
@[simp]
theorem antisymmetrization_rename (p : MvPolynomial σ R) (w : Perm σ) :
    antisymmetrization σ R (rename w p) = Perm.sign w • antisymmetrization σ R p := by
  rw [antisymmetrization_apply, antisymmetrization_apply]
  rw [← Equiv.sum_comp (Equiv.mulRight w⁻¹) (fun v : Perm σ =>
    Perm.sign v • rename v (rename w p))]
  simp only [Equiv.coe_mulRight, rename_rename, ← Perm.coe_mul, inv_mul_cancel_right,
    Perm.sign_mul, Perm.sign_inv, mul_smul, smul_sum]
  exact sum_congr rfl fun v _ => smul_comm _ _ _

/-- Antisymmetrization kills every polynomial fixed by a transposition of two variables, over every
commutative ring. -/
theorem _root_.TauCeti.antisymmetrization_eq_zero_of_rename_swap {i j : σ} (hij : i ≠ j)
    {p : MvPolynomial σ R} (hp : rename (swap i j) p = p) : antisymmetrization σ R p = 0 := by
  rw [antisymmetrization_apply]
  exact sum_sign_smul_eq_zero_of_mul_swap (fun w ↦ rename w p) i j hij fun w ↦ by
    rw [Perm.coe_mul, ← rename_rename, hp]

/-- **Antisymmetrization in stages**: let `p` be a polynomial in the first `n` of `n + 1` variables
and let `h` be fixed by the permutations of these `n` variables. The antisymmetrization of `p h` is
the alternating sum, over the variable `X j` put in the last place while the others keep their
order, of the antisymmetrization of `p` in the first `n` variables times `h`. -/
theorem antisymmetrization_rename_castSucc_mul (p : MvPolynomial (Fin n) R)
    {h : MvPolynomial (Fin (n + 1)) R}
    (hh : ∀ π : Perm (Fin n), rename (Perm.snocFin (Fin.last n) π) h = h) :
    antisymmetrization (Fin (n + 1)) R (rename Fin.castSucc p * h) =
      ∑ j : Fin (n + 1), (-1 : ℤˣ) ^ ((j : ℕ) + n) • rename (Perm.snocFin j 1)
        (rename Fin.castSucc (antisymmetrization (Fin n) R p) * h) := by
  -- A permutation of all the variables permutes the first `n`, and then moves the last one to `j`.
  have hrename (j : Fin (n + 1)) (π : Perm (Fin n)) :
      rename (Perm.snocFin j π) (rename Fin.castSucc p * h) =
        rename (Perm.snocFin j 1) (rename Fin.castSucc (rename π p) * h) := by
    have hmul : ⇑(Perm.snocFin j π) = Perm.snocFin j 1 ∘ Perm.snocFin (Fin.last n) π := by
      ext i
      induction i using Fin.lastCases <;> simp
    have hcomp : ⇑(Perm.snocFin (Fin.last n) π) ∘ Fin.castSucc = Fin.castSucc ∘ π := by
      ext i
      simp
    have hp : rename (Perm.snocFin (Fin.last n) π) (rename Fin.castSucc p) =
        rename Fin.castSucc (rename π p) := by
      simp only [rename_rename, hcomp]
    rw [hmul, ← rename_rename, map_mul, hh, hp]
  rw [antisymmetrization_apply, sum_sign_smul_eq_sum_snocFin]
  simp only [antisymmetrization_apply, hrename, map_sum, sum_mul, Units.smul_def, map_zsmul,
    smul_mul_assoc, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- Antisymmetrization preserves homogeneous polynomials of each degree. -/
theorem IsHomogeneous.antisymmetrization {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) :
    (antisymmetrization σ R p).IsHomogeneous d := by
  rw [antisymmetrization_apply]
  exact IsHomogeneous.sum _ _ _ fun w _ ↦
    (homogeneousSubmodule σ R d).toAddSubgroup.zsmul_mem hp.rename_isHomogeneous _

/-- The Vandermonde product divides antisymmetrization even when `2` is a zero divisor. -/
theorem vandermonde_dvd_antisymmetrization (p : MvPolynomial (Fin n) R) :
    (∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i)) ∣ antisymmetrization (Fin n) R p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [antisymmetrization_monomial, ← alternant_fin_val_eq_vandermonde]
    exact dvd_mul_of_dvd_right (alternant_fin_val_dvd_alternant d) _
  | add p q hp hq => simpa using dvd_add hp hq

private theorem staircaseAlternant_dvd (p : MvPolynomial (Fin n) R) :
    alternant (Fin n) R (fun i => (Fin.rev i).val) ∣ antisymmetrization (Fin n) R p := by
  have h := vandermonde_dvd_antisymmetrization p
  rw [← alternant_fin_val_eq_vandermonde] at h
  rw [alternant_rev_fin_val_eq_sign_smul]
  obtain ⟨q, hq⟩ := h
  refine ⟨(Perm.sign (Fin.revPerm : Perm (Fin n)))⁻¹ • q, ?_⟩
  rw [smul_mul_smul_comm, mul_inv_cancel, one_smul]
  exact hq

/-- The polynomial symmetrizer: antisymmetrization divided exactly by the alternant of the
descending staircase. Its denominator is regular, so this quotient is unique. -/
noncomputable def _root_.TauCeti.symmetrizer (n : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R where
  toFun p := (staircaseAlternant_dvd p).choose
  map_add' p q := by
    apply (isRegular_alternant_rev_fin_val (R := R) (n := n)).left
    dsimp only
    rw [mul_add, ← (staircaseAlternant_dvd (p + q)).choose_spec,
      ← (staircaseAlternant_dvd p).choose_spec, ← (staircaseAlternant_dvd q).choose_spec,
      map_add]
  map_smul' r p := by
    apply (isRegular_alternant_rev_fin_val (R := R) (n := n)).left
    dsimp only
    rw [mul_smul_comm, ← (staircaseAlternant_dvd (r • p)).choose_spec,
      ← (staircaseAlternant_dvd p).choose_spec, map_smul, RingHom.id_apply]

/-- Exact division characterizes the polynomial symmetrizer. -/
theorem alternant_mul_symmetrizer (p : MvPolynomial (Fin n) R) :
    alternant (Fin n) R (fun i => (Fin.rev i).val) * symmetrizer n R p =
      antisymmetrization (Fin n) R p :=
  (staircaseAlternant_dvd p).choose_spec.symm

/-- A polynomial is the symmetrizer's value exactly when it solves the exact-division equation. -/
theorem _root_.TauCeti.symmetrizer_eq_iff {p q : MvPolynomial (Fin n) R} :
    symmetrizer n R p = q ↔
      alternant (Fin n) R (fun i => (Fin.rev i).val) * q =
        antisymmetrization (Fin n) R p := by
  rw [← alternant_mul_symmetrizer p,
    (isRegular_alternant_rev_fin_val (R := R) (n := n)).left.eq_iff, eq_comm]

/-- Permuting the input of the symmetrizer multiplies it by the permutation's sign. -/
@[simp]
theorem symmetrizer_rename (p : MvPolynomial (Fin n) R) (w : Perm (Fin n)) :
    symmetrizer n R (rename w p) = Perm.sign w • symmetrizer n R p := by
  apply symmetrizer_eq_iff.mpr
  rw [mul_smul_comm, alternant_mul_symmetrizer, antisymmetrization_rename]

/-- The polynomial symmetrizer has symmetric values. -/
@[simp]
theorem isSymmetric_symmetrizer (p : MvPolynomial (Fin n) R) :
    (symmetrizer n R p).IsSymmetric := by
  intro w
  apply (isRegular_alternant_rev_fin_val (R := R) (n := n)).left
  have h := congrArg (rename w) (alternant_mul_symmetrizer p)
  rw [map_mul, rename_alternant, rename_antisymmetrization,
    smul_mul_assoc] at h
  rw [← alternant_mul_symmetrizer p] at h
  exact smul_left_cancel (Perm.sign w) h

/-- Antisymmetrization is linear with respect to symmetric polynomial factors. -/
theorem _root_.TauCeti.antisymmetrization_mul_of_isSymmetric {a : MvPolynomial σ R}
    (ha : a.IsSymmetric) (p : MvPolynomial σ R) :
    antisymmetrization σ R (a * p) = a * antisymmetrization σ R p := by
  simp only [antisymmetrization_apply, map_mul, mul_sum, mul_smul_comm]
  exact sum_congr rfl fun w _ => by rw [ha w]

/-- For a symmetric polynomial `f`, antisymmetrization commutes with the pairing
`p ↦ ∑ᵢ (Xᵢ ∂ᵢ p) (Xᵢ ∂ᵢ f)` of the Euler operators `Xᵢ ∂ᵢ`. -/
theorem _root_.TauCeti.antisymmetrization_sum_X_mul_pderiv_mul_of_isSymmetric
    {f : MvPolynomial σ R} (hf : f.IsSymmetric) (p : MvPolynomial σ R) :
    antisymmetrization σ R (∑ i, X i * pderiv i p * (X i * pderiv i f)) =
      ∑ i, X i * pderiv i (antisymmetrization σ R p) * (X i * pderiv i f) := by
  have key (w : Perm σ) : rename w (∑ i, X i * pderiv i p * (X i * pderiv i f)) =
      ∑ i, X i * pderiv i (rename w p) * (X i * pderiv i f) := by
    rw [← Equiv.sum_comp w fun i ↦ X i * pderiv i (rename w p) * (X i * pderiv i f)]
    simp only [map_sum, map_mul, rename_X, hf.rename_pderiv, pderiv_rename w.injective]
  simp only [antisymmetrization_apply, key]
  simp only [Units.smul_def, map_sum, map_zsmul, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc,
    smul_sum]
  exact sum_comm

/-- The polynomial symmetrizer is linear with respect to symmetric polynomial factors. -/
theorem _root_.TauCeti.symmetrizer_mul_of_isSymmetric {a : MvPolynomial (Fin n) R}
    (ha : a.IsSymmetric) (p : MvPolynomial (Fin n) R) :
    symmetrizer n R (a * p) = a * symmetrizer n R p := by
  apply symmetrizer_eq_iff.mpr
  rw [mul_left_comm, alternant_mul_symmetrizer,
    antisymmetrization_mul_of_isSymmetric ha]

/-- The descending staircase monomial has symmetrizer equal to one, over every coefficient ring. -/
@[simp]
theorem _root_.TauCeti.symmetrizer_staircase :
    symmetrizer n R (∏ i : Fin n, X i ^ (n - (i.val + 1))) = 1 := by
  apply symmetrizer_eq_iff.mpr
  simp only [mul_one, antisymmetrization_apply, map_prod, map_pow, rename_X]
  simpa only [Fin.val_rev] using
    (alternant_eq_sum (R := R) (fun i : Fin n => i.rev.val))

/-- The full symmetrizer, after inserting the staircase in all but the first variable,
is the last-coordinate functional on bounded powers of the first variable. -/
-- Rewrite before arithmetic simplification changes the remaining-variable exponents.
@[simp↓]
theorem _root_.TauCeti.symmetrizer_X_zero_pow_mul_prod_X_succ_pow (k : ℕ) (hk : k < n + 1) :
    symmetrizer (n + 1) R
        ((X 0 : MvPolynomial (Fin (n + 1)) R) ^ k *
          ∏ j : Fin n, X j.succ ^ (n - (j.val + 1))) =
      if k = n then 1 else 0 := by
  classical
  let d : Fin (n + 1) → ℕ := Fin.cons k (fun j : Fin n ↦ n - (j.val + 1))
  have hanti : antisymmetrization (Fin (n + 1)) R
        ((X 0 : MvPolynomial (Fin (n + 1)) R) ^ k *
          ∏ j : Fin n, X j.succ ^ (n - (j.val + 1))) =
      alternant (Fin (n + 1)) R d := by
    rw [antisymmetrization_apply, alternant_eq_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp [d, Fin.prod_univ_succ]
  apply symmetrizer_eq_iff.mpr
  rw [hanti]
  split_ifs with hi
  · have hd : d = fun j : Fin (n + 1) ↦ j.rev.val := by
      funext j
      refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp [d, hi, Fin.val_rev]
    rw [hd, mul_one]
  · rw [mul_zero]
    symm
    apply alternant_eq_zero_of_not_injective
    intro hinj
    have hi' : k < n := by have := hk; omega
    let j : Fin n := ⟨n - (k + 1), by omega⟩
    have hsame : d 0 = d j.succ := by simp only [d, Fin.cons_zero, Fin.cons_succ]; dsimp [j]; omega
    exact Fin.succ_ne_zero j (hinj hsame).symm

/-- Every symmetric polynomial is in the image of the polynomial symmetrizer. -/
theorem _root_.TauCeti.symmetrizer_mul_staircase {a : MvPolynomial (Fin n) R}
    (ha : a.IsSymmetric) :
    symmetrizer n R (a * ∏ i : Fin n, X i ^ (n - (i.val + 1))) = a := by
  rw [symmetrizer_mul_of_isSymmetric ha, symmetrizer_staircase, mul_one]

/-- The symmetrizer as a map to symmetric polynomials, linear over their own ring. -/
noncomputable def _root_.TauCeti.symmetrizerLinear (n : ℕ) (R : Type*) [CommRing R] :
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
theorem _root_.TauCeti.symmetrizerLinear_surjective :
    Function.Surjective (symmetrizerLinear n R) := by
  intro a
  exact ⟨a.val * ∏ i : Fin n, X i ^ (n - (i.val + 1)),
    Subtype.ext (symmetrizer_mul_staircase a.property)⟩

/-- A polynomial lies in the image of the symmetrizer precisely when it is symmetric. -/
@[simp]
theorem _root_.TauCeti.exists_symmetrizer_eq_iff {p : MvPolynomial (Fin n) R} :
    (∃ q, symmetrizer n R q = p) ↔ p.IsSymmetric := by
  constructor
  · rintro ⟨q, rfl⟩
    exact isSymmetric_symmetrizer q
  · intro hp
    exact ⟨p * ∏ i : Fin n, X i ^ (n - (i.val + 1)), symmetrizer_mul_staircase hp⟩

/-- Antisymmetrization commutes with change of the coefficient ring. -/
@[simp]
theorem map_antisymmetrization {S : Type*} [CommRing S] (f : R →+* S)
    (p : MvPolynomial σ R) :
    map f (antisymmetrization σ R p) = antisymmetrization σ S (map f p) := by
  simp [antisymmetrization_apply, map_rename]

/-- The polynomial symmetrizer commutes with change of the coefficient ring. -/
@[simp]
theorem map_symmetrizer {S : Type*} [CommRing S] (f : R →+* S)
    (p : MvPolynomial (Fin n) R) :
    map f (symmetrizer n R p) = symmetrizer n S (map f p) := by
  symm
  apply symmetrizer_eq_iff.mpr
  have h := congrArg (map f) (alternant_mul_symmetrizer p)
  simpa only [map_mul, map_alternant, map_antisymmetrization] using h

/-- **Setting the last variable to zero in the symmetrizer**, on the multiples of the product of the
other variables: the symmetrizer of `x₀ ⋯ x_{n-1} p` in `n + 1` variables becomes the symmetrizer in
`n` variables of `p` with its last variable set to zero. -/
theorem aeval_snoc_zero_symmetrizer_prod_X_castSucc_mul
    (p : MvPolynomial (Fin (n + 1)) R) :
    aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) R) 0)
        (symmetrizer (n + 1) R ((∏ i : Fin n, X i.castSucc) * p)) =
      symmetrizer n R (aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) R) 0) p) := by
  set φ := aeval (R := R) (Fin.snoc (X : Fin n → MvPolynomial (Fin n) R) 0)
  have hδ : φ (alternant (Fin (n + 1)) R fun i ↦ (Fin.rev i).val) =
      (∏ i, X i) * alternant (Fin n) R fun i ↦ (Fin.rev i).val := by
    simpa using aeval_snoc_zero_alternant_add_rev (R := R) (fun _ : Fin (n + 1) ↦ 0)
  -- Only the permutations fixing the last index contribute at `x_n = 0`.
  have hzero (j : Fin (n + 1)) (hj : j ≠ Fin.last n) (π : Perm (Fin n)) :
      φ (rename (Perm.snocFin j π) ((∏ i : Fin n, X i.castSucc) * p)) = 0 := by
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj.symm
    rw [map_mul, map_mul, map_prod, map_prod, prod_eq_zero (mem_univ (π.symm i)) (by simp [φ, hi]),
      zero_mul]
  have hlast (π : Perm (Fin n)) :
      φ (rename (Perm.snocFin (Fin.last n) π) ((∏ i : Fin n, X i.castSucc) * p)) =
        (∏ i, X i) * rename π (φ p) := by
    have hcomp : φ.comp (rename (Perm.snocFin (Fin.last n) π)) = (rename π).comp φ :=
      algHom_ext fun i ↦ by induction i using Fin.lastCases <;> simp [φ]
    rw [← AlgHom.comp_apply, hcomp, AlgHom.comp_apply, map_mul, map_mul]
    congr 1
    simpa [φ] using Equiv.prod_comp π (X : Fin n → MvPolynomial (Fin n) R)
  have hanti : φ (antisymmetrization (Fin (n + 1)) R ((∏ i : Fin n, X i.castSucc) * p)) =
      (∏ i, X i) * antisymmetrization (Fin n) R (φ p) := by
    rw [antisymmetrization_apply, sum_sign_smul_eq_sum_snocFin, map_sum,
      sum_eq_single_of_mem (Fin.last n) (mem_univ _) fun j _ hj ↦ ?_]
    · simp only [Fin.val_last, Even.neg_one_pow ⟨n, rfl⟩, one_smul, Units.smul_def, map_sum,
        map_zsmul, hlast, antisymmetrization_apply, mul_sum, mul_smul_comm]
    · simp only [Units.smul_def, map_sum, map_zsmul, hzero j hj, smul_zero, sum_const_zero]
  apply ((isRegular_prod_X univ).mul isRegular_alternant_rev_fin_val).left
  dsimp only
  calc
    _ = φ (alternant (Fin (n + 1)) R (fun i ↦ (Fin.rev i).val) *
          symmetrizer (n + 1) R ((∏ i : Fin n, X i.castSucc) * p)) := by
      rw [← hδ, ← map_mul]
    _ = (∏ i, X i) * antisymmetrization (Fin n) R (φ p) := by rw [alternant_mul_symmetrizer, hanti]
    _ = _ := by rw [← alternant_mul_symmetrizer, mul_assoc]

/-- The symmetrizer lowers the degree of a homogeneous polynomial by `n.choose 2`, the degree of the
staircase monomial. -/
theorem IsHomogeneous.symmetrizer {p : MvPolynomial (Fin n) R} {d : ℕ}
    (hp : p.IsHomogeneous (n.choose 2 + d)) : (symmetrizer n R p).IsHomogeneous d := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin n) (R := R)
  have hdeg : (alternant (Fin n) R fun i ↦ (Fin.rev i).val).IsHomogeneous (n.choose 2) := by
    have h := isHomogeneous_alternant (R := R) fun i : Fin n ↦ (Fin.rev i).val
    simp only [← Fin.revPerm_apply] at h ⊢
    rwa [Equiv.sum_comp Fin.revPerm fun i : Fin n ↦ i.val, Fin.sum_val_eq_choose_two] at h
  refine (mem_homogeneousSubmodule _ _).1 <|
    TauCeti.GradedAlgebra.mem_of_mul_mem_add_of_mem_nonZeroDivisorsLeft
    (homogeneousSubmodule (Fin n) R) ((mem_homogeneousSubmodule _ _).2 hdeg)
    isRegular_alternant_rev_fin_val.left.mem_nonZeroDivisorsLeft ?_
  rw [alternant_mul_symmetrizer]
  exact hp.antisymmetrization

/-- **The symmetrizer as a sum of rational functions**: in a field `K` over the polynomial ring in
which the variables have distinct images, the symmetrizer of `p` is
`∑_w w(p / ∏_{i < j} (xᵢ - xⱼ))`. This covers both the fields containing the polynomial ring and the
evaluations at distinct elements of a field. -/
theorem algebraMap_symmetrizer {K : Type*} [Field K] [Algebra (MvPolynomial (Fin n) R) K]
    (hX : Function.Injective fun i ↦ algebraMap (MvPolynomial (Fin n) R) K (X i))
    (p : MvPolynomial (Fin n) R) :
    algebraMap _ K (symmetrizer n R p) = ∑ w : Perm (Fin n), algebraMap _ K (rename w p) /
      ∏ i, ∏ j ∈ Ioi i, (algebraMap (MvPolynomial (Fin n) R) K (X (w i)) -
        algebraMap (MvPolynomial (Fin n) R) K (X (w j))) := by
  set a := alternant (Fin n) R fun i ↦ (Fin.rev i).val with ha
  have ha0 : algebraMap _ K a ≠ 0 := by
    simp only [ha, alternant_rev_fin_val_eq_vandermonde, map_prod, map_sub]
    exact prod_ne_zero_iff.2 fun i _ ↦ prod_ne_zero_iff.2 fun j hj ↦
      sub_ne_zero.2 (hX.ne (mem_Ioi.1 hj).ne)
  have hw (w : Perm (Fin n)) : ∏ i, ∏ j ∈ Ioi i, (algebraMap (MvPolynomial (Fin n) R) K (X (w i)) -
      algebraMap (MvPolynomial (Fin n) R) K (X (w j))) = Perm.sign w • algebraMap _ K a := by
    rw [Units.smul_def, ← map_zsmul, ← Units.smul_def, ← rename_alternant,
      alternant_rev_fin_val_eq_vandermonde]
    simp only [map_prod, map_sub, rename_X]
  refine mul_left_cancel₀ ha0 ?_
  rw [← map_mul, alternant_mul_symmetrizer, antisymmetrization_apply, map_sum, mul_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [hw]
  rcases Int.units_eq_one_or (Perm.sign w) with h | h
  · simp [h, mul_div_cancel₀ _ ha0]
  · simp [h, div_neg, mul_div_cancel₀ _ ha0]

end MvPolynomial
