/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Demazure.Staircase
public import TauCeti.RingTheory.MvPolynomial.Symmetric.ArtinBasis
public import TauCeti.LinearAlgebra.PerfectPairing.Basis
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.PiLex
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Algebra.Order.BigOperators.Sum.RangeCard

/-!
# The perfect pairing of the longest divided difference

Let `Λ` be the symmetric polynomials in `n` variables over a commutative ring `R`, and let
`∂_{w₀}` be the divided difference of the longest permutation `w₀ = Fin.revPerm`. Since `∂_{w₀}`
is `Λ`-linear with values in `Λ`, the formula `(f, g) ↦ ∂_{w₀}(f g)` is a `Λ`-bilinear pairing on
the polynomial ring. This file proves that it is a perfect pairing over every commutative ring,
including rings with zero divisors. It is the pairing through which polynomials are identified
with their `Λ`-dual, and from which the nilHecke algebra is identified with the
`Λ`-endomorphisms of the polynomial ring.

The proof computes the Gram matrix of the Artin monomials `x^a`, with `a i < n - i`, against
the complementary monomials `x^{δ - b}`, where `δ i = n - 1 - i` is the descending staircase.
Composing `∂_{w₀}` with a permutation of the variables multiplies it by the sign, so `∂_{w₀}`
kills every polynomial fixed by a transposition, in particular every monomial with a repeated
exponent. Exponent vectors without repetition have at least the staircase degree, so the Gram
entry at `(a, b)` vanishes when `x^a` has smaller degree than `x^b`, and also when they have the
same degree and `a` exceeds `b` lexicographically. The diagonal entries are `∂_{w₀}(x^δ) = 1`.
Hence the Gram matrix is unitriangular and has determinant one; no division is needed.

## Main results

* `TauCeti.demazurePerm_revPerm_rename`: `∂_{w₀}(w f) = sign(w) ∂_{w₀}(f)`.
* `TauCeti.demazurePerm_revPerm_eq_zero_of_rename_swap`: `∂_{w₀}` kills polynomials fixed by a
  transposition.
* `TauCeti.longestDemazure`: `∂_{w₀}` as a `Λ`-linear functional with values in `Λ`.
* `TauCeti.isPerfPair_longestDemazure`: the pairing `(f, g) ↦ ∂_{w₀}(f g)` is perfect.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 (the pairing on polynomials over symmetric polynomials).
* I. G. Macdonald, *Notes on Schubert polynomials*, Chapter II (the antisymmetry of the longest
  divided difference and the duality it induces).
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial BraidGroup Module

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The longest divided difference factors through each adjacent divided difference, applied
first: `∂_{w₀} = ∂_{w₀ s_r} ∂_r`. -/
theorem demazurePerm_revPerm_eq_mul (r : Fin (n - 1)) :
    demazurePerm R (Fin.revPerm : Equiv.Perm (Fin n)) =
      demazurePerm R (Fin.revPerm * transposition r) *
        demazureSymmetric R (strand_ne_strandSucc r) := by
  have hdesc := (isLongest_permCoxeterSystem_revPerm n).isRightDescent r
  rw [CoxeterSystem.isRightDescent_iff, permCoxeterSystem_simple] at hdesc
  have hlen : (permCoxeterSystem n).length (transposition r) = 1 := by
    simpa using (permCoxeterSystem n).length_simple r
  have hmul := demazurePerm_mul R (Fin.revPerm * transposition r) (transposition r)
  rw [mul_assoc, transposition_eq_swap, Equiv.swap_mul_self, mul_one, ← transposition_eq_swap,
    hlen, hdesc, ite_eq_left rfl, demazurePerm_transposition] at hmul
  exact hmul.symm

/-- Renaming the variables by an adjacent transposition negates the longest divided
difference. -/
private theorem demazurePerm_revPerm_rename_swap (r : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    demazurePerm R Fin.revPerm (rename (Equiv.swap (strand r) (strandSucc r)) f) =
      -demazurePerm R Fin.revPerm f := by
  rw [demazurePerm_revPerm_eq_mul r, mul_apply_eq_comp, mul_apply_eq_comp,
    demazureSymmetric_apply, demazureSymmetric_apply, demazure_rename_swap, map_neg]

/-- The longest divided difference is alternating: renaming the variables by a permutation `w`
multiplies it by the sign of `w`. -/
theorem demazurePerm_revPerm_rename (w : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) R) :
    demazurePerm R Fin.revPerm (rename w f) =
      Equiv.Perm.sign w • demazurePerm R Fin.revPerm f := by
  induction w using (permCoxeterSystem n).simple_induction generalizing f with
  | simple r =>
    rw [permCoxeterSystem_simple, transposition_eq_swap, demazurePerm_revPerm_rename_swap,
      Equiv.Perm.sign_swap (strand_ne_strandSucc r), Units.neg_smul, one_smul]
  | one => simp
  | mul u v hu hv =>
    rw [Equiv.Perm.coe_mul, ← rename_rename, hu, hv, Equiv.Perm.sign_mul, mul_smul]

/-- The longest divided difference kills every polynomial fixed by a transposition of two
variables. -/
theorem demazurePerm_revPerm_eq_zero_of_rename_swap {i j : Fin n} (hij : i ≠ j)
    {f : MvPolynomial (Fin n) R} (hf : rename (Equiv.swap i j) f = f) :
    demazurePerm R Fin.revPerm f = 0 := by
  have hn : 0 < n - 1 := by
    have := Fin.val_ne_of_ne hij
    omega
  let r : Fin (n - 1) := ⟨0, hn⟩
  -- Conjugating `i, j` to adjacent positions, the renamed polynomial is killed by `∂_r`.
  obtain ⟨σ, hσ⟩ := isConj_iff.1 (Equiv.Perm.isConj_swap hij (strand_ne_strandSucc r))
  have hconj : Equiv.swap (strand r) (strandSucc r) * σ = σ * Equiv.swap i j := by
    rw [← hσ, inv_mul_cancel_right]
  have hfix : rename (Equiv.swap (strand r) (strandSucc r)) (rename σ f) = rename σ f := by
    rw [rename_rename, ← Equiv.Perm.coe_mul, hconj, Equiv.Perm.coe_mul, ← rename_rename, hf]
  have hzero : demazurePerm R Fin.revPerm (rename σ f) = 0 := by
    rw [demazurePerm_revPerm_eq_mul r, mul_apply_eq_comp, demazureSymmetric_apply,
      (demazure_eq_zero_iff _).2 hfix, map_zero]
  rwa [demazurePerm_revPerm_rename, smul_eq_zero_iff_eq] at hzero

/-- The longest divided difference kills every monomial with a repeated exponent. -/
theorem demazurePerm_revPerm_prod_X_pow_eq_zero {e : Fin n → ℕ}
    (he : ¬Function.Injective e) :
    demazurePerm R Fin.revPerm (∏ i, (X i : MvPolynomial (Fin n) R) ^ e i) = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, e i = e j ∧ i ≠ j := by
    simpa [Function.Injective] using he
  refine demazurePerm_revPerm_eq_zero_of_rename_swap hne ?_
  simp only [map_prod, map_pow, rename_X]
  refine Fintype.prod_equiv (Equiv.swap i j) _ _ fun k ↦ ?_
  congr 1
  rw [Equiv.swap_apply_def]
  split_ifs with h₁ h₂
  · rw [h₁, hij]
  · rw [h₂, hij]
  · rfl

/-! ### The Gram matrix of the Artin monomials -/

/-- The sum of the staircase exponents is the sum of the first `n` natural numbers. -/
private theorem sum_staircase :
    ∑ i : Fin n, (n - (i.val + 1)) = ∑ i ∈ Finset.range n, i := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ n - (i + 1)) n, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  omega

/-- Distinct exponents have at least the staircase degree. -/
private theorem sum_staircase_le_sum {e : Fin n → ℕ} (he : Function.Injective e) :
    ∑ i : Fin n, (n - (i.val + 1)) ≤ ∑ i, e i := by
  have h := Finset.sum_range_card_le_sum (Finset.univ.image e)
  rwa [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin,
    Finset.sum_image fun _ _ _ _ h ↦ he h, ← sum_staircase] at h

/-- Distinct exponents of exactly the staircase degree are all smaller than `n`. -/
private theorem lt_of_sum_le_sum_staircase {e : Fin n → ℕ} (he : Function.Injective e)
    (hsum : ∑ i, e i ≤ ∑ i : Fin n, (n - (i.val + 1))) (i : Fin n) : e i < n := by
  by_contra! hi
  have h := Finset.sum_range_card_lt_sum (Finset.mem_image_of_mem e (Finset.mem_univ i))
    (by rwa [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin])
  rw [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin,
    Finset.sum_image fun _ _ _ _ h ↦ he h, ← sum_staircase] at h
  omega

/-- The exponent of `x^a x^{δ - b}` in the Gram matrix of the Artin monomials. -/
private def gramExponent (a b : ArtinExponent n) (i : Fin n) : ℕ :=
  a i + (n - i.val - (b i + 1))

/-- The degree followed by reverse lexicographic order, in which the Gram matrix of the Artin
monomials is lower unitriangular. -/
private def gramKey (a : ArtinExponent n) : ℕ ×ₗ (Lex (ArtinExponent n))ᵒᵈ :=
  toLex (∑ i, (a i : ℕ), OrderDual.toDual (toLex a))

private theorem gramKey_injective : Function.Injective (gramKey (n := n)) := by
  intro a b h
  simpa [gramKey] using congrArg (fun k ↦ ofLex (OrderDual.ofDual (ofLex k).2)) h

private theorem gramExponent_self (a : ArtinExponent n) (i : Fin n) :
    gramExponent a a i = n - (i.val + 1) := by
  have := (a i).isLt
  simp only [gramExponent]
  omega

/-- Adding the exponents of `x^b` to those of `x^a x^{δ - b}` gives those of `x^a x^δ`. -/
private theorem sum_gramExponent_add (a b : ArtinExponent n) :
    ∑ i, gramExponent a b i + ∑ i, (b i : ℕ) =
      ∑ i, (a i : ℕ) + ∑ i : Fin n, (n - (i.val + 1)) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := (b i).isLt
  simp only [gramExponent]
  omega

/-- Below the diagonal for `gramKey`, the Gram exponent has a repeated entry. -/
private theorem not_injective_gramExponent {a b : ArtinExponent n}
    (hab : gramKey a < gramKey b) : ¬Function.Injective (gramExponent a b) := by
  intro he
  have hsum := sum_gramExponent_add a b
  have hle := sum_staircase_le_sum he
  rw [gramKey, gramKey, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual] at hab
  rcases hab with hlt | ⟨heq, r, hr, hlt⟩
  · omega
  · -- Same degree: the exponents are a permutation of the staircase, and position `r` collides.
    simp only [Pi.toLex_apply] at hr hlt
    have hbound := lt_of_sum_le_sum_staircase he (by omega)
    have hbr := hbound r
    have : (b r : ℕ) < a r := hlt
    have := (b r).isLt
    simp only [gramExponent] at hbr
    let s : Fin n := ⟨n - 1 - gramExponent a b r, by omega⟩
    have hsr : s < r := by
      simp only [s, Fin.lt_def, gramExponent]
      omega
    have hs := congrArg Fin.val (hr s hsr)
    have hs' := (b s).isLt
    have hcoll : gramExponent a b s = gramExponent a b r := by
      simp only [gramExponent, s] at hs hs' ⊢
      omega
    exact (Fin.ne_of_lt hsr) (he hcoll)

variable (R n)

/-- The longest divided difference `∂_{w₀}`, as a linear functional over the symmetric
polynomials with values in the symmetric polynomials. -/
def longestDemazure :
    MvPolynomial (Fin n) R →ₗ[symmetricSubalgebra (Fin n) R] symmetricSubalgebra (Fin n) R where
  toFun f := ⟨demazurePerm R Fin.revPerm f, isSymmetric_demazurePerm_revPerm f⟩
  map_add' f g := Subtype.ext (map_add _ f g)
  map_smul' a f := Subtype.ext ((demazurePerm R Fin.revPerm).map_smul a f)

variable {R n}

/-- The value of `longestDemazure` is the longest divided difference. -/
@[simp]
theorem coe_longestDemazure_apply (f : MvPolynomial (Fin n) R) :
    (longestDemazure R n f : MvPolynomial (Fin n) R) = demazurePerm R Fin.revPerm f :=
  (rfl)

/-- The monomials complementary to the Artin monomials: `x^{δ - b}` at `b`. -/
private def complementBasis :
    Basis (ArtinExponent n) (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R) :=
  (artinMonomialBasis R n).reindex (Equiv.piCongrRight fun _ ↦ Fin.revPerm)

private theorem complementBasis_apply (b : ArtinExponent n) :
    complementBasis (R := R) b = ∏ i : Fin n, X i ^ (n - i.val - (b i + 1)) := by
  simp [complementBasis, Equiv.piCongrRight_symm_apply, Fin.val_rev]

/-- The Gram matrix of `(f, g) ↦ ∂_{w₀}(f g)` in the Artin and complementary monomials. -/
private def gramMatrix :
    Matrix (ArtinExponent n) (ArtinExponent n) (symmetricSubalgebra (Fin n) R) :=
  LinearMap.toMatrix₂ (artinMonomialBasis R n) complementBasis
    ((LinearMap.mul (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R)).compr₂
      (longestDemazure R n))

/-- The Gram matrix entry of the Artin monomials against the complementary monomials. -/
private theorem coe_gramMatrix_apply (a b : ArtinExponent n) :
    (gramMatrix (R := R) a b : MvPolynomial (Fin n) R) =
      demazurePerm R Fin.revPerm (∏ i, X i ^ gramExponent a b i) := by
  simp only [gramMatrix, LinearMap.toMatrix₂_apply, LinearMap.compr₂_apply,
    LinearMap.mul_apply', coe_longestDemazure_apply, artinMonomialBasis_apply,
    complementBasis_apply, ← Finset.prod_mul_distrib, ← pow_add, gramExponent]

private theorem det_gramMatrix : (gramMatrix (R := R) (n := n)).det = 1 := by
  -- Reindex along `gramKey`, where the Gram matrix is lower triangular with unit diagonal.
  let e := Equiv.ofInjective _ (gramKey_injective (n := n))
  rw [← Matrix.det_reindex_self e, Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_eq_one fun k _ ↦ Subtype.ext ?_
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, coe_gramMatrix_apply]
    simp only [gramExponent_self, demazurePerm_revPerm_staircase, OneMemClass.coe_one]
  · intro k l hkl
    refine Subtype.ext ?_
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, coe_gramMatrix_apply,
      ZeroMemClass.coe_zero]
    refine demazurePerm_revPerm_prod_X_pow_eq_zero (not_injective_gramExponent ?_)
    rw [OrderDual.toDual_lt_toDual] at hkl
    simpa only [e, Equiv.apply_ofInjective_symm] using Subtype.coe_lt_coe.2 hkl

/-- **The longest divided difference gives a perfect pairing.** Over every commutative ring, the
pairing `(f, g) ↦ ∂_{w₀}(f g)` on polynomials, with values in the symmetric polynomials, is a
perfect pairing of modules over the symmetric polynomials. -/
instance isPerfPair_longestDemazure :
    ((LinearMap.mul (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R)).compr₂
      (longestDemazure R n)).IsPerfPair :=
  Basis.isPerfPair_of_isUnit_det _ _ _ (by
    rw [← gramMatrix, det_gramMatrix]
    exact isUnit_one)

end TauCeti
