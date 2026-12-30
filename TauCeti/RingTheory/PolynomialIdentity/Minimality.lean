/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialIdentity.GrassmannMatrix
public import TauCeti.RingTheory.PolynomialIdentity.StandardPolynomial
import TauCeti.Data.Matrix.ListProd
import TauCeti.RingTheory.PolynomialIdentity.AmitsurLevitzki
import TauCeti.RingTheory.PolynomialIdentity.Multilinearization

/-!
# Minimality of the degree `2n` in the Amitsur–Levitzki theorem

The standard polynomial `S_{2n}` is a polynomial identity of the `n × n` matrices over a commutative
ring. We prove that no nonzero noncommutative polynomial of smaller degree is one, and that `S_m` is
an identity of the `n × n` matrices over a nontrivial commutative ring exactly when `m ≥ 2n`.

The *staircase lemma* evaluates a multilinear polynomial of degree `d < 2n` on the first `d` of
the matrix units
`e₀₀, e₀₁, e₁₁, e₁₂, …, e_{n-1,n-1}`.
Their product in this order is a matrix unit (the identity matrix for `d = 0`), while their product
in any other order vanishes. Substituting them for the letters in the order given by a permutation
`τ` therefore isolates the coefficient of `τ`. This works for matrices over any `R`-algebra `A`,
commutative or not, and shows that the coefficients of a multilinear identity of degree `d < 2n`
vanish in `A`. They vanish in `R` when `A` is a faithful `R`-algebra, for instance `A = R`.

A nonzero identity of any shape yields a nonzero multilinear identity of the same degree, so the
bound holds for all identities. The coefficient ring is arbitrary: it may be a finite field, over
which a nonzero polynomial in commuting variables can vanish at every point.

## Main statements

* `TauCeti.algebraMap_eq_zero_of_isPolynomialIdentity_multilinearPolynomial` and
  `TauCeti.eq_zero_of_isPolynomialIdentity_multilinearPolynomial`: the staircase lemma.
* `TauCeti.not_isPolynomialIdentity_of_totalDegree_lt`: no nonzero polynomial of degree less than
  `2n` is an identity of the `n × n` matrices over a faithful algebra.
* `TauCeti.two_mul_card_le_of_isPolynomialIdentity_standardPolynomial`: if `S_m` is an identity of
  the `n × n` matrices over a nontrivial algebra, then `2n ≤ m`.
* `TauCeti.isPolynomialIdentity_standardPolynomial_iff`: over a nontrivial commutative algebra,
  `S_m` is an identity of the `n × n` matrices if and only if `2n ≤ m`.
* `TauCeti.forall_grassmannMatrix_pow_eq_zero_iff`: over a nontrivial commutative ring, the `k`-th
  power of the Grassmann matrix of every family of `m` matrices of size `n × n` vanishes if and only
  if `2n ≤ k` or `m < k`.

## References

* A. S. Amitsur and J. Levitzki, *Minimal identities for algebras*, Proc. Amer. Math. Soc. 1
  (1950), 449–463.
* R. Bezrukavnikov, *Noncommutative algebra*, lecture notes, MIT 18.706, Spring 2023,
  Lecture 22, Theorem 22.9 and Lemma 22.10, p. 64.
-/

public section

open Equiv FreeAlgebra

namespace TauCeti

/-- The staircase units `u_k = e_{⌊k/2⌋,⌊(k+1)/2⌋}` compose in one order only: if the column of
`u_{σ i}` is the row of `u_{σ (i+1)}` for every `i`, then `σ` is the identity. -/
private theorem perm_eq_one_of_forall_succ_div_two_eq {d : ℕ} (σ : Perm (Fin d))
    (h : ∀ (i : ℕ) (hi : i + 1 < d),
      ((σ ⟨i, by omega⟩ : ℕ) + 1) / 2 = (σ ⟨i + 1, hi⟩ : ℕ) / 2) : σ = 1 := by
  cases d with
  | zero => exact Subsingleton.elim _ _
  | succ d =>
    refine DFunLike.coe_injective (StrictMono.eq_id (Fin.strictMono_iff_lt_succ.2 fun i => ?_))
    have hne : (σ i.castSucc : ℕ) ≠ σ i.succ :=
      Fin.val_injective.ne (σ.injective.ne i.castSucc_lt_succ.ne)
    have hdiv : ((σ i.castSucc : ℕ) + 1) / 2 = (σ i.succ : ℕ) / 2 := h i (by omega)
    rw [Fin.lt_def]
    omega

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
  {A : Type*} [Ring A] [Algebra R A] {d m : ℕ}

/-- **Staircase lemma.** If a multilinear polynomial of degree `d < 2n` with coefficients in `R`
is a polynomial identity of the `n × n` matrices over an `R`-algebra `A`, then all of its
coefficients vanish in `A`. -/
theorem algebraMap_eq_zero_of_isPolynomialIdentity_multilinearPolynomial
    (hd : d < 2 * Fintype.card n) {α : Perm (Fin d) → R}
    (h : (multilinearPolynomial α).IsPolynomialIdentity (Matrix n n A)) (τ : Perm (Fin d)) :
    algebraMap R A (α τ) = 0 := by
  -- The staircase unit `u_k` is the matrix unit at `(p k, p (k + 1))`; put `u_k` for `x_{τ k}`.
  let p (k : Fin (d + 1)) : n := (Fintype.equivFin n).symm ⟨k / 2, by omega⟩
  have hp {k l : Fin (d + 1)} (hkl : p k = p l) : (k : ℕ) / 2 = l / 2 :=
    Fin.val_eq_of_eq ((Fintype.equivFin n).symm.injective hkl)
  have key := h.lift_eq_zero fun j =>
    Matrix.single (p (τ.symm j).castSucc) (p (τ.symm j).succ) (1 : A)
  rw [lift_multilinearPolynomial, Finset.sum_eq_single τ] at key
  · -- The word of `τ` is the product along the path `p`.
    have hentry := congrFun₂ key (p 0) (p (Fin.last d))
    simpa [Matrix.prod_ofFn_single_path_apply p fun _ => (1 : A),
      Algebra.algebraMap_eq_smul_one] using hentry
  · -- The word of any other permutation vanishes.
    intro σ _ hσ
    refine smul_eq_zero_of_right _ (of_not_not fun hne => hσ ?_)
    have hone := perm_eq_one_of_forall_succ_div_two_eq (σ.trans τ.symm) fun i hi =>
      hp (Matrix.col_eq_row_of_prod_ofFn_single_ne_zero hne hi)
    ext i : 1
    simpa [Equiv.symm_apply_eq] using DFunLike.congr_fun hone i
  · simp

/-- **Staircase lemma** over a faithful algebra, for instance over `R` itself: no nonzero
multilinear polynomial of degree `d < 2n` with coefficients in `R` is a polynomial identity of the
`n × n` matrices over a faithful `R`-algebra `A`. -/
theorem eq_zero_of_isPolynomialIdentity_multilinearPolynomial [FaithfulSMul R A]
    (hd : d < 2 * Fintype.card n) {α : Perm (Fin d) → R}
    (h : (multilinearPolynomial α).IsPolynomialIdentity (Matrix n n A)) : α = 0 :=
  funext fun τ => (FaithfulSMul.algebraMap_eq_zero_iff R A).1
    (algebraMap_eq_zero_of_isPolynomialIdentity_multilinearPolynomial hd h τ)

/-- **Minimality of the degree `2n`.** No nonzero noncommutative polynomial with coefficients in `R`
and total degree less than `2n` is a polynomial identity of the `n × n` matrices over a faithful
`R`-algebra `A`, commutative or not, for instance over `R` itself. -/
theorem not_isPolynomialIdentity_of_totalDegree_lt [FaithfulSMul R A] {X : Type*}
    {f : FreeAlgebra R X} (hf : f ≠ 0) (hd : f.totalDegree < 2 * Fintype.card n) :
    ¬ f.IsPolynomialIdentity (Matrix n n A) := fun h =>
  have ⟨_, hα, hid⟩ := exists_multilinearPolynomial_of_isPolynomialIdentity hf h
  hα (eq_zero_of_isPolynomialIdentity_multilinearPolynomial hd hid)

/-- If the standard polynomial `S_m` is a polynomial identity of the `n × n` matrices over a
nontrivial algebra, commutative or not, then `m ≥ 2n`. -/
theorem two_mul_card_le_of_isPolynomialIdentity_standardPolynomial [Nontrivial A]
    (h : (standardPolynomial R m).IsPolynomialIdentity (Matrix n n A)) :
    2 * Fintype.card n ≤ m := by
  by_contra! hm
  rw [standardPolynomial_eq_multilinearPolynomial] at h
  simpa using algebraMap_eq_zero_of_isPolynomialIdentity_multilinearPolynomial hm h 1

/-- **Which standard polynomials are identities of matrices.** Over a nontrivial commutative
`R`-algebra `C`, the standard polynomial `S_m` with coefficients in `R` is a polynomial identity of
the `n × n` matrices if and only if `m ≥ 2n`. -/
@[simp]
theorem isPolynomialIdentity_standardPolynomial_iff {C : Type*} [CommRing C] [Algebra R C]
    [Nontrivial C] :
    (standardPolynomial R m).IsPolynomialIdentity (Matrix n n C) ↔ 2 * Fintype.card n ≤ m :=
  ⟨two_mul_card_le_of_isPolynomialIdentity_standardPolynomial,
    isPolynomialIdentity_standardPolynomial_of_two_mul_le⟩

/-- **Which powers of Grassmann matrices vanish.** Over a nontrivial commutative ring, the `k`-th
power of the Grassmann matrix of every family of `m` matrices of size `n × n` is zero if and only if
`k ≥ 2n` or `k > m`. For `m ≥ 2n - 1`, the largest nilpotency index is therefore `2n`. -/
theorem forall_grassmannMatrix_pow_eq_zero_iff {C : Type*} [CommRing C] [Nontrivial C] {k : ℕ} :
    (∀ x : Fin m → Matrix n n C, grassmannMatrix x ^ k = 0) ↔
      2 * Fintype.card n ≤ k ∨ m < k := by
  refine ⟨fun h => or_iff_not_imp_right.2 fun hk => ?_, fun h x => h.elim
    (grassmannMatrix_pow_eq_zero_of_two_mul_le x) (grassmannMatrix_pow_eq_zero_of_lt x)⟩
  -- Extend a family of `k` matrices to `m ≥ k` matrices, and restrict to the first `k` of them.
  refine two_mul_card_le_of_isPolynomialIdentity_standardPolynomial (R := C) (A := C)
    (FreeAlgebra.isPolynomialIdentity_iff.2 fun y => ?_)
  let f : Fin k ↪o Fin m := Fin.castLEOrderEmb (not_lt.1 hk)
  simpa [Function.extend_comp f.injective] using
    (grassmannMatrix_pow_eq_zero_iff _ k).1 (h (Function.extend f y 0)) f

end TauCeti
