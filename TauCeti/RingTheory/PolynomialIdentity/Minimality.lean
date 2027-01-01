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
`τ` therefore isolates the coefficient of `τ`. In particular `S_{2n-1}` takes the value `e_{0,n-1}`
on the whole staircase. This works for matrices over any `R`-algebra `A`,
commutative or not, and shows that the coefficients of a multilinear identity of degree `d < 2n`
vanish in `A`. They vanish in `R` when `A` is a faithful `R`-algebra, for instance `A = R`.

A nonzero identity of any shape yields a nonzero multilinear identity of the same degree, so the
bound holds for all identities. The coefficient ring is arbitrary: it may be a finite field, over
which a nonzero polynomial in commuting variables can vanish at every point.

## Main statements

* `TauCeti.lift_multilinearPolynomial_single_path` and
  `TauCeti.lift_standardPolynomial_single_path`: the values of multilinear and of standard
  polynomials on the matrix units along a staircase.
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

variable {n : Type*} [Fintype n] [DecidableEq n] {d m : ℕ}

/-- **The value of a multilinear polynomial on a staircase.** Let `p` be a path of indices in which
only the points at `2k` and `2k + 1` may coincide, for instance `0, 0, 1, 1, 2, 2, …`. Substitute
the matrix units along `p` for the letters `x_{τ 0}, x_{τ 1}, …`. Every word but that of `τ`
vanishes, so the value is the coefficient of `τ` times the product of the units along `p`. -/
theorem lift_multilinearPolynomial_single_path {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {p : Fin (d + 1) → n}
    (hp : ∀ k l, p k = p l → (k : ℕ) / 2 = l / 2) (α : Perm (Fin d) → R) (τ : Perm (Fin d)) :
    lift R (fun j => Matrix.single (p (τ.symm j).castSucc) (p (τ.symm j).succ) (1 : A))
        (multilinearPolynomial α) =
      α τ • (List.ofFn fun i => Matrix.single (p i.castSucc) (p i.succ) (1 : A)).prod := by
  rw [lift_multilinearPolynomial, Finset.sum_eq_single τ]
  · simp
  · -- The word of any other permutation vanishes.
    intro σ _ hσ
    refine smul_eq_zero_of_right _ (of_not_not fun hne => hσ ?_)
    exact Equiv.trans_eq_refl_iff_eq_symm.1
      ((Matrix.prod_ofFn_single_perm_ne_zero_iff hp (fun _ => 1) (σ.trans τ.symm)).1 hne).1
  · simp

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- **The value of a standard polynomial on a staircase.** On the matrix units along a path
`p₀ → ⋯ → p_{d+1}` in which only the points at `2k` and `2k + 1` may coincide, the standard
polynomial `S_{d+1}` takes the value `e_{p₀,p_{d+1}}`. -/
theorem lift_standardPolynomial_single_path {p : Fin (d + 2) → n}
    (hp : ∀ k l, p k = p l → (k : ℕ) / 2 = l / 2) :
    lift R (fun j => Matrix.single (p j.castSucc) (p j.succ) (1 : A))
        (standardPolynomial R (d + 1)) =
      Matrix.single (p 0) (p (Fin.last (d + 1))) 1 := by
  have h := lift_multilinearPolynomial_single_path (A := A) hp
    (fun σ => ((Perm.sign σ : ℤ) : R)) (Equiv.refl _)
  rw [← standardPolynomial_eq_multilinearPolynomial, Matrix.prod_ofFn_single_path] at h
  simpa using h

/-- **Staircase lemma.** If a multilinear polynomial of degree `d < 2n` with coefficients in `R`
is a polynomial identity of the `n × n` matrices over an `R`-algebra `A`, then all of its
coefficients vanish in `A`. -/
theorem algebraMap_eq_zero_of_isPolynomialIdentity_multilinearPolynomial
    (hd : d < 2 * Fintype.card n) {α : Perm (Fin d) → R}
    (h : (multilinearPolynomial α).IsPolynomialIdentity (Matrix n n A)) (τ : Perm (Fin d)) :
    algebraMap R A (α τ) = 0 := by
  let p (k : Fin (d + 1)) : n := (Fintype.equivFin n).symm ⟨k / 2, by omega⟩
  have hp (k l : Fin (d + 1)) (hkl : p k = p l) : (k : ℕ) / 2 = l / 2 :=
    Fin.val_eq_of_eq ((Fintype.equivFin n).symm.injective hkl)
  have hentry := congrFun₂ ((lift_multilinearPolynomial_single_path hp α τ).symm.trans
    (h.lift_eq_zero _)) (p 0) (p (Fin.last d))
  simpa [Matrix.prod_ofFn_single_path_apply p fun _ => (1 : A),
    Algebra.algebraMap_eq_smul_one] using hentry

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
