/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Factorial

/-!
# The truncated digit space

Let `P_n = (1 - q) ⋯ (1 - q ^ n)` be the factorial polynomials. Every polynomial `g ∈ R[q]` has
a finite factorial expansion `g = ∑_{n < N} a_n P_n + P_N r_N`. Its digits
`a_n = g.factorialDigit n` have degree at most `n`, and they depend only on the class of `g`
modulo `P_N`. Hence the first `N` digits identify `R[q]/(P_N)` with the truncated digit space of
the families `(a_n)_{n < N}` with `deg a_n ≤ n`. Here the digit `a_n` lives in Mathlib's
`R[X]_(n + 1)`, the polynomials of degree less than `n + 1`, and the digit space is
`∀ n : Fin N, R[X]_(n + 1)`.

The monomials `q ^ k`, `k ≤ n`, form a basis of `R[X]_(n + 1)`. Transported to `R[q]/(P_N)`, they
give the digit basis of the classes of `q ^ k P_n`, `k ≤ n < N`. The coordinates of the class of
`g` in this basis are the coefficients of the digits of `g`. Counting the basis, `R[q]/(P_N)` has
rank `1 + 2 + ⋯ + N = N (N + 1) / 2` over a nontrivial ring.

## Main definitions

* `TauCeti.factorialDigitVector R N`: the `R`-linear map sending a polynomial to its first `N`
  factorial digits.
* `TauCeti.factorialDigitEquiv R N`: the `R`-linear equivalence between `R[q]/(P_N)` and the
  truncated digit space.
* `TauCeti.factorialDigitBasis R N`: the digit basis `q ^ k P_n`, `k ≤ n < N`, of `R[q]/(P_N)`.

## Main results

* `TauCeti.ker_factorialDigitVector`: the first `N` digits vanish exactly on the multiples of
  `P_N`.
* `TauCeti.factorialDigitVector_sum_mul_factorialPoly`: the digits of `∑_{n < N} a_n P_n` with
  `deg a_n ≤ n` are the `a_n`. Hence `TauCeti.factorialDigitVector_surjective`.
* `TauCeti.factorialDigitEquiv_mk`, `TauCeti.factorialDigitEquiv_symm_apply`: the equivalence
  sends the class of `g` to its digits, and its inverse sends `(a_n)` to the class of
  `∑_{n < N} a_n P_n`.
* `TauCeti.factorialDigitBasis_apply`, `TauCeti.factorialDigitBasis_repr_mk`: the basis vectors
  are the classes of `q ^ k P_n`, and the coordinates of the class of `g` are the coefficients of
  its digits.
* `TauCeti.instFreeAdjoinRootFactorialPoly`, `TauCeti.instFiniteAdjoinRootFactorialPoly`:
  `R[q]/(P_N)` is a free and finite `R`-module.
* `TauCeti.finrank_adjoinRoot_factorialPoly`: over a nontrivial ring `R[q]/(P_N)` has rank
  `N (N + 1) / 2`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, arXiv:math/0209324v1, the factorial
  presentation (2) in §1, and the unique expansion `a = ∑ a_n g_n` with
  `deg a_n < deg g_{n+1} - deg g_n` in the proof of Lemma 3.1, p. 7.
-/

public section

open Polynomial Finset

namespace TauCeti

variable (R : Type*) [CommRing R]

variable {R} in
/-- A polynomial lies in `R[X]_(n + 1)` exactly when its degree is at most `n`. -/
private theorem mem_degreeLT_succ_iff {n : ℕ} {p : R[X]} : p ∈ R[X]_(n + 1) ↔ p.degree ≤ n := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE]

/-- The factorial digit vector at precision `N`: the first `N` factorial digits `a_n` of a
polynomial, each in the space `R[X]_(n + 1)` of polynomials of degree at most `n`. -/
noncomputable def factorialDigitVector (N : ℕ) : R[X] →ₗ[R] ∀ n : Fin N, R[X]_(n + 1) :=
  LinearMap.pi fun n ↦
    { toFun g := ⟨g.factorialDigit n, mem_degreeLT_succ_iff.2 (degree_factorialDigit_le g n)⟩
      map_add' g h := Subtype.ext (factorialDigit_add g h n)
      map_smul' r g := Subtype.ext (factorialDigit_smul r g n) }

variable {R}

/-- The `n`th entry of the digit vector of `g` is the `n`th factorial digit of `g`. -/
@[simp]
theorem coe_factorialDigitVector_apply (N : ℕ) (g : R[X]) (n : Fin N) :
    (factorialDigitVector R N g n : R[X]) = g.factorialDigit n :=
  (rfl)

/-- The first `N` factorial digits vanish exactly on the multiples of `P_N`. -/
theorem ker_factorialDigitVector (N : ℕ) :
    LinearMap.ker (factorialDigitVector R N) =
      (Ideal.span {factorialPoly R N}).restrictScalars R := by
  ext g
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
  constructor
  · intro h
    have hd (n : ℕ) (hn : n ∈ range N) : g.factorialDigit n * factorialPoly R n = 0 := by
      have := congr_arg Subtype.val (congr_fun h ⟨n, mem_range.1 hn⟩)
      simp only [coe_factorialDigitVector_apply, Pi.zero_apply, ZeroMemClass.coe_zero] at this
      rw [this, zero_mul]
    have hg := sum_factorialDigit_mul_add_mul_factorialResidual g N
    rw [Finset.sum_eq_zero hd, zero_add] at hg
    exact ⟨_, hg.symm⟩
  · rintro ⟨c, rfl⟩
    funext n
    refine Subtype.ext ?_
    rw [coe_factorialDigitVector_apply, ← zero_add (factorialPoly R N * c),
      factorialDigit_add_factorialPoly_mul _ _ n.isLt, factorialDigit_zero]
    simp

/-- **Digit extraction after reconstruction.** The first `N` factorial digits of
`∑_{n < N} a_n P_n`, with `deg a_n ≤ n`, are the `a_n`. -/
theorem factorialDigitVector_sum_mul_factorialPoly (N : ℕ) (a : ∀ n : Fin N, R[X]_(n + 1)) :
    factorialDigitVector R N (∑ n : Fin N, (a n : R[X]) * factorialPoly R n) = a := by
  -- The digits as a family indexed by `ℕ`, zero from `N` on.
  let a' (i : ℕ) : R[X] := if h : i < N then a ⟨i, h⟩ else 0
  have ha' (i : ℕ) (hi : i < N) : (a' i).degree ≤ i := by
    simpa [a', hi] using mem_degreeLT_succ_iff.1 (a ⟨i, hi⟩).property
  have hsum : ∑ n : Fin N, (a n : R[X]) * factorialPoly R n =
      ∑ i ∈ range N, a' i * factorialPoly R i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ a' i * factorialPoly R i)]
    simp [a']
  funext n
  refine Subtype.ext ?_
  rw [coe_factorialDigitVector_apply, hsum, factorialDigit_sum_mul_factorialPoly ha']
  simp [a']

/-- Every family of polynomials `a_n` with `deg a_n ≤ n`, `n < N`, is the family of the first `N`
factorial digits of a polynomial. -/
theorem factorialDigitVector_surjective (N : ℕ) :
    Function.Surjective (factorialDigitVector R N) :=
  fun a ↦ ⟨_, factorialDigitVector_sum_mul_factorialPoly N a⟩

variable (R) in
/-- **The truncated digit space.** `R[q]/(P_N)` is `R`-linearly equivalent to the families of
polynomials `a_n` with `deg a_n ≤ n`, `n < N`: the class of `g` goes to its first `N` factorial
digits. -/
noncomputable def factorialDigitEquiv (N : ℕ) :
    AdjoinRoot (factorialPoly R N) ≃ₗ[R] ∀ n : Fin N, R[X]_(n + 1) :=
  (Submodule.Quotient.restrictScalarsEquiv R (Ideal.span {factorialPoly R N})).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (ker_factorialDigitVector (R := R) N).symm ≪≫ₗ
    (factorialDigitVector R N).quotKerEquivOfSurjective (factorialDigitVector_surjective N)

/-- The digit equivalence sends the class of `g` to the first `N` factorial digits of `g`. -/
@[simp]
theorem factorialDigitEquiv_mk (N : ℕ) (g : R[X]) :
    factorialDigitEquiv R N (AdjoinRoot.mk _ g) = factorialDigitVector R N g := by
  -- Unfold `factorialDigitEquiv`. `AdjoinRoot.mk` is by definition the quotient map
  -- `Submodule.Quotient.mk` of `(P_N)`, which each of the three equivalences carries along.
  change ((Submodule.Quotient.restrictScalarsEquiv R (Ideal.span {factorialPoly R N})).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (ker_factorialDigitVector (R := R) N).symm ≪≫ₗ
    (factorialDigitVector R N).quotKerEquivOfSurjective (factorialDigitVector_surjective N))
      (Submodule.Quotient.mk g) = _
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The inverse of the digit equivalence sends `(a_n)_{n < N}` to the class of
`∑_{n < N} a_n P_n`. -/
@[simp]
theorem factorialDigitEquiv_symm_apply (N : ℕ) (a : ∀ n : Fin N, R[X]_(n + 1)) :
    (factorialDigitEquiv R N).symm a =
      AdjoinRoot.mk _ (∑ n : Fin N, (a n : R[X]) * factorialPoly R n) := by
  rw [LinearEquiv.symm_apply_eq, factorialDigitEquiv_mk, factorialDigitVector_sum_mul_factorialPoly]

variable (R) in
/-- The digit basis of `R[q]/(P_N)`: the classes of `q ^ k P_n`, `k ≤ n < N`
(`factorialDigitBasis_apply`), the monomial bases of the digits transported by
`factorialDigitEquiv`. -/
noncomputable def factorialDigitBasis (N : ℕ) :
    Module.Basis (Σ n : Fin N, Fin (n + 1)) R (AdjoinRoot (factorialPoly R N)) :=
  (Pi.basis fun n : Fin N ↦ degreeLT.basis R (n + 1)).map (factorialDigitEquiv R N).symm

/-- The digit basis vector of index `(n, k)` is the class of `q ^ k P_n`. -/
@[simp]
theorem factorialDigitBasis_apply (N : ℕ) (n : Fin N) (k : Fin (n + 1)) :
    factorialDigitBasis R N ⟨n, k⟩ = AdjoinRoot.mk _ (X ^ (k : ℕ) * factorialPoly R n) := by
  rw [factorialDigitBasis, Module.Basis.map_apply, LinearEquiv.symm_apply_eq,
    factorialDigitEquiv_mk, Pi.basis_apply]
  funext m
  refine Subtype.ext ?_
  have hk : (X ^ (k : ℕ) : R[X]).degree ≤ (n : ℕ) :=
    (degree_X_pow_le _).trans (by exact_mod_cast Nat.lt_succ_iff.1 k.isLt)
  rw [coe_factorialDigitVector_apply, factorialDigit_mul_factorialPoly hk]
  rcases eq_or_ne m n with rfl | hmn
  · simp
  · simp [Pi.single_eq_of_ne hmn, Fin.val_ne_of_ne hmn]

/-- The coordinate of index `(n, k)` of the class of `g` in the digit basis is the coefficient of
`q ^ k` in its `n`th factorial digit. -/
@[simp]
theorem factorialDigitBasis_repr_mk (N : ℕ) (g : R[X]) (n : Fin N) (k : Fin (n + 1)) :
    (factorialDigitBasis R N).repr (AdjoinRoot.mk _ g) ⟨n, k⟩ = (g.factorialDigit n).coeff k := by
  simp [factorialDigitBasis]

/-- `R[q]/(P_N)` is a free `R`-module. -/
instance instFreeAdjoinRootFactorialPoly (N : ℕ) : Module.Free R (AdjoinRoot (factorialPoly R N)) :=
  .of_basis (factorialDigitBasis R N)

/-- `R[q]/(P_N)` is a finite `R`-module. -/
instance instFiniteAdjoinRootFactorialPoly (N : ℕ) :
    Module.Finite R (AdjoinRoot (factorialPoly R N)) :=
  .of_basis (factorialDigitBasis R N)

/-- Over a nontrivial ring `R[q]/(P_N)` has rank `1 + 2 + ⋯ + N = N (N + 1) / 2`. -/
theorem finrank_adjoinRoot_factorialPoly [Nontrivial R] (N : ℕ) :
    Module.finrank R (AdjoinRoot (factorialPoly R N)) = N * (N + 1) / 2 := by
  -- Twice `1 + 2 + ⋯ + N` is `N (N + 1)`.
  have h : N * (N + 1) = (∑ n ∈ range N, (n + 1)) * 2 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, add_mul (∑ n ∈ range N, (n + 1)), ← ih]
      ring
  rw [Module.finrank_eq_card_basis (factorialDigitBasis R N), Fintype.card_sigma,
    Nat.div_eq_of_eq_mul_left two_pos h]
  simp [Fin.sum_univ_eq_sum_range (fun n ↦ n + 1) N]

end TauCeti
