/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Bernstein
public import TauCeti.Algebra.Polynomial.Coeff.IntervalSignVariations
public import TauCeti.Algebra.Polynomial.LinearFactor.Basic

/-!
# The Bernstein basis of an interval

For `a ≠ b` in a field `K`, the Bernstein polynomials of degree `n` for the interval `[a, b]` are
`C(n, i) (X - a) ^ i (b - X) ^ (n - i) / (b - a) ^ n` for `i ≤ n`. They are Mathlib's
`bernsteinPolynomial K n i` composed with the affine map `(X - a) / (b - a)`, which sends `a` to
`0` and `b` to `1` (and, over an ordered field with `a < b`, the interval `[a, b]` onto `[0, 1]`),
and in characteristic zero they form a basis of the polynomials of degree at most `n`. The
coefficients of a polynomial in this basis are its *Bernstein coefficients* on `[a, b]`; over an
ordered field their sign variations bound the number of roots in `(a, b)`, counted with
multiplicity in `Polynomial.roots`, which is what makes them the basic tool of real root isolation
by bisection.

The homogeneous substitution `Polynomial.homogSubst` of degree `n` along the matrix
`!![b, a; 1, 1]` sends `p` to `∑ᵢ pᵢ (b y + a) ^ i (y + 1) ^ (n - i)`, which is
`(y + 1) ^ n p((b y + a) / (y + 1))` wherever `y + 1 ≠ 0`. For `a ≠ b` it sends the Bernstein
polynomial of index `i` to `C(n, i) yⁱ` (`homogSubst_bernsteinBasis`). For `a ≠ b` the matrix is
invertible, so the substitution is injective on polynomials of degree at most `n`; in
characteristic zero the binomial coefficients `C(n, i)`, `i ≤ n`, are moreover nonzero, so the
Bernstein coefficients exist and are unique.

## Main definitions and results

* `TauCeti.Polynomial.bernsteinBasis n a b i`: the Bernstein polynomial of degree `n` and index
  `i` for the interval `[a, b]`.
* `TauCeti.Polynomial.bernsteinBasis_eq_comp`: for `a ≠ b` it is `bernsteinPolynomial K n i`
  composed with `(X - a) / (b - a)`.
* `TauCeti.Polynomial.homogSubst_bernsteinBasis`: for `a ≠ b`, the substitution along
  `!![b, a; 1, 1]` sends it to `C(n, i) Xⁱ`.
* `TauCeti.Polynomial.existsUnique_eq_sum_bernsteinBasis`: in characteristic zero and for `a ≠ b`,
  every polynomial of degree at most `n` has exactly one family of Bernstein coefficients of
  degree `n`.
* `Polynomial.intervalSignVariations_eq_signVariations_of_eq_sum`: over an ordered field and for
  `a ≠ b`, the Descartes bound `Polynomial.intervalSignVariations f a b` is the number of sign
  variations of the Bernstein coefficients of `f` of degree `natDegree f` on `[a, b]`.
* `TauCeti.Polynomial.countP_roots_sum_bernsteinBasis_le`: over an ordered field, a polynomial with
  Bernstein coefficients `c₀, …, cₙ` of any degree `n` on `[a, b]` has at most as many roots in
  `(a, b)`, counted with multiplicity in `Polynomial.roots`, as `c₀, …, cₙ` has sign variations.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][BPR2006],
  Notation 10.25, Corollary 10.29 and Proposition 10.27.
-/

public section

open Polynomial

namespace TauCeti.Polynomial

variable {K : Type*} [Field K]

/-- The *Bernstein polynomial* of degree `n` and index `i` for the interval `[a, b]`:
`C(n, i) (X - a) ^ i (b - X) ^ (n - i) / (b - a) ^ n`. It is zero for `i > n`, and also for
`a = b` and `n ≥ 1`, by the convention `x / 0 = 0`. -/
noncomputable def bernsteinBasis (n : ℕ) (a b : K) (i : ℕ) : K[X] :=
  C ((n.choose i : K) / (b - a) ^ n) * (X - C a) ^ i * (C b - X) ^ (n - i)

/-- Unfolding the Bernstein polynomial of degree `n` and index `i` for `[a, b]`. -/
theorem bernsteinBasis_def (n : ℕ) (a b : K) (i : ℕ) :
    bernsteinBasis n a b i =
      C ((n.choose i : K) / (b - a) ^ n) * (X - C a) ^ i * (C b - X) ^ (n - i) :=
  (rfl)

/-- The Bernstein polynomials of index above the degree vanish. -/
@[simp]
theorem bernsteinBasis_eq_zero_of_lt {n i : ℕ} (h : n < i) (a b : K) :
    bernsteinBasis n a b i = 0 := by
  simp [bernsteinBasis, Nat.choose_eq_zero_of_lt h]

/-- The Bernstein polynomials of degree `n` have degree at most `n`. -/
theorem natDegree_bernsteinBasis_le (n : ℕ) (a b : K) (i : ℕ) :
    (bernsteinBasis n a b i).natDegree ≤ n := by
  rcases lt_or_ge n i with h | h
  · simp [bernsteinBasis_eq_zero_of_lt h]
  · unfold bernsteinBasis
    grw [natDegree_mul_le, natDegree_C_mul_le, natDegree_pow_le, natDegree_pow_le,
      natDegree_X_sub_C_le, (natDegree_C_sub_X b).le]
    omega

/-- For `a ≠ b`, the Bernstein polynomial for `[a, b]` is Mathlib's `bernsteinPolynomial`
composed with the affine map `(X - a) / (b - a)`, which sends `a` to `0` and `b` to `1`. -/
theorem bernsteinBasis_eq_comp (n : ℕ) {a b : K} (hab : a ≠ b) (i : ℕ) :
    bernsteinBasis n a b i =
      (bernsteinPolynomial K n i).comp (C (b - a)⁻¹ * (X - C a)) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rcases lt_or_ge n i with h | h
  · simp [bernsteinBasis_eq_zero_of_lt h, bernsteinPolynomial.eq_zero_of_lt K h]
  · have h0 : (C (b - a)⁻¹ : K[X]) * C (b - a) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ hba, C_1]
    have h1 : (1 : K[X]) - C (b - a)⁻¹ * (X - C a) = C (b - a)⁻¹ * (C b - X) := by
      rw [← h0, C_sub]
      ring
    have h2 : (C ((n.choose i : K) / (b - a) ^ n) : K[X]) =
        (n.choose i : K[X]) * (C (b - a)⁻¹ ^ i * C (b - a)⁻¹ ^ (n - i)) := by
      rw [← pow_add, Nat.add_sub_cancel' h]
      simp [div_eq_mul_inv, ← inv_pow]
    simp only [bernsteinBasis, bernsteinPolynomial, mul_comp, pow_comp, sub_comp, X_comp,
      one_comp, natCast_comp, h1, h2, mul_pow]
    ring

/-- On `[0, 1]` the Bernstein polynomials are Mathlib's `bernsteinPolynomial`. -/
@[simp]
theorem bernsteinBasis_zero_one (n i : ℕ) :
    bernsteinBasis n (0 : K) 1 i = bernsteinPolynomial K n i := by
  simp [bernsteinBasis_eq_comp n zero_ne_one]

/-- For `a ≠ b`, the substitution of degree `n` along `!![b, a; 1, 1]`,
`p ↦ ∑ᵢ pᵢ (b X + a) ^ i (X + 1) ^ (n - i)`, sends the Bernstein polynomial of degree `n` and
index `i` for `[a, b]` to `C(n, i) Xⁱ`. -/
theorem homogSubst_bernsteinBasis (n : ℕ) {a b : K} (hab : a ≠ b) (i : ℕ) :
    (bernsteinBasis n a b i).homogSubst n !![b, a; 1, 1] = C (n.choose i : K) * X ^ i := by
  rcases lt_or_ge n i with h | h
  · simp [bernsteinBasis_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt h]
  obtain ⟨j, rfl⟩ : ∃ j, n = i + j := ⟨n - i, by omega⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h1 : (X - C a).homogSubst 1 !![b, a; 1, 1] = C (b - a) * X := by
    rw [X_sub_C_homogSubst]
    simp
  have h2 : (C b - X).homogSubst 1 !![b, a; 1, 1] = C (b - a) := by
    rw [← neg_sub, neg_homogSubst, X_sub_C_homogSubst]
    simp [C_sub]
  have hdeg := (natDegree_C_sub_X b).le
  have key := mul_homogSubst ((X - C a) ^ i) ((C b - X) ^ j)
    (natDegree_pow_le.trans (Nat.mul_le_mul_left i (natDegree_X_sub_C_le a)))
    (natDegree_pow_le.trans (Nat.mul_le_mul_left j hdeg)) !![b, a; 1, 1]
  rw [pow_homogSubst _ (natDegree_X_sub_C_le a), pow_homogSubst _ hdeg, h1, h2, mul_one,
    mul_one] at key
  -- The scalar `C(n, i) / (b - a) ^ n` cancels the factor `(b - a) ^ n` of the substitution.
  have hc : C ((i + j).choose i / (b - a) ^ (i + j)) * C (b - a) ^ (i + j) =
      C ((i + j).choose i : K) := by
    rw [← C_pow, ← C_mul, div_mul_cancel₀ _ (pow_ne_zero _ hba)]
  rw [bernsteinBasis, Nat.add_sub_cancel_left, mul_assoc, C_mul_homogSubst, key, ← hc]
  ring

/-- For `a ≠ b`, the substitution of degree `n` along `!![b, a; 1, 1]` sends a combination
`∑ₖ cₖ` times the Bernstein polynomial of degree `n` and index `eₖ` for `[a, b]` to
`∑ₖ cₖ C(n, eₖ) X ^ eₖ`. -/
theorem homogSubst_sum_bernsteinBasis {ι : Type*} (s : Finset ι) (n : ℕ) {a b : K} (hab : a ≠ b)
    (c : ι → K) (e : ι → ℕ) :
    (∑ k ∈ s, C (c k) * bernsteinBasis n a b (e k)).homogSubst n !![b, a; 1, 1] =
      ∑ k ∈ s, C (c k * n.choose (e k)) * X ^ e k := by
  simp [homogSubst_bernsteinBasis n hab, mul_assoc]

section CharZero

variable [CharZero K]

/-- **Bernstein coefficients.** In characteristic zero and for `a ≠ b`, every polynomial of degree
at most `n` is `∑ᵢ cᵢ` times the Bernstein polynomial of degree `n` and index `i` for `[a, b]`,
`i ≤ n`, for exactly one family `c₀, …, cₙ`. -/
theorem existsUnique_eq_sum_bernsteinBasis {a b : K} (hab : a ≠ b) (n : ℕ) {f : K[X]}
    (hf : f.natDegree ≤ n) :
    ∃! c : Fin (n + 1) → K, f = ∑ i : Fin (n + 1), C (c i) * bernsteinBasis n a b i := by
  set M : Matrix (Fin 2) (Fin 2) K := !![b, a; 1, 1] with hM
  have hdet : M.det ≠ 0 := Matrix.det_fin_two_of_one_one_ne_zero hab
  have hchoose (i : Fin (n + 1)) : (n.choose i : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp i.isLt)).ne'
  have hdeg (c : Fin (n + 1) → K) :
      (∑ i : Fin (n + 1), C (c i) * bernsteinBasis n a b i).natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans (natDegree_bernsteinBasis_le _ _ _ _)
  -- The coefficients of the substituted combination are the `c i` times `C(n, i)`.
  have hcoeff (c : Fin (n + 1) → K) (j : Fin (n + 1)) :
      ((∑ i : Fin (n + 1), C (c i) * bernsteinBasis n a b i).homogSubst n M).coeff j =
        c j * n.choose j := by
    rw [hM, homogSubst_sum_bernsteinBasis _ n hab, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine ⟨fun i => (f.homogSubst n M).coeff i / n.choose i, ?_, fun c hc => ?_⟩
  · -- Both sides have degree at most `n` and the same substitution.
    have hinj := (homogSubst_eq_zero_iff ((natDegree_sub_le_of_le
      (hdeg fun i => (f.homogSubst n M).coeff i / n.choose i) hf).trans (max_self n).le)
      hdet).mp
    refine (sub_eq_zero.mp (hinj ?_)).symm
    rw [sub_homogSubst, sub_eq_zero]
    ext j
    rcases lt_or_ge n j with hj | hj
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_homogSubst_le _ _ _).trans_lt hj),
        coeff_eq_zero_of_natDegree_lt ((natDegree_homogSubst_le _ _ _).trans_lt hj)]
    · simpa [div_mul_cancel₀ _ (hchoose ⟨j, Nat.lt_succ_of_le hj⟩)] using
        hcoeff (fun i => (f.homogSubst n M).coeff i / n.choose i) ⟨j, Nat.lt_succ_of_le hj⟩
  · funext j
    rw [eq_div_iff (hchoose j), ← hcoeff c j, ← hc]

end CharZero

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- For `a ≠ b`, the substitution of degree `n` along `!![b, a; 1, 1]` sends `∑ᵢ cᵢ` times the
Bernstein polynomial of degree `n` and index `i` for `[a, b]`, `i ≤ n`, to a polynomial with as many
sign variations as `c₀, …, cₙ`. -/
theorem signVariations_homogSubst_sum_bernsteinBasis (n : ℕ) {a b : K} (hab : a ≠ b) (c : ℕ → K) :
    ((∑ i ∈ Finset.range (n + 1), C (c i) * bernsteinBasis n a b i).homogSubst n
      !![b, a; 1, 1]).signVariations = ((List.range (n + 1)).map c).signVariations := by
  rw [signVariations_eq_signVariations_map_coeff_range (natDegree_homogSubst_le _ n _),
    homogSubst_sum_bernsteinBasis _ n hab c fun i => i]
  refine List.signVariations_congr ?_
  simp only [List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have hi : i < n + 1 := List.mem_range.mp hi
  have hchoose : (0 : K) < n.choose i := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  simp only [Function.comp_apply, finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range, hi, ite_true, sign_mul, sign_pos hchoose, mul_one]

/-- **Bernstein coefficients bound the number of roots.** The number of roots in `(a, b)`, counted
with multiplicity in `Polynomial.roots`, of `∑ᵢ cᵢ` times the Bernstein polynomial of degree `n` and
index `i` for `[a, b]`, `i ≤ n`, is at most the number of sign variations of `c₀, …, cₙ`. Here `n`
may exceed the degree of the polynomial, and the count is zero when the polynomial is zero. -/
theorem countP_roots_sum_bernsteinBasis_le (n : ℕ) (a b : K) (c : ℕ → K) :
    (∑ i ∈ Finset.range (n + 1), C (c i) * bernsteinBasis n a b i).roots.countP
      (fun x => a < x ∧ x < b) ≤ ((List.range (n + 1)).map c).signVariations := by
  rcases lt_or_ge a b with hab | hba
  · have hdeg : (∑ i ∈ Finset.range (n + 1), C (c i) * bernsteinBasis n a b i).natDegree ≤ n :=
      natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_C_mul_le _ _).trans (natDegree_bernsteinBasis_le _ _ _ _)
    rw [← countP_pos_roots_homogSubst hdeg hab.le,
      ← signVariations_homogSubst_sum_bernsteinBasis n hab.ne c]
    exact roots_countP_pos_le_signVariations _
  · rw [Multiset.countP_eq_zero.mpr fun x _ h => (h.1.trans h.2).not_ge hba]
    exact Nat.zero_le _

end TauCeti.Polynomial

namespace Polynomial

open TauCeti.Polynomial

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Bernstein coefficients and the Descartes bound.** For `a ≠ b`, in either order, `V_{a,b}(f)`
is the number of sign variations of the Bernstein coefficients of `f` of degree `natDegree f` on
`[a, b]`. -/
theorem intervalSignVariations_eq_signVariations_of_eq_sum (f : K[X]) {a b : K} (hab : a ≠ b)
    (c : ℕ → K)
    (hc : f = ∑ i ∈ Finset.range (f.natDegree + 1), C (c i) * bernsteinBasis f.natDegree a b i) :
    intervalSignVariations f a b = ((List.range (f.natDegree + 1)).map c).signVariations := by
  rw [← signVariations_homogSubst_sum_bernsteinBasis _ hab c, ← hc, intervalSignVariations_def]

end Polynomial
