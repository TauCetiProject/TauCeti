/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.LinearAlgebra.Matrix.Determinant.Column
public import TauCeti.RingTheory.PolynomialIdentity.Basic
public import TauCeti.RingTheory.PolynomialIdentity.MultilinearPolynomial
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.StdBasis
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.GroupTheory.Perm.Fin

/-!
# Standard polynomials

The *standard polynomial* of degree `k` over a commutative ring `R` is the noncommutative
polynomial
`S_k = ∑_σ sign(σ) x_{σ 0} ⋯ x_{σ (k-1)}`
in the letters `x_0, …, x_{k-1}`, the sum over all permutations `σ` of `Fin k`
(`TauCeti.standardPolynomial`). It is the multilinear polynomial with the signs as coefficients
(`TauCeti.standardPolynomial_eq_multilinearPolynomial`).
So `S_0 = 1`, `S_1 = x_0` and `S_2 = x_0 x_1 - x_1 x_0`, and the
Amitsur–Levitzki theorem says that `S_{2n}` is a polynomial identity of the `n × n` matrices over
every commutative ring.

Evaluated in an `R`-algebra `A`, the standard polynomial is the alternatization of the
multilinear map `(a_0, …, a_{k-1}) ↦ a_0 ⋯ a_{k-1}`
(`TauCeti.lift_standardPolynomial_eq_alternatization`). Its evaluation is therefore
`R`-multilinear and vanishes as soon as two arguments are equal, with no hypothesis on the
characteristic, and the value does not depend on the coefficient ring
(`TauCeti.lift_standardPolynomial_int`). It is also the column determinant `Matrix.columnDet` of
the matrix with constant rows `x_0, …, x_{k-1}`
(`TauCeti.lift_standardPolynomial_eq_columnDet`), and expanding that along the first or the last
column gives
`S_{k+1}(x) = ∑_i (-1)^i x_i S_k(x ∘ i.succAbove) = ∑_i (-1)^(k-i) S_k(x ∘ i.succAbove) x_i`
(`TauCeti.lift_standardPolynomial_succ`, `TauCeti.lift_standardPolynomial_succ_last`).

We prove three facts about standard polynomials:

* `FreeAlgebra.IsPolynomialIdentity.standardPolynomial_of_le`: if `S_k` is a polynomial identity
  of `A`, so is `S_m` for every `m ≥ k`;
* `TauCeti.isPolynomialIdentity_standardPolynomial_of_span`: if `A` is spanned as an `R`-module
  by fewer than `k` elements, then `S_k` is a polynomial identity of `A`. In particular the
  `n × n` matrices satisfy `S_k` for `k > n²`
  (`TauCeti.isPolynomialIdentity_standardPolynomial_matrix`);
* `TauCeti.trace_lift_standardPolynomial_eq_zero`: the standard polynomials of positive even
  degree have trace zero on square matrices, in every characteristic. More generally every
  additive map `t` with `t (a * b) = t (b * a)` vanishes on them
  (`TauCeti.map_lift_standardPolynomial_eq_zero`). Right multiplication by the cyclic shift of
  the `2k` positions rotates the word of a permutation, which `t` does not see, and changes the
  sign; grouping the permutations into the `2k`-element orbits of the shift gives sums with
  alternating signs and an even number of terms.

A commutative algebra satisfies `S_k` for every `k ≥ 2`
(`TauCeti.isPolynomialIdentity_standardPolynomial_of_two_le`). These facts feed Rosset's proof of
the Amitsur–Levitzki theorem, which takes traces of powers of a matrix whose entries lie in an
exterior algebra.

## References

* R. Bezrukavnikov, *Noncommutative algebra*, lecture notes, MIT 18.706, Spring 2023,
  Lecture 22, §22.6 and Example 22.8, and Lecture 23, §23.1.
* C. Procesi, *On the theorem of Amitsur–Levitzki*, arXiv:1308.2421, pp. 2–3.
-/

public section

open Equiv FreeAlgebra

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- The *standard polynomial* `S_k = ∑_σ sign(σ) x_{σ 0} ⋯ x_{σ (k-1)}` in the free algebra on `k`
letters over `R`, the sum over all permutations `σ` of `Fin k`. -/
noncomputable def standardPolynomial (k : ℕ) : FreeAlgebra R (Fin k) :=
  multilinearPolynomial fun σ : Perm (Fin k) => ((Perm.sign σ : ℤ) : R)

/-- The standard polynomial `S_k` is the multilinear polynomial whose coefficient at `σ` is the
sign of `σ`, read in `R`. -/
theorem standardPolynomial_eq_multilinearPolynomial (k : ℕ) :
    standardPolynomial R k =
      multilinearPolynomial fun σ : Perm (Fin k) => ((Perm.sign σ : ℤ) : R) :=
  (rfl)

/-- Unfolding `TauCeti.standardPolynomial`. -/
theorem standardPolynomial_def (k : ℕ) :
    standardPolynomial R k =
      ∑ σ : Perm (Fin k), (Perm.sign σ : ℤ) • (List.ofFn fun i => ι R (σ i)).prod := by
  simp only [standardPolynomial_eq_multilinearPolynomial, multilinearPolynomial_def,
    Int.cast_smul_eq_zsmul]

variable {R} {A : Type*} [Ring A] [Algebra R A] {k : ℕ}

/-- The evaluation of the standard polynomial `S_k` at `x` is the signed sum
`∑_σ sign(σ) x_{σ 0} ⋯ x_{σ (k-1)}` computed in `A`. -/
theorem lift_standardPolynomial (x : Fin k → A) :
    lift R x (standardPolynomial R k) =
      ∑ σ : Perm (Fin k), (Perm.sign σ : ℤ) • (List.ofFn fun i => x (σ i)).prod := by
  rw [standardPolynomial_eq_multilinearPolynomial, lift_multilinearPolynomial]
  simp [Int.cast_smul_eq_zsmul]

/-- The evaluation of the standard polynomial does not depend on the coefficient ring: it is the
same whether `A` is regarded as an `R`-algebra or as a `ℤ`-algebra. -/
theorem lift_standardPolynomial_int (x : Fin k → A) :
    lift ℤ x (standardPolynomial ℤ k) = lift R x (standardPolynomial R k) := by
  rw [lift_standardPolynomial, lift_standardPolynomial]

variable (R A k) in
/-- The evaluation of the standard polynomial `S_k` in `A` is the alternatization of the
multilinear map `(a_0, …, a_{k-1}) ↦ a_0 ⋯ a_{k-1}`. In particular it is `R`-multilinear and
alternating. -/
theorem lift_standardPolynomial_eq_alternatization :
    (fun x : Fin k → A => lift R x (standardPolynomial R k)) =
      ⇑(MultilinearMap.mkPiAlgebraFin R k A).alternatization := by
  ext x
  simp [lift_standardPolynomial, MultilinearMap.alternatization_apply, Units.smul_def]

/-- The evaluation of the standard polynomial vanishes when two arguments are equal. -/
theorem lift_standardPolynomial_eq_zero_of_eq (x : Fin k → A) {a b : Fin k} (hx : x a = x b)
    (hab : a ≠ b) : lift R x (standardPolynomial R k) = 0 := by
  rw [congrFun (lift_standardPolynomial_eq_alternatization R A k) x]
  exact AlternatingMap.map_eq_zero_of_eq _ x hx hab

/-- The evaluation of the standard polynomial vanishes at a non-injective family. -/
theorem lift_standardPolynomial_eq_zero_of_not_injective (x : Fin k → A)
    (hx : ¬ Function.Injective x) : lift R x (standardPolynomial R k) = 0 := by
  rw [congrFun (lift_standardPolynomial_eq_alternatization R A k) x]
  exact AlternatingMap.map_eq_zero_of_not_injective _ x hx

variable (R) in
/-- The standard polynomial of degree `0` is `1`. -/
@[simp]
theorem standardPolynomial_zero : standardPolynomial R 0 = 1 := by
  simp [standardPolynomial_def]

variable (R) in
/-- The standard polynomial of degree `1` is the letter `x_0`. -/
@[simp]
theorem standardPolynomial_one : standardPolynomial R 1 = ι R 0 := by
  simp [standardPolynomial_def]

/-- The evaluation of the standard polynomial `S_k` at `x` is the column determinant of the
`k × k` matrix whose `i`-th row is constant equal to `x i`. -/
theorem lift_standardPolynomial_eq_columnDet (x : Fin k → A) :
    lift R x (standardPolynomial R k) = Matrix.columnDet (Matrix.of fun i (_ : Fin k) => x i) := by
  simp [lift_standardPolynomial, Matrix.columnDet_apply, Units.smul_def]

/-- A submatrix of the matrix with constant rows `x i` is the matrix with constant rows
`x (f i)`. -/
private theorem submatrix_of_const_rows {α l m n o : Type*} (x : m → α) (f : l → m)
    (g : n → o) :
    (Matrix.of fun i (_ : o) => x i).submatrix f g = Matrix.of fun i (_ : n) => (x ∘ f) i := by
  ext
  simp

/-- **Expansion of the standard polynomial along the first letter.**
`S_{k+1}(x) = ∑_i (-1)^i x_i S_k(x ∘ i.succAbove)`. -/
theorem lift_standardPolynomial_succ (x : Fin (k + 1) → A) :
    lift R x (standardPolynomial R (k + 1)) =
      ∑ i : Fin (k + 1),
        (-1 : ℤ) ^ (i : ℕ) • (x i * lift R (x ∘ i.succAbove) (standardPolynomial R k)) := by
  rw [lift_standardPolynomial_eq_columnDet, Matrix.columnDet_succ_column_zero]
  simp only [lift_standardPolynomial_eq_columnDet, Matrix.of_apply, submatrix_of_const_rows]

/-- **Expansion of the standard polynomial along the last letter.**
`S_{k+1}(x) = ∑_i (-1)^(k-i) S_k(x ∘ i.succAbove) x_i`. -/
theorem lift_standardPolynomial_succ_last (x : Fin (k + 1) → A) :
    lift R x (standardPolynomial R (k + 1)) =
      ∑ i : Fin (k + 1),
        (-1 : ℤ) ^ (k - i : ℕ) • (lift R (x ∘ i.succAbove) (standardPolynomial R k) * x i) := by
  rw [lift_standardPolynomial_eq_columnDet, Matrix.columnDet_succ_column_last]
  simp only [lift_standardPolynomial_eq_columnDet, Matrix.of_apply, submatrix_of_const_rows]

variable (R) in
/-- The standard polynomial of degree `2` is the commutator `x_0 x_1 - x_1 x_0`. -/
theorem standardPolynomial_two : standardPolynomial R 2 = ι R 0 * ι R 1 - ι R 1 * ι R 0 := by
  -- Evaluate at the generators themselves, then expand along the first letter.
  have h : lift R (ι R) = AlgHom.id R (FreeAlgebra R (Fin 2)) := by
    ext
    simp
  rw [← AlgHom.id_apply (R := R) (standardPolynomial R 2), ← h, lift_standardPolynomial_succ]
  simp [Fin.sum_univ_two, sub_eq_add_neg]

end TauCeti

namespace FreeAlgebra.IsPolynomialIdentity

open TauCeti

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {k m : ℕ}

/-- If `S_k` is a polynomial identity of `A`, so is `S_{k+1}`. -/
theorem standardPolynomial_succ (h : (standardPolynomial R k).IsPolynomialIdentity A) :
    (standardPolynomial R (k + 1)).IsPolynomialIdentity A :=
  isPolynomialIdentity_iff.2 fun x => by
  simp [lift_standardPolynomial_succ, h.lift_eq_zero]

/-- **Upward closure of the standard identities.** If `S_k` is a polynomial identity of `A`, so is
`S_m` for every `m ≥ k`. -/
theorem standardPolynomial_of_le (h : (standardPolynomial R k).IsPolynomialIdentity A)
    (hkm : k ≤ m) : (standardPolynomial R m).IsPolynomialIdentity A := by
  induction m, hkm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact ih.standardPolynomial_succ

end FreeAlgebra.IsPolynomialIdentity

namespace TauCeti

variable {R : Type*} [CommRing R] {k : ℕ}

/-- A commutative algebra satisfies the standard polynomial `S_k` for every `k ≥ 2`. -/
theorem isPolynomialIdentity_standardPolynomial_of_two_le (A : Type*) [CommRing A] [Algebra R A]
    (hk : 2 ≤ k) : (standardPolynomial R k).IsPolynomialIdentity A := by
  refine IsPolynomialIdentity.standardPolynomial_of_le (isPolynomialIdentity_iff.2 fun x => ?_) hk
  simp [standardPolynomial_two, mul_comm]

/-- **The standard identity of an algebra spanned by few elements.** If the `R`-algebra `A` is
spanned as an `R`-module by a finite family of fewer than `k` elements, then the standard
polynomial `S_k` is a polynomial identity of `A`. -/
theorem isPolynomialIdentity_standardPolynomial_of_span {A : Type*} [Ring A] [Algebra R A]
    {ι : Type*} [Finite ι] (s : ι → A) (hs : Submodule.span R (Set.range s) = ⊤)
    (hk : Nat.card ι < k) : (standardPolynomial R k).IsPolynomialIdentity A :=
    isPolynomialIdentity_iff.2 fun x => by
  have := exteriorPower.subsingleton_of_span_eq_top_of_card_lt s hs k hk
  rw [congrFun (lift_standardPolynomial_eq_alternatization R A k) x,
    ← exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Subsingleton.elim
      (exteriorPower.ιMulti R k x) 0, map_zero]

/-- The `n × n` matrices over a commutative ring satisfy the standard polynomial `S_k` for every
`k > n²`. -/
theorem isPolynomialIdentity_standardPolynomial_matrix {m : Type*} [Fintype m] [DecidableEq m]
    (hk : Fintype.card m * Fintype.card m < k) :
    (standardPolynomial R k).IsPolynomialIdentity (Matrix m m R) :=
  isPolynomialIdentity_standardPolynomial_of_span _ (Matrix.stdBasis R m m).span_eq
    (by simpa using hk)

variable {A : Type*} [Ring A] [Algebra R A]

/-- **Standard polynomials of positive even degree are traceless.** For an additive map `t` on an
`R`-algebra `A` with `t (a * b) = t (b * a)`, such as the trace of square matrices, `t` vanishes
on every evaluation of the standard polynomial `S_n` of positive even degree `n`. This holds in
every characteristic. -/
theorem map_lift_standardPolynomial_eq_zero {M : Type*} [AddCommGroup M] (t : A →+ M)
    (ht : ∀ a b, t (a * b) = t (b * a)) {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) (x : Fin n → A) :
    t (lift R x (standardPolynomial R n)) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : Odd m := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hn)
  set c := finRotate (m + 1)
  -- Right multiplication by `c` moves the first letter of each word to the end, which `t` does
  -- not see.
  have hrot (σ : Perm (Fin (m + 1))) :
      t (List.ofFn fun i => x ((σ * c) i)).prod = t (List.ofFn fun i => x (σ i)).prod := by
    rw [List.ofFn_succ' fun i => x ((σ * c) i), List.ofFn_succ (f := fun i => x (σ i))]
    simp only [Perm.mul_apply, c, Fin.finRotate_castSucc, finRotate_last, List.prod_concat,
      List.prod_cons, ht]
  have hpow (σ : Perm (Fin (m + 1))) (j : ℕ) :
      t (List.ofFn fun i => x ((σ * c ^ j) i)).prod = t (List.ofFn fun i => x (σ i)).prod := by
    induction j with
    | zero => rw [pow_zero, mul_one]
    | succ j ih => rw [pow_succ, ← mul_assoc, hrot, ih]
  -- Write every permutation as `σ * c⁻ʲ` with `σ` fixing `0`: the words of `σ * c⁻ʲ` for
  -- `j ≤ m` have the same image under `t` and alternating signs, and there are evenly many.
  rw [lift_standardPolynomial, map_sum, ← (Perm.finRotatePowEquiv m).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hw (j : Fin (m + 1)) : t (List.ofFn fun i => x (Perm.finRotatePowEquiv m (j, σ) i)).prod =
      t (List.ofFn fun i => x (Perm.decomposeFin.symm (0, σ) i)).prod := by
    rw [← hpow _ j, Perm.finRotatePowEquiv_apply, mul_assoc, ← Perm.inv_def, inv_mul_cancel,
      mul_one]
  -- The `m + 1` signs `(-1) ^ j` alternate and `m + 1` is even, so they sum to zero.
  have hsign : ∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) = 0 := by
    simp [Fin.sum_neg_one_pow, hn]
  simp only [map_zsmul, hw, Perm.sign_finRotatePowEquiv, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, pow_mul, hm.neg_one_pow]
  rw [← Finset.sum_smul, ← Finset.mul_sum, hsign, mul_zero, zero_smul]

/-- **Standard polynomials of positive even degree are traceless** on square matrices over a
commutative ring, in every characteristic. -/
theorem trace_lift_standardPolynomial_eq_zero {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (hk : 0 < k) (x : Fin (2 * k) → Matrix m m R) :
    Matrix.trace (lift R x (standardPolynomial R (2 * k))) = 0 :=
  map_lift_standardPolynomial_eq_zero (Matrix.traceAddMonoidHom m R) Matrix.trace_mul_comm
    (even_two_mul k) (by omega) x

end TauCeti
