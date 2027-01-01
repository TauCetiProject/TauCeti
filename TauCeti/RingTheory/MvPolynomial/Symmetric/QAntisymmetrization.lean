/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Symmetrizer
import TauCeti.Algebra.BigOperators.Finset.Pairs

/-!
# Antisymmetrization and `t`-factorials

Let `a` be a map on the variables, and let `F` be a polynomial fixed by the transpositions of
variables within the fibers of `a`. This file compares the antisymmetrizations of
`F ∏ (Xᵢ - t Xⱼ)` and `F ∏ Xᵢ`, both products over the pairs `i < j` in the same fiber of `a`: the
first is the second times `∏_b [m_b]_t!`, where `m_b` is the size of the fiber over `b` and
`[m]_t! = ∏_{k = 1}^m (1 + t + ⋯ + t^{k-1})`. This holds over every commutative ring.

For `a` the exponents of a decreasing weight `λ`, the scalar is Macdonald's normalizer `v_λ(t)` of
the Hall–Littlewood polynomials, see `TauCeti.prod_qFactorial_smul_hallLittlewood`.

## Main results

* `TauCeti.antisymmetrization_mul_prod_sub_eq_prod_qFactorial_smul`: the comparison, for the pairs
  within a finite set of variables.
* `TauCeti.antisymmetrization_mul_prod_filter_sub`: the comparison for the pairs that contain a
  given variable, with the scalar `1 + t + ⋯ + t^{m-1}` for a fiber of size `m`. Here `F` need only
  be fixed by the transpositions within the fiber of that variable.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Chapter III, §1.
-/

public section

open Finset Equiv MvPolynomial

namespace TauCeti

variable {σ β R : Type*} [CommRing R] [Fintype σ] [LinearOrder σ]

/-! The proof removes the largest index of the finite set first. The next two lemmas treat a single
fiber. -/

omit [Fintype σ] in
/-- A transposition of two variables outside `s` that fixes `A` also fixes
`∏_{i ∈ s} X_i^q (X_i - A) · ∏_{i < j} X_i`, the second product over pairs in `s`. -/
private theorem rename_swap_prod_X_pow_mul_sub {s : Finset σ} {i j : σ} (hi : i ∉ s) (hj : j ∉ s)
    (q : ℕ) {A : MvPolynomial σ R} (hA : rename (swap i j) A = A) :
    rename (swap i j) ((∏ k ∈ s, X k ^ q * (X k - A)) * ∏ k ∈ s, ∏ l ∈ s with k < l, X k) =
      (∏ k ∈ s, X k ^ q * (X k - A)) * ∏ k ∈ s, ∏ l ∈ s with k < l, X k := by
  have hX : ∀ k ∈ s, rename (swap i j) (X k : MvPolynomial σ R) = X k := fun k hk ↦ by
    rw [rename_X, swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hk hi) (ne_of_mem_of_not_mem hk hj)]
  simp only [map_mul, map_prod, map_pow, map_sub, hA]
  congr 1 <;> refine prod_congr rfl fun k hk ↦ ?_ <;> simp only [hX k hk]

/-- Let `F` be fixed by the transpositions of `s ∪ {w}`. In
`F X_w^q ∏_{i ∈ s} X_i^q (X_i - t X_y) ∏_{i < j} X_i`, the last product over pairs in `s`, only the
summand `X_i` of each factor `X_i - t X_y` survives antisymmetrization. -/
private theorem antisymmetrization_mul_prod_X_pow_mul_sub_of_X_pow (t : R) {s : Finset σ}
    {y w : σ} (hy : y ∉ s) (hw : w ∉ s) (hyw : y ≠ w) (q : ℕ) {F : MvPolynomial σ R}
    (hF : ∀ i ∈ insert w s, ∀ j ∈ insert w s, rename (swap i j) F = F) :
    antisymmetrization σ R (F * X w ^ q *
        ((∏ i ∈ s, X i ^ q * (X i - C t * X y)) * ∏ i ∈ s, ∏ j ∈ s with i < j, X i)) =
      antisymmetrization σ R (F * X w ^ q *
        ((∏ i ∈ s, X i ^ (q + 1)) * ∏ i ∈ s, ∏ j ∈ s with i < j, X i)) := by
  induction s using Finset.induction_on_max generalizing w q F with
  | empty => simp
  | insert z s hz ih =>
    have hzs : z ∉ s := fun h ↦ (hz z h).false
    simp only [mem_insert, not_or] at hy hw
    set P : MvPolynomial σ R := (∏ i ∈ s, X i ^ (q + 1) * (X i - C t * X y)) *
      ∏ i ∈ s, ∏ j ∈ s with i < j, X i with hP
    -- The summand `- t X_y` contributes an expression symmetric in `X_w` and `X_z`.
    have h0 : antisymmetrization σ R (F * X w ^ q * (X z ^ q * X y * P)) = 0 := by
      refine antisymmetrization_eq_zero_of_rename_swap hw.1 ?_
      have hA : rename (swap w z) (C t * X y : MvPolynomial σ R) = C t * X y := by
        rw [map_mul, rename_C, rename_X, swap_apply_of_ne_of_ne hyw hy.1]
      simp only [map_mul _ (F * X w ^ q), map_mul _ F, map_mul _ (X z ^ q * X y),
        map_mul _ (X z ^ q), map_pow, hP, rename_swap_prod_X_pow_mul_sub hw.2 hzs (q + 1) hA,
        hF w (by simp) z (by simp), rename_X, swap_apply_of_ne_of_ne hyw hy.1, swap_apply_left,
        swap_apply_right]
      ring
    have h1 := ih (F := F * X w ^ q) hy.2 hzs hy.1 (q + 1) fun i hi j hj ↦ by
      rw [map_mul, hF i (mem_insert_of_mem hi) j (mem_insert_of_mem hj), map_pow, rename_X,
        swap_apply_of_ne_of_ne (by grind) (by grind)]
    rw [prod_prod_filter_lt_insert_of_forall_lt hz, prod_insert hzs, prod_insert hzs]
    calc _ = antisymmetrization σ R (F * X w ^ q * X z ^ (q + 1) * P) -
            t • antisymmetrization σ R (F * X w ^ q * (X z ^ q * X y * P)) := by
          rw [← map_smul, ← map_sub, smul_eq_C_mul, hP]
          simp only [pow_succ, prod_mul_distrib]
          congr 1
          ring
      _ = _ := by
          rw [h0, smul_zero, sub_zero, h1]
          simp only [pow_succ, prod_mul_distrib]
          congr 1
          ring

/-- Let `F` be fixed by the transpositions of `s ∪ {y}`. Under antisymmetrization, the factors
`X_i - t X_y` of `F X_y^p ∏_{i ∈ s} X_i^p (X_i - t X_y) ∏_{i < j} X_i`, the last product over pairs
in `s`, contribute the variables `X_i` and the scalar `1 + t + ⋯ + t^#s`. -/
private theorem antisymmetrization_mul_prod_X_pow_mul_sub (t : R) {s : Finset σ} {y : σ}
    (hy : y ∉ s) (p : ℕ) {F : MvPolynomial σ R}
    (hF : ∀ i ∈ insert y s, ∀ j ∈ insert y s, rename (swap i j) F = F) :
    antisymmetrization σ R (F * X y ^ p *
        ((∏ i ∈ s, X i ^ p * (X i - C t * X y)) * ∏ i ∈ s, ∏ j ∈ s with i < j, X i)) =
      (∑ k ∈ range (#s + 1), t ^ k) • antisymmetrization σ R (F * X y ^ p *
        ((∏ i ∈ s, X i ^ (p + 1)) * ∏ i ∈ s, ∏ j ∈ s with i < j, X i)) := by
  induction s using Finset.induction_on_max generalizing p F with
  | empty => simp
  | insert z s hz ih =>
    have hzs : z ∉ s := fun h ↦ (hz z h).false
    simp only [mem_insert, not_or] at hy
    rw [prod_prod_filter_lt_insert_of_forall_lt hz, prod_insert hzs, prod_insert hzs]
    set P : MvPolynomial σ R := (∏ i ∈ s, X i ^ (p + 1 + 1)) * ∏ i ∈ s, ∏ j ∈ s with i < j, X i
      with hP
    have h1 := antisymmetrization_mul_prod_X_pow_mul_sub_of_X_pow t (F := F * X y ^ p) hy.2 hzs
      hy.1 (p + 1) fun i hi j hj ↦ by
        rw [map_mul, hF i (by grind) j (by grind), map_pow, rename_X,
          swap_apply_of_ne_of_ne (by grind) (by grind)]
    have h2 := ih (F := F * X z ^ p) hy.2 (p + 1) fun i hi j hj ↦ by
      rw [map_mul, hF i (by grind) j (by grind), map_pow, rename_X,
        swap_apply_of_ne_of_ne (by grind) (by grind)]
    -- Exchanging `X_y` and `X_z` changes the sign.
    have h3 : antisymmetrization σ R (F * X z ^ p * X y ^ (p + 1) * P) =
        -antisymmetrization σ R (F * X y ^ p * X z ^ (p + 1) * P) := by
      have := antisymmetrization_rename (F * X y ^ p * X z ^ (p + 1) * P) (swap y z)
      rw [Perm.sign_swap hy.1, Units.neg_smul, one_smul] at this
      rw [← this]
      have hPs : rename (swap y z) P = P := by
        simpa only [hP, sub_zero, ← pow_succ] using
          rename_swap_prod_X_pow_mul_sub (R := R) hy.2 hzs (p + 1) (map_zero _)
      simp only [map_mul, map_pow, hPs, hF y (by simp) z (by simp), rename_X, swap_apply_left,
        swap_apply_right]
    calc _ = antisymmetrization σ R (F * X y ^ p * X z ^ (p + 1) *
              ((∏ i ∈ s, X i ^ (p + 1) * (X i - C t * X y)) *
                ∏ i ∈ s, ∏ j ∈ s with i < j, X i)) -
            t • antisymmetrization σ R (F * X z ^ p * X y ^ (p + 1) *
              ((∏ i ∈ s, X i ^ (p + 1) * (X i - C t * X y)) *
                ∏ i ∈ s, ∏ j ∈ s with i < j, X i)) := by
          rw [← map_smul, ← map_sub, smul_eq_C_mul]
          simp only [pow_succ, prod_mul_distrib]
          congr 1
          ring
      _ = (∑ k ∈ range (#s + 1 + 1), t ^ k) •
            antisymmetrization σ R (F * X y ^ p * X z ^ (p + 1) * P) := by
          rw [h1, h2, h3, geom_sum_succ (n := #s + 1)]
          module
      _ = _ := by
          rw [card_insert_of_notMem hzs, hP]
          simp only [pow_succ, prod_mul_distrib]
          congr 2
          ring

/-- **Antisymmetrization of one variable against its fiber.** Let `B` be the part in `s` of the
fiber of `a` containing `y`, and let `F` be fixed by the transpositions of `B ∪ {y}`. Under
antisymmetrization, the factors `X_k - t X_y` for `k ∈ B` contribute the variables `X_k` and the
scalar `1 + t + ⋯ + t^#B`, in the presence of the factors `X_i` of the pairs `i < j` of `s` in the
same fiber. -/
theorem antisymmetrization_mul_prod_filter_sub [DecidableEq β] (t : R) (a : σ → β)
    {s : Finset σ} {y : σ} (hys : y ∉ s) {F : MvPolynomial σ R}
    (hF : ∀ i ∈ insert y {k ∈ s | a k = a y}, ∀ j ∈ insert y {k ∈ s | a k = a y},
      rename (swap i j) F = F) :
    antisymmetrization σ R (F * (∏ k ∈ s with a k = a y, (X k - C t * X y)) *
        ∏ i ∈ s, ∏ j ∈ s with i < j, if a i = a j then X i else 1) =
      (∑ k ∈ range (#{k ∈ s | a k = a y} + 1), t ^ k) • antisymmetrization σ R
        (F * (∏ k ∈ s with a k = a y, X k) *
          ∏ i ∈ s, ∏ j ∈ s with i < j, if a i = a j then X i else 1) := by
  set B : Finset σ := {i ∈ s | a i = a y}
  -- The pairs with first entry outside the fiber `B` of `y` split off as `Q`.
  set Q : MvPolynomial σ R :=
    ∏ i ∈ s with a i ≠ a y, ∏ j ∈ s with i < j, if a i = a j then X i else 1 with hQ
  have hE : ∏ i ∈ s, ∏ j ∈ s with i < j, (if a i = a j then X i else 1 : MvPolynomial σ R) =
      Q * ∏ i ∈ B, ∏ j ∈ B with i < j, X i := by
    rw [← prod_filter_not_mul_prod_filter s (a · = a y)]
    congr 1
    refine prod_congr rfl fun i hi ↦ ?_
    rw [← prod_filter]
    exact prod_congr (by grind) fun _ _ ↦ rfl
  have hFQ : ∀ i ∈ insert y B, ∀ j ∈ insert y B, rename (swap i j) (F * Q) = F * Q := by
    intro i hi j hj
    rw [map_mul, hF i hi j hj, hQ, map_prod]
    congr 1
    refine prod_congr rfl fun k hk ↦ ?_
    simp only [map_prod, apply_ite (rename (swap i j)), map_one, rename_X,
      swap_apply_of_ne_of_ne (by grind : k ≠ i) (by grind : k ≠ j)]
  have key := antisymmetrization_mul_prod_X_pow_mul_sub t (by grind : y ∉ B) 0 hFQ
  simp only [pow_zero, mul_one, one_mul, zero_add, pow_one] at key
  rw [hE, mul_mul_mul_comm, key, mul_mul_mul_comm]

/-- **Antisymmetrization within the fibers of a map.** Let `F` be fixed by the transpositions within
the fibers of `a` over a finite set `s`, and let `T` contain the values of `a` on `s`. Under
antisymmetrization, the product of the `X i - t X j` over the pairs `i < j` of `s` in the same fiber
may be replaced in `F ∏ (X i - t X j)` by the product of the `X i`, at the cost of the
`t`-factorials of the sizes of the fibers. -/
theorem antisymmetrization_mul_prod_sub_eq_prod_qFactorial_smul [DecidableEq β] (t : R) (a : σ → β)
    {T : Finset β} {s : Finset σ} (hT : ∀ i ∈ s, a i ∈ T) {F : MvPolynomial σ R}
    (hF : ∀ i ∈ s, ∀ j ∈ s, a i = a j → rename (swap i j) F = F) :
    antisymmetrization σ R (F * ∏ i ∈ s, ∏ j ∈ s with i < j,
        if a i = a j then X i - C t * X j else 1) =
      (∏ b ∈ T, qFactorial t #{i ∈ s | a i = b}) • antisymmetrization σ R
        (F * ∏ i ∈ s, ∏ j ∈ s with i < j, if a i = a j then X i else 1) := by
  induction s using Finset.induction_on_max generalizing F with
  | empty => simp
  | insert y s hy ih =>
    have hys : y ∉ s := fun h ↦ (hy y h).false
    have hF' : ∀ i ∈ s, ∀ j ∈ s, a i = a j →
        rename (swap i j) (F * ∏ k ∈ s with a k = a y, (X k - C t * X y)) =
          F * ∏ k ∈ s with a k = a y, (X k - C t * X y) := by
      intro i hi j hj hij
      rw [map_mul, hF i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij, map_prod]
      congr 1
      refine prod_equiv (swap i j) (fun k ↦ by grind) fun k _ ↦ ?_
      rw [map_sub, map_mul, rename_C, rename_X, rename_X,
        swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hi hys).symm
          (ne_of_mem_of_not_mem hj hys).symm]
    have hv : ∏ b ∈ T, qFactorial t #{i ∈ insert y s | a i = b} =
        (∏ b ∈ T, qFactorial t #{i ∈ s | a i = b}) *
          ∑ k ∈ range (#{i ∈ s | a i = a y} + 1), t ^ k := by
      rw [← prod_qFactorial_add_ite t (hT y (mem_insert_self y s))]
      refine prod_congr rfl fun b _ ↦ ?_
      rw [filter_insert]
      split_ifs
      · rw [card_insert_of_notMem (by simp [hys])]
      · rfl
    have hFy : ∀ i ∈ insert y {k ∈ s | a k = a y}, ∀ j ∈ insert y {k ∈ s | a k = a y},
        rename (swap i j) F = F := fun i hi j hj ↦
      hF i (by grind) j (by grind) (by grind)
    calc _ = antisymmetrization σ R (F * (∏ k ∈ s with a k = a y, (X k - C t * X y)) *
              ∏ i ∈ s, ∏ j ∈ s with i < j, if a i = a j then X i - C t * X j else 1) := by
          rw [prod_prod_filter_lt_insert_of_forall_lt hy, ← prod_filter, mul_assoc]
      _ = (∏ b ∈ T, qFactorial t #{i ∈ s | a i = b}) • antisymmetrization σ R
            (F * (∏ k ∈ s with a k = a y, (X k - C t * X y)) *
              ∏ i ∈ s, ∏ j ∈ s with i < j, if a i = a j then X i else 1) :=
          ih (fun i hi ↦ hT i (mem_insert_of_mem hi)) hF'
      _ = (∏ b ∈ T, qFactorial t #{i ∈ insert y s | a i = b}) • antisymmetrization σ R
            (F * (∏ k ∈ s with a k = a y, X k) *
              ∏ i ∈ s, ∏ j ∈ s with i < j, if a i = a j then X i else 1) := by
          rw [antisymmetrization_mul_prod_filter_sub t a hys hFy, hv, mul_smul]
      _ = _ := by
          rw [prod_prod_filter_lt_insert_of_forall_lt hy, ← prod_filter, mul_assoc]

end TauCeti
