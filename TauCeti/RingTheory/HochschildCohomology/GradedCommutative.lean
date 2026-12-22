/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Multilinear.Gerstenhaber
public import TauCeti.RingTheory.HochschildCohomology.CupProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Graded commutativity of the cup product on Hochschild cohomology

Let `A` be an algebra over a commutative ring `R`. The cup product of Hochschild cochains
`f ∈ Cᵖ(A, A)` and `g ∈ C^q(A, A)` is not graded commutative, even when `A` is commutative.
**Gerstenhaber's homotopy formula**
(`TauCeti.hochschildCupProduct_sub_smul_hochschildCupProduct`)

`g ∪ f - (-1)^{pq} f ∪ g = δf ∘ g + (-1)^q (δ(f ∘ g) - f ∘ δg)`

says that it is graded commutative up to a homotopy given by Gerstenhaber's composition `f ∘ g`
(`MultilinearMap.gerstenhaberComp`), where `δ` is the Hochschild coboundary. For cocycles `f` and
`g` the right side is a coboundary, so the cup product on `HH^•(A, A)` is graded commutative
(`TauCeti.hochschildBimoduleCohomology.cup_comm`).

As for the cup product, the cochains are indexed by `p`, `q` and a proof of `p + q = n`, so that
`g ∪ f` and `f ∪ g` have the same type.

## The proof

This is Gerstenhaber's direct computation. The two sides are compared on `(a₀, …, aₙ)`, and the
terms of the right side in which `g` is inserted near the `i`-th argument of `f` are collected
for each `i < p`. A product `aₖ aₖ₊₁` in `δ(f ∘ g)` among the arguments of `g` cancels against the
same product in `f ∘ δg`, and one outside them against the same product in `δf ∘ g`. The products
of the value of `g` with one of its neighbours in `δf ∘ g` cancel against the outer terms of `δg`
in `f ∘ δg`, and the outer terms of `δf ∘ g` against those of `δ(f ∘ g)`. Only the first outer
term of `δf ∘ g` for which `g` fills the first argument, and the last for which it fills the last,
remain; they are `g ∪ f` and `f ∪ g`.

## Main results

* `TauCeti.hochschildCupProduct_sub_smul_hochschildCupProduct`: the homotopy formula for
  `p + q ≥ 1`.
* `TauCeti.hochschildCupProduct_zero_zero_sub`: its case `p = q = 0`.
* `TauCeti.hochschildCupProduct_sub_smul_mem_hochschildBimoduleCoboundaries`: for cocycles `f` and
  `g`, `g ∪ f - (-1)^{pq} f ∪ g` is a coboundary.
* `TauCeti.hochschildBimoduleCohomology.cup_comm`: the cup product on Hochschild cohomology is
  graded commutative.

## References

* M. Gerstenhaber, *The cohomology structure of an associative ring*, Annals of Mathematics 78
  (1963), 267--288, §7.
* J.-L. Loday, *Cyclic Homology*, §1.5.
* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, Proposition 6.6.4.
-/

public section

open Finset

namespace TauCeti

section Sequence

/-! ### Operations on sequences

The two sides of the homotopy formula are compared on tuples that are initial segments of a
sequence `s : ℕ → A`, where the positions of the arguments are natural numbers. Inserting the
value of `g` and multiplying two neighbouring arguments both replace a block of entries of `s` by
one entry, `TauCeti.replaceBlock`. -/

section

variable {A : Type*}

/-- `replaceBlock` as a case distinction, for the proofs below that compare several of them. -/
private theorem replaceBlock_eq_ite (s : ℕ → A) (i q : ℕ) (x : A) (j : ℕ) :
    replaceBlock s i q x j = if j < i then s j else if j = i then x else s (j + q - 1) := by
  rcases lt_trichotomy j i with h | rfl | h
  · rw [replaceBlock_of_lt _ _ _ _ h, ite_eq_left h]
  · rw [replaceBlock_self, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  · rw [replaceBlock_of_gt _ _ _ _ h, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem replaceBlock_zero_succ (q : ℕ) (x : A) (s : ℕ → A) (j : ℕ) :
    replaceBlock s 0 q x (j + 1) = s (j + q) := by
  rw [replaceBlock_of_gt _ _ _ _ (Nat.succ_pos j)]
  congr 1
  omega

private theorem replaceBlock_succ_succ (i q : ℕ) (x : A) (s : ℕ → A) (j : ℕ) :
    replaceBlock s (i + 1) q x (j + 1) = replaceBlock (fun j ↦ s (j + 1)) i q x j := by
  simp only [replaceBlock_eq_ite]
  split_ifs <;> first | rfl | omega | exact congrArg s (by omega)

/-- An entry after a product of two entries before the position `i`. -/
private theorem replaceBlock_two_add_of_lt {k i : ℕ} (h : k < i) (y : A) (s : ℕ → A) (l : ℕ) :
    replaceBlock s k 2 y (i + l) = s (i + 1 + l) := by
  rw [replaceBlock_of_gt _ _ _ _ (by omega)]
  exact congrArg s (by omega)

/-- The `q` entries from `i` on, before a product of two entries after them. -/
private theorem replaceBlock_add_add_two (i q t : ℕ) (y : A) (s : ℕ → A) :
    (fun l : Fin q ↦ replaceBlock s (i + q + t) 2 y (i + l)) = fun l : Fin q ↦ s (i + l) :=
  funext fun l ↦ replaceBlock_of_lt _ _ _ _ (by omega)

variable [Mul A]

/-! The following lemmas commute the product of the entries `k` and `k + 1` of a sequence,
`replaceBlock s k 2 (s k * s (k + 1))`, with the insertion of an entry `x` in place of `q`
entries, `replaceBlock s i q x`. -/

/-- Multiplying two entries before the inserted one. -/
private theorem replaceBlock_two_replaceBlock_succ_of_lt {k i : ℕ} (h : k < i) (q : ℕ) (x : A)
    (s : ℕ → A) :
    replaceBlock (replaceBlock s (i + 1) q x) k 2
        (replaceBlock s (i + 1) q x k * replaceBlock s (i + 1) q x (k + 1)) =
      replaceBlock (replaceBlock s k 2 (s k * s (k + 1))) i q x := by
  funext j
  simp only [replaceBlock_eq_ite]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- Multiplying the inserted entry by the one before it. -/
private theorem replaceBlock_two_replaceBlock_succ_self (i q : ℕ) (x : A) (s : ℕ → A) :
    replaceBlock (replaceBlock s (i + 1) q x) i 2
        (replaceBlock s (i + 1) q x i * replaceBlock s (i + 1) q x (i + 1)) =
      replaceBlock s i (q + 1) (s i * x) := by
  funext j
  simp only [replaceBlock_eq_ite]
  split_ifs <;> first | rfl | omega | exact congrArg s (by omega)

/-- Multiplying the inserted entry by the one after it. -/
private theorem replaceBlock_two_replaceBlock_self (i q : ℕ) (x : A) (s : ℕ → A) :
    replaceBlock (replaceBlock s i q x) i 2
        (replaceBlock s i q x i * replaceBlock s i q x (i + 1)) =
      replaceBlock s i (q + 1) (x * s (i + q)) := by
  funext j
  simp only [replaceBlock_eq_ite]
  split_ifs <;> first | rfl | omega | exact congrArg s (by omega) |
    exact congrArg (x * s ·) (by omega)

/-- Multiplying two entries after the inserted one. -/
private theorem replaceBlock_two_replaceBlock_add (i t q : ℕ) (x : A) (s : ℕ → A) :
    replaceBlock (replaceBlock s i q x) (i + 1 + t) 2
        (replaceBlock s i q x (i + 1 + t) * replaceBlock s i q x (i + 1 + t + 1)) =
      replaceBlock (replaceBlock s (i + q + t) 2 (s (i + q + t) * s (i + q + t + 1))) i q x := by
  funext j
  simp only [replaceBlock_eq_ite]
  split_ifs <;> first | rfl | omega | exact congrArg s (by omega) |
    exact congrArg₂ (s · * s ·) (by omega) (by omega)

/-- Multiplying two of the entries that are replaced. -/
private theorem replaceBlock_replaceBlock_two_add {m q : ℕ} (h : m < q) (i : ℕ) (x : A)
    (s : ℕ → A) :
    replaceBlock (replaceBlock s (i + m) 2 (s (i + m) * s (i + m + 1))) i q x =
      replaceBlock s i (q + 1) x := by
  funext j
  simp only [replaceBlock_eq_ite]
  split_ifs <;> first | rfl | omega | exact congrArg s (by omega)

private theorem replaceBlock_two_add_apply_add (i m : ℕ) (s : ℕ → A) (l : ℕ) :
    replaceBlock s (i + m) 2 (s (i + m) * s (i + m + 1)) (i + l) =
      replaceBlock (fun l ↦ s (i + l)) m 2 (s (i + m) * s (i + (m + 1))) l := by
  simp only [replaceBlock_eq_ite]
  split_ifs <;> first | rfl | omega

end

/-- Splitting a double sum over `i ≤ p` and `k < p` by the position of `k` relative to `i`. -/
private theorem sum_range_succ_sum_range {B : Type*} [AddCommGroup B] (c : ℕ → ℕ → B) (p : ℕ) :
    ∑ i ∈ range (p + 1), ∑ k ∈ range p, c i k =
      ∑ i ∈ range p, (∑ k ∈ range i, c (i + 1) k + c (i + 1) i + c i i +
        ∑ t ∈ range (p - 1 - i), c i (i + 1 + t)) := by
  have hsplit : ∀ i ∈ range (p + 1), ∑ k ∈ range p, c i k =
      ∑ k ∈ range i, c i k + ∑ t ∈ range (p - i), c i (i + t) := fun i hi ↦ by
    rw [← sum_range_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hi))]
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_range_succ' (fun i ↦ ∑ k ∈ range i, c i k),
    sum_range_succ (fun i ↦ ∑ t ∈ range (p - i), c i (i + t))]
  simp only [range_zero, sum_empty, add_zero, Nat.sub_self, ← sum_add_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_range_succ, show p - i = (p - 1 - i) + 1 by have := mem_range.1 hi; omega,
    sum_range_succ']
  simp only [add_zero, add_assoc, add_comm 1]
  abel

end Sequence

section Homotopy

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {p q n : ℕ}

/-- The coboundary on an initial segment of a sequence. -/
private theorem hochschildBimoduleCoboundary_apply_seq (f : (Fin p → A) →ₘₗ[R] A) (s : ℕ → A) :
    hochschildBimoduleCoboundary R A A p f (fun j ↦ s j) =
      s 0 * f (fun j ↦ s (j + 1)) +
        ∑ k ∈ range p, (-1 : ℤ) ^ (k + 1) • f (fun j ↦ replaceBlock s k 2 (s k * s (k + 1)) j) +
          (-1 : ℤ) ^ (p + 1) • (f (fun j ↦ s j) * s p) := by
  rw [hochschildBimoduleCoboundary_apply_eq_add_sum_add,
    ← Fin.sum_univ_eq_sum_range
      (fun k ↦ (-1 : ℤ) ^ (k + 1) • f (fun j ↦ replaceBlock s k 2 (s k * s (k + 1)) j))]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (s 0 * f ·) ?_)
    (sum_congr rfl fun k _ ↦ congrArg (_ • f ·) ?_)) ?_
  · rfl
  · funext j
    simp only [Fin.contractNth, replaceBlock_eq_ite, Fin.val_castSucc, Fin.val_succ]
    split_ifs with h₁ h₂ <;> simp_all
  · rfl

/-- Gerstenhaber's composition on an initial segment of a sequence. -/
private theorem gerstenhaberComp_apply_seq (f : (Fin p → A) →ₘₗ[R] A)
    (g : (Fin q → A) →ₘₗ[R] A) (h : p + q = n + 1) (s : ℕ → A) :
    f.gerstenhaberComp g h (fun j ↦ s j) =
      ∑ i ∈ range p, (-1 : ℤ) ^ (i * (q + 1)) •
        f (fun j ↦ replaceBlock s i q (g fun l ↦ s (i + l)) j) := by
  rw [MultilinearMap.gerstenhaberComp_apply, ← Fin.sum_univ_eq_sum_range
    (fun i ↦ (-1 : ℤ) ^ (i * (q + 1)) • f (fun j ↦ replaceBlock s i q (g fun l ↦ s (i + l)) j))]
  refine sum_congr rfl fun i _ ↦ congrArg (_ • ·) ?_
  rw [MultilinearMap.compAt_apply]
  refine congrArg f (funext fun j ↦ ?_)
  simp only [replaceBlock_eq_ite, dite_eq_ite]

/-- A multilinear map is linear in the inserted entry. -/
private theorem exists_linearMap_apply_replaceBlock (f : (Fin p → A) →ₘₗ[R] A) {i : ℕ} (hi : i < p)
    (s : ℕ → A) :
    ∃ φ : A →ₗ[R] A, ∀ x, f (fun j ↦ replaceBlock s i (q + 1) x j) = φ x := by
  refine ⟨f.toLinearMap (fun j ↦ replaceBlock s i (q + 1) 0 j) ⟨i, hi⟩, fun x ↦ ?_⟩
  rw [MultilinearMap.toLinearMap_apply]
  refine congrArg f (funext fun j ↦ ?_)
  simp only [replaceBlock_eq_ite, Function.update_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- The terms of the homotopy formula in which the value of `g` is, or is about to be, the
`i`-th argument of `f` cancel. -/
private theorem homotopy_term (f : (Fin p → A) →ₘₗ[R] A) (g : (Fin q → A) →ₘₗ[R] A)
    (h : p + q = n + 1) (s : ℕ → A) {i : ℕ} (hi : i < p) :
    (-1 : ℤ) ^ ((i + 1) * (q + 1)) • (replaceBlock s (i + 1) q (g fun l ↦ s (i + 1 + l)) 0 *
          f fun j ↦ replaceBlock s (i + 1) q (g fun l ↦ s (i + 1 + l)) (j + 1)) +
        (∑ k ∈ range i, (-1 : ℤ) ^ ((i + 1) * (q + 1)) • (-1 : ℤ) ^ (k + 1) •
            f (fun j ↦ replaceBlock (replaceBlock s (i + 1) q (g fun l ↦ s (i + 1 + l))) k 2
              (replaceBlock s (i + 1) q (g fun l ↦ s (i + 1 + l)) k *
                replaceBlock s (i + 1) q (g fun l ↦ s (i + 1 + l)) (k + 1)) j) +
          (-1 : ℤ) ^ ((i + 1) * (q + 1)) • (-1 : ℤ) ^ (i + 1) •
            f (fun j ↦ replaceBlock (replaceBlock s (i + 1) q (g fun l ↦ s (i + 1 + l))) i 2
              (replaceBlock s (i + 1) q (g fun l ↦ s (i + 1 + l)) i *
                replaceBlock s (i + 1) q (g fun l ↦ s (i + 1 + l)) (i + 1)) j) +
          (-1 : ℤ) ^ (i * (q + 1)) • (-1 : ℤ) ^ (i + 1) •
            f (fun j ↦ replaceBlock (replaceBlock s i q (g fun l ↦ s (i + l))) i 2
              (replaceBlock s i q (g fun l ↦ s (i + l)) i *
                replaceBlock s i q (g fun l ↦ s (i + l)) (i + 1)) j) +
          ∑ t ∈ range (p - 1 - i), (-1 : ℤ) ^ (i * (q + 1)) • (-1 : ℤ) ^ (i + 1 + t + 1) •
            f (fun j ↦ replaceBlock (replaceBlock s i q (g fun l ↦ s (i + l))) (i + 1 + t) 2
              (replaceBlock s i q (g fun l ↦ s (i + l)) (i + 1 + t) *
                replaceBlock s i q (g fun l ↦ s (i + l)) (i + 1 + t + 1)) j)) +
        (-1 : ℤ) ^ (i * (q + 1)) • (-1 : ℤ) ^ (p + 1) •
          (f (fun j ↦ replaceBlock s i q (g fun l ↦ s (i + l)) j) *
            replaceBlock s i q (g fun l ↦ s (i + l)) p) +
      (-1 : ℤ) ^ q • (s 0 * ((-1 : ℤ) ^ (i * (q + 1)) •
            f fun j ↦ replaceBlock (fun j ↦ s (j + 1)) i q (g fun l ↦ s (i + l + 1)) j) +
          ∑ k ∈ range n, (-1 : ℤ) ^ (k + 1) • (-1 : ℤ) ^ (i * (q + 1)) •
            f (fun j ↦ replaceBlock (replaceBlock s k 2 (s k * s (k + 1))) i q
              (g fun l ↦ replaceBlock s k 2 (s k * s (k + 1)) (i + l)) j) +
          (-1 : ℤ) ^ (n + 1) • (((-1 : ℤ) ^ (i * (q + 1)) •
            f fun j ↦ replaceBlock s i q (g fun l ↦ s (i + l)) j) * s n) -
        (-1 : ℤ) ^ (i * (q + 1 + 1)) •
          f fun j ↦ replaceBlock s i (q + 1) (s (i + 0) * (g fun l ↦ s (i + (l + 1))) +
            ∑ k ∈ range q, (-1 : ℤ) ^ (k + 1) •
              g (fun l ↦ replaceBlock (fun l ↦ s (i + l)) k 2 (s (i + k) * s (i + (k + 1))) l) +
              (-1 : ℤ) ^ (q + 1) • ((g fun l ↦ s (i + l)) * s (i + q))) j) = 0 := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_replaceBlock (q := q) f hi s
  obtain ⟨r, rfl⟩ : ∃ r, p = i + 1 + r := ⟨p - (i + 1), by omega⟩
  obtain rfl : n = i + q + r := by omega
  -- Split the sum over the product terms of `δ(f ∘ g)` into the products before, inside and after
  -- the arguments of `g`.
  rw [show i + 1 + r - 1 - i = r by omega, sum_range_add, sum_range_add]
  have hbefore : ∀ k ∈ range i, (-1 : ℤ) ^ (k + 1) • (-1 : ℤ) ^ (i * (q + 1)) •
      f (fun j ↦ replaceBlock (replaceBlock s k 2 (s k * s (k + 1))) i q
        (g fun l ↦ replaceBlock s k 2 (s k * s (k + 1)) (i + l)) j) =
        (-1 : ℤ) ^ (k + 1) • (-1 : ℤ) ^ (i * (q + 1)) •
          f (fun j ↦ replaceBlock (replaceBlock s (i + 1) q (g fun l ↦ s (i + 1 + l))) k 2
            (replaceBlock s (i + 1) q (g fun l ↦ s (i + 1 + l)) k *
              replaceBlock s (i + 1) q (g fun l ↦ s (i + 1 + l)) (k + 1)) j) := fun k hk ↦ by
    rw [replaceBlock_two_replaceBlock_succ_of_lt (mem_range.1 hk)]
    simp only [replaceBlock_two_add_of_lt (mem_range.1 hk)]
  have hinside : ∀ m ∈ range q, (-1 : ℤ) ^ (i + m + 1) • (-1 : ℤ) ^ (i * (q + 1)) •
      f (fun j ↦ replaceBlock (replaceBlock s (i + m) 2 (s (i + m) * s (i + m + 1))) i q
        (g fun l ↦ replaceBlock s (i + m) 2 (s (i + m) * s (i + m + 1)) (i + l)) j) =
        (-1 : ℤ) ^ (i + m + 1) • (-1 : ℤ) ^ (i * (q + 1)) •
          φ (g fun l ↦ replaceBlock (fun l ↦ s (i + l)) m 2 (s (i + m) * s (i + (m + 1))) l) :=
      fun m hm ↦ by
        simp only [replaceBlock_replaceBlock_two_add (mem_range.1 hm), hφ,
          replaceBlock_two_add_apply_add]
  have hafter : ∀ t ∈ range r, (-1 : ℤ) ^ (i + q + t + 1) • (-1 : ℤ) ^ (i * (q + 1)) •
      f (fun j ↦ replaceBlock (replaceBlock s (i + q + t) 2 (s (i + q + t) * s (i + q + t + 1))) i q
        (g fun l ↦ replaceBlock s (i + q + t) 2 (s (i + q + t) * s (i + q + t + 1)) (i + l)) j) =
        (-1 : ℤ) ^ (i + q + t + 1) • (-1 : ℤ) ^ (i * (q + 1)) •
          f (fun j ↦ replaceBlock (replaceBlock s i q (g fun l ↦ s (i + l))) (i + 1 + t) 2
            (replaceBlock s i q (g fun l ↦ s (i + l)) (i + 1 + t) *
              replaceBlock s i q (g fun l ↦ s (i + l)) (i + 1 + t + 1)) j) := fun t _ ↦ by
    rw [replaceBlock_two_replaceBlock_add, replaceBlock_add_add_two]
  rw [sum_congr rfl hbefore, sum_congr rfl hinside, sum_congr rfl hafter]
  have hshift : (fun l : Fin q ↦ s (i + 1 + l)) = fun l : Fin q ↦ s (i + l + 1) :=
    funext fun l ↦ congrArg s (Nat.add_right_comm i 1 l)
  have hlast : replaceBlock s i q (g fun l ↦ s (i + l)) (i + 1 + r) = s (i + q + r) := by
    rw [replaceBlock_of_gt _ _ _ _ (by omega), show i + 1 + r + q - 1 = i + q + r by omega]
  rw [hlast]
  simp only [replaceBlock_two_replaceBlock_succ_self, replaceBlock_two_replaceBlock_self]
  simp only [hφ, hshift, replaceBlock_succ_succ, replaceBlock_of_lt _ _ _ _ (Nat.succ_pos i),
    _root_.map_add, map_sum, map_zsmul, add_zero, ← add_assoc]
  -- The remaining terms cancel in pairs, with signs that depend on the parities of `i`, `q`, `r`.
  simp only [smul_add, smul_sub, smul_sum, mul_smul_comm, smul_mul_assoc, smul_smul]
  have hsign (m : ℕ) : (-1 : ℤ) ^ m = 1 ∨ (-1 : ℤ) ^ m = -1 := neg_one_pow_eq_or ℤ m
  rcases hsign i with hi' | hi' <;> rcases hsign q with hq | hq <;> rcases hsign r with hr | hr <;>
    simp only [pow_add, pow_mul, pow_one, hi', hq, hr, one_pow, one_mul, mul_one, neg_mul, mul_neg,
      neg_neg, neg_smul, one_smul, sum_neg_distrib] <;> abel

/-- Every tuple is an initial segment of a sequence. -/
private theorem exists_seq (a : Fin n → A) : ∃ s : ℕ → A, a = fun j : Fin n ↦ s j :=
  ⟨fun j ↦ if h : j < n then a ⟨j, h⟩ else 0, funext fun j ↦ by simp⟩

/-- **Gerstenhaber's homotopy formula**: for a `p`-cochain `f` and a `q`-cochain `g` of an algebra
`A` with coefficients in `A`, with `p + q ≥ 1`,

`g ∪ f - (-1)^(pq) f ∪ g = δf ∘ g + (-1)^q (δ(f ∘ g) - f ∘ δg)`,

where `∘` is `MultilinearMap.gerstenhaberComp`. So the cup product is commutative up to a homotopy
given by Gerstenhaber's composition. For `p = q = 0` see
`TauCeti.hochschildCupProduct_zero_zero_sub`. -/
theorem hochschildCupProduct_sub_smul_hochschildCupProduct (f : (Fin p → A) →ₘₗ[R] A)
    (g : (Fin q → A) →ₘₗ[R] A) (h : p + q = n + 1) :
    hochschildCupProduct R A q p (n + 1) ((add_comm q p).trans h) g f -
        (-1 : ℤ) ^ (p * q) • hochschildCupProduct R A p q (n + 1) h f g =
      (hochschildBimoduleCoboundary R A A p f).gerstenhaberComp g (by omega) +
        (-1 : ℤ) ^ q • (hochschildBimoduleCoboundary R A A n (f.gerstenhaberComp g h) -
          f.gerstenhaberComp (hochschildBimoduleCoboundary R A A q g) (by omega)) := by
  ext a
  obtain ⟨s, rfl⟩ := exists_seq a
  have hf (i : ℕ) :=
    hochschildBimoduleCoboundary_apply_seq f (replaceBlock s i q (g fun l ↦ s (i + l)))
  have hg (i : ℕ) := hochschildBimoduleCoboundary_apply_seq g (fun l ↦ s (i + l))
  have hfg := gerstenhaberComp_apply_seq f g h (fun j ↦ s (j + 1))
  have hfirst : hochschildCupProduct R A q p (n + 1) ((add_comm q p).trans h) g f (fun j ↦ s j) =
      replaceBlock s 0 q (g fun l ↦ s (0 + l)) 0 *
        f fun j ↦ replaceBlock s 0 q (g fun l ↦ s (0 + l)) (j + 1) := by
    simp only [hochschildCupProduct_apply, replaceBlock_self, replaceBlock_zero_succ, zero_add,
      Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, add_comm q]
  have hlast : hochschildCupProduct R A p q (n + 1) h f g (fun j ↦ s j) =
      f (fun j ↦ replaceBlock s p q (g fun l ↦ s (p + l)) j) *
        replaceBlock s p q (g fun l ↦ s (p + l)) p := by
    simp only [hochschildCupProduct_apply, replaceBlock_self,
      replaceBlock_of_lt _ _ _ _ (Fin.is_lt _), Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  have key := sum_eq_zero fun i (hi : i ∈ range p) ↦ homotopy_term f g h s (mem_range.1 hi)
  rw [sub_apply, smul_apply, hfirst, hlast,
    add_apply, smul_apply, sub_apply,
    gerstenhaberComp_apply_seq, gerstenhaberComp_apply_seq,
    hochschildBimoduleCoboundary_apply_seq, hfg]
  simp only [hf, hg, gerstenhaberComp_apply_seq]
  simp only [smul_add, smul_sub, sum_add_distrib, sum_sub_distrib, smul_sum, mul_sum, sum_mul]
    at key ⊢
  rw [sum_range_succ_sum_range, sum_range_succ', sum_range_succ (fun i ↦ (-1 : ℤ) ^ (i * (q + 1)) •
    (-1 : ℤ) ^ (p + 1) • (f (fun j ↦ replaceBlock s i q (g fun l ↦ s (i + l)) j) *
            replaceBlock s i q (g fun l ↦ s (i + l)) p)), sum_comm (s := range n)]
  simp only [sum_add_distrib]
  have hsign : (-1 : ℤ) ^ (p * (q + 1)) * (-1 : ℤ) ^ (p + 1) = -(-1 : ℤ) ^ (p * q) := by
    rw [mul_add_one, pow_add, pow_succ, mul_assoc, ← mul_assoc ((-1 : ℤ) ^ p), ← mul_pow]
    simp
  rw [smul_smul ((-1 : ℤ) ^ (p * (q + 1))), hsign, neg_smul, Nat.zero_mul, pow_zero, one_smul,
    ← sub_eq_zero, ← neg_eq_zero, ← key]
  abel

/-- The case `p = q = 0` of Gerstenhaber's homotopy formula, where `f ∘ g` and `f ∘ δg` are absent:
`g ∪ f - f ∪ g = δf ∘ g` for degree-zero cochains `f` and `g`. -/
theorem hochschildCupProduct_zero_zero_sub (f g : (Fin 0 → A) →ₘₗ[R] A) :
    hochschildCupProduct R A 0 0 0 rfl g f - hochschildCupProduct R A 0 0 0 rfl f g =
      (hochschildBimoduleCoboundary R A A 0 f).gerstenhaberComp g rfl := by
  ext a
  obtain ⟨s, rfl⟩ := exists_seq a
  have hf := hochschildBimoduleCoboundary_apply_seq f (replaceBlock s 0 0 (g fun l ↦ s (0 + l)))
  have hz (φ : (Fin 0 → A) →ₘₗ[R] A) (u v : Fin 0 → A) : φ u = φ v :=
    congrArg φ (Subsingleton.elim u v)
  rw [sub_apply, hochschildCupProduct_apply, hochschildCupProduct_apply,
    gerstenhaberComp_apply_seq, sum_range_one, hf, replaceBlock_self]
  simp only [range_zero, sum_empty, zero_mul, pow_zero, one_smul, add_zero, zero_add, pow_one,
    neg_smul, ← sub_eq_add_neg]
  exact congrArg₂ (· - ·) (congrArg₂ (· * ·) (hz g _ _) (hz f _ _))
    (congrArg₂ (· * ·) (hz f _ _) (hz g _ _))

/-- **Graded commutativity of the cup product, on cocycles**: for a `p`-cocycle `f` and a
`q`-cocycle `g`, the cochain `g ∪ f - (-1)^(pq) f ∪ g` is a coboundary. -/
theorem hochschildCupProduct_sub_smul_mem_hochschildBimoduleCoboundaries (h : p + q = n)
    {f : (Fin p → A) →ₘₗ[R] A} {g : (Fin q → A) →ₘₗ[R] A}
    (hf : f ∈ hochschildBimoduleCocycles R A A p) (hg : g ∈ hochschildBimoduleCocycles R A A q) :
    hochschildCupProduct R A q p n ((add_comm q p).trans h) g f -
        (-1 : ℤ) ^ (p * q) • hochschildCupProduct R A p q n h f g ∈
      hochschildBimoduleCoboundaries R A A n := by
  rw [mem_hochschildBimoduleCocycles_iff] at hf hg
  cases n with
  | zero =>
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    rw [Nat.zero_mul, pow_zero, one_smul, hochschildCupProduct_zero_zero_sub, hf,
      MultilinearMap.gerstenhaberComp_zero_left]
    exact Submodule.zero_mem _
  | succ n =>
    refine mem_hochschildBimoduleCoboundaries_succ_iff.2
      ⟨(-1 : ℤ) ^ q • f.gerstenhaberComp g h, ?_⟩
    rw [hochschildCupProduct_sub_smul_hochschildCupProduct, hf, hg, map_zsmul,
      MultilinearMap.gerstenhaberComp_zero_left, MultilinearMap.gerstenhaberComp_zero_right,
      zero_add, sub_zero]

end Homotopy

section Cohomology

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {p q n : ℕ}

/-- **Graded commutativity of the cup product on Hochschild cohomology**:
`β ∪ α = (-1)^{pq} α ∪ β` for `α ∈ HHᵖ(A, A)` and `β ∈ HH^q(A, A)`. -/
theorem hochschildBimoduleCohomology.cup_comm (h : p + q = n)
    (α : hochschildBimoduleCohomology R A A p) (β : hochschildBimoduleCohomology R A A q) :
    cup R A q p n ((add_comm q p).trans h) β α = (-1 : ℤ) ^ (p * q) • cup R A p q n h α β := by
  obtain ⟨f, rfl⟩ := mk_surjective R A A p α
  obtain ⟨g, rfl⟩ := mk_surjective R A A q β
  rw [cup_mk_mk, cup_mk_mk, ← map_zsmul, mk_eq_mk_iff]
  exact hochschildCupProduct_sub_smul_mem_hochschildBimoduleCoboundaries h f.property g.property

end Cohomology

end TauCeti
