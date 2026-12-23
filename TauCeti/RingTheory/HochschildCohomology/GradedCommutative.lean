/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Multilinear.Gerstenhaber
public import TauCeti.RingTheory.HochschildCohomology.CupProduct.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.Nat.SeqBlock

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
(`TauCeti.hochschildBimoduleCohomology.cup_gradedComm`).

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

Each of these cancellations is a separate lemma, and the homotopy formula is their sum.

## Main results

* `TauCeti.hochschildCupProduct_sub_smul_hochschildCupProduct`: the homotopy formula for
  `p + q ≥ 1`.
* `TauCeti.hochschildCupProduct_zero_zero_sub`: its case `p = q = 0`.
* `TauCeti.hochschildCupProduct_sub_smul_mem_hochschildBimoduleCoboundaries`: for cocycles `f` and
  `g`, `g ∪ f - (-1)^{pq} f ∪ g` is a coboundary.
* `TauCeti.hochschildCupProduct_one_one_add`: for cocycles `f` and `g` of degree one,
  `f ∪ g + g ∪ f = -δ(f ∘ g)`.
* `TauCeti.hochschildBimoduleCohomology.cup_gradedComm`: the cup product on Hochschild cohomology is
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

section Homotopy

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {p q n : ℕ}

/-! ### Cochains on sequences

The two sides of the homotopy formula are compared on tuples that are initial segments of a
sequence `s : ℕ → A` (`TauCeti.exists_eq_seqBlock`), where the positions of the arguments are
natural numbers. Inserting the value of `g` and multiplying two neighbouring arguments both
replace a block of entries of `s` by one entry, `TauCeti.replaceBlock`
(`MultilinearMap.gerstenhaberComp_apply_seq`, `TauCeti.hochschildBimoduleCoboundary_apply_seq`),
and the lemmas of `TauCeti/LinearAlgebra/Graded/Insertion.lean` commute these replacements. -/

/-- A multilinear map is linear in the inserted entry. -/
private theorem exists_linearMap_apply_replaceBlock (f : (Fin p → A) →ₘₗ[R] A) {i : ℕ} (hi : i < p)
    (s : ℕ → A) :
    ∃ φ : A →ₗ[R] A, ∀ x, f (fun j ↦ replaceBlock s i (q + 1) x j) = φ x := by
  refine ⟨f.toLinearMap (fun j ↦ replaceBlock s i (q + 1) 0 j) ⟨i, hi⟩, fun x ↦ ?_⟩
  rw [MultilinearMap.toLinearMap_apply]
  refine congrArg f (funext fun j ↦ ?_)
  simp only [replaceBlock_apply, Function.update_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- `f ∘ δg` on an initial segment of a sequence, split along the three groups of terms of `δg`:
the first outer terms, the products of two neighbouring arguments of `g`, and the last outer
terms. -/
private theorem gerstenhaberComp_hochschildBimoduleCoboundary_apply_seq
    (f : (Fin p → A) →ₘₗ[R] A) (g : (Fin q → A) →ₘₗ[R] A) (h : p + (q + 1) = n + 1 + 1)
    (s : ℕ → A) :
    f.gerstenhaberComp (hochschildBimoduleCoboundary R A A q g) h (fun j ↦ s j) =
      ∑ i ∈ range p, (-1 : ℤ) ^ (i * (q + 2)) •
          f (fun j ↦ replaceBlock s i (q + 1) (s i * g fun l ↦ s (i + (l + 1))) j) +
        ∑ i ∈ range p, ∑ m ∈ range q, (-1 : ℤ) ^ (i * (q + 2)) • (-1 : ℤ) ^ (m + 1) •
          f (fun j ↦ replaceBlock s i (q + 1)
            (g fun l ↦ replaceBlock (fun l ↦ s (i + l)) m 2 (s (i + m) * s (i + (m + 1))) l) j) +
        ∑ i ∈ range p, (-1 : ℤ) ^ (i * (q + 2)) • (-1 : ℤ) ^ (q + 1) •
          f (fun j ↦ replaceBlock s i (q + 1) ((g fun l ↦ s (i + l)) * s (i + q)) j) := by
  rw [MultilinearMap.gerstenhaberComp_apply_seq, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_replaceBlock (q := q) f (mem_range.1 hi) s
  simp only [hφ, hochschildBimoduleCoboundary_apply_seq g (fun l ↦ s (i + l)), smul_eq_mul,
    op_smul_eq_mul, add_zero, _root_.map_add, map_sum, map_zsmul, smul_add, smul_sum]

/-! ### The cancellations

For cochains `f` and `g` of degrees `p` and `q` and a sequence `s`, write `xᵢ` for `s` with the
block `(sᵢ, …, sᵢ₊q₋₁)` replaced by the value of `g` on it, so that
`(f ∘ g)(s) = ∑_{i < p} (-1)^{i(q+1)} f(xᵢ)`. Each lemma below pairs a group of terms of
`(δf ∘ g)(s) = ∑_{i ≤ p} (-1)^{i(q+1)} δf(xᵢ)` with a group of terms of `δ(f ∘ g)(s)` or of
`(f ∘ δg)(s)`. -/

/-- The first outer terms of `δf ∘ g`: the one in which `g` fills the first argument is `g ∪ f`,
and the others cancel against the first outer term of `δ(f ∘ g)`. -/
private theorem sum_first_outer (f : (Fin p → A) →ₘₗ[R] A) (g : (Fin q → A) →ₘₗ[R] A)
    (h : p + q = n + 1) (s : ℕ → A) :
    ∑ i ∈ range (p + 1), (-1 : ℤ) ^ (i * (q + 1)) •
        (replaceBlock s i q (g fun l ↦ s (i + l)) 0 *
          f fun j ↦ replaceBlock s i q (g fun l ↦ s (i + l)) (j + 1)) =
      hochschildCupProduct R A q p (n + 1) ((add_comm q p).trans h) g f (fun j ↦ s j) -
        (-1 : ℤ) ^ q • (s 0 * f.gerstenhaberComp g h (fun j ↦ s (j + 1))) := by
  have hfirst : hochschildCupProduct R A q p (n + 1) ((add_comm q p).trans h) g f (fun j ↦ s j) =
      replaceBlock s 0 q (g fun l ↦ s (0 + l)) 0 *
        f fun j ↦ replaceBlock s 0 q (g fun l ↦ s (0 + l)) (j + 1) := by
    simp only [hochschildCupProduct_apply, replaceBlock_self, replaceBlock_zero_succ, zero_add,
      Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, add_comm q]
  -- When the value of `g` is the `(i + 1)`-th argument, the first argument is `s 0`.
  have hterm (i : ℕ) : (-1 : ℤ) ^ ((i + 1) * (q + 1)) •
      (replaceBlock s (i + 1) q (g fun l ↦ s (i + 1 + l)) 0 *
        f fun j ↦ replaceBlock s (i + 1) q (g fun l ↦ s (i + 1 + l)) (j + 1)) =
      -((-1 : ℤ) ^ q • (s 0 * (-1 : ℤ) ^ (i * (q + 1)) •
        f fun j ↦ replaceBlock (fun j ↦ s (j + 1)) i q (g fun l ↦ s (i + l + 1)) j)) := by
    have hshift : (fun l : Fin q ↦ s (i + 1 + l)) = fun l : Fin q ↦ s (i + l + 1) :=
      funext fun l ↦ congrArg s (by omega)
    simp only [replaceBlock_of_lt _ _ _ _ (Nat.succ_pos i), replaceBlock_succ_succ, hshift,
      mul_smul_comm]
    module
  simp only [sum_range_succ', hterm, hfirst,
    MultilinearMap.gerstenhaberComp_apply_seq f g h (fun j ↦ s (j + 1)), mul_sum, smul_sum,
    sum_neg_distrib]
  module

/-- The last outer terms of `δf ∘ g`: the one in which `g` fills the last argument is
`-(-1)^{pq} f ∪ g`, and the others cancel against the last outer term of `δ(f ∘ g)`. -/
private theorem sum_last_outer (f : (Fin p → A) →ₘₗ[R] A) (g : (Fin q → A) →ₘₗ[R] A)
    (h : p + q = n + 1) (s : ℕ → A) :
    ∑ i ∈ range (p + 1), (-1 : ℤ) ^ (i * (q + 1)) • (-1 : ℤ) ^ (p + 1) •
        (f (fun j ↦ replaceBlock s i q (g fun l ↦ s (i + l)) j) *
          replaceBlock s i q (g fun l ↦ s (i + l)) p) =
      -((-1 : ℤ) ^ (p * q) • hochschildCupProduct R A p q (n + 1) h f g (fun j ↦ s j)) -
        (-1 : ℤ) ^ q • (-1 : ℤ) ^ (n + 1) • (f.gerstenhaberComp g h (fun j ↦ s j) * s n) := by
  have hlast : hochschildCupProduct R A p q (n + 1) h f g (fun j ↦ s j) =
      f (fun j ↦ replaceBlock s p q (g fun l ↦ s (p + l)) j) *
        replaceBlock s p q (g fun l ↦ s (p + l)) p := by
    simp only [hochschildCupProduct_apply, replaceBlock_self,
      replaceBlock_of_lt _ _ _ _ (Fin.is_lt _), Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  have h2 (k : ℕ) : (-1 : ℤ) ^ k * (-1) ^ k = 1 := pow_mul_pow_eq_one k (by norm_num)
  -- When the value of `g` is an argument before the last, the last argument is `s n`.
  have hterm : ∀ i ∈ range p, (-1 : ℤ) ^ (i * (q + 1)) • (-1 : ℤ) ^ (p + 1) •
      (f (fun j ↦ replaceBlock s i q (g fun l ↦ s (i + l)) j) *
        replaceBlock s i q (g fun l ↦ s (i + l)) p) =
      -((-1 : ℤ) ^ q • (-1 : ℤ) ^ (n + 1) • ((-1 : ℤ) ^ (i * (q + 1)) •
        f (fun j ↦ replaceBlock s i q (g fun l ↦ s (i + l)) j) * s n)) := fun i hi ↦ by
    rw [replaceBlock_of_gt _ _ _ _ (mem_range.1 hi), show p + q - 1 = n by omega,
      show (n + 1 : ℕ) = p + q from h.symm, smul_mul_assoc]
    linear_combination (norm := module) ((-1 : ℤ) ^ (i * (q + 1)) * (-1) ^ p * h2 q) •
      (f (fun j ↦ replaceBlock s i q (g fun l ↦ s (i + l)) j) * s n)
  rw [sum_range_succ, sum_congr rfl hterm, hlast, MultilinearMap.gerstenhaberComp_apply_seq,
    sum_mul, smul_sum, smul_sum, sum_neg_distrib]
  linear_combination (norm := module) (-(-1 : ℤ) ^ (p * q) * h2 p) •
    (f (fun j ↦ replaceBlock s p q (g fun l ↦ s (p + l)) j) *
      replaceBlock s p q (g fun l ↦ s (p + l)) p)

/-- The products of two arguments before the value of `g` in `δf ∘ g` cancel against the same
products in `δ(f ∘ g)`. -/
private theorem sum_before (f : (Fin p → A) →ₘₗ[R] A) (g : (Fin q → A) →ₘₗ[R] A) (s : ℕ → A)
    (i : ℕ) :
    ∑ k ∈ range i, (-1 : ℤ) ^ ((i + 1) * (q + 1)) • (-1 : ℤ) ^ (k + 1) •
        f (fun j ↦ replaceBlock (replaceBlock s (i + 1) q (g fun l ↦ s (i + 1 + l))) k 2
          (replaceBlock s (i + 1) q (g fun l ↦ s (i + 1 + l)) k *
            replaceBlock s (i + 1) q (g fun l ↦ s (i + 1 + l)) (k + 1)) j) =
      -((-1 : ℤ) ^ q • ∑ k ∈ range i, (-1 : ℤ) ^ (k + 1) • (-1 : ℤ) ^ (i * (q + 1)) •
        f (fun j ↦ replaceBlock (replaceBlock s k 2 (s k * s (k + 1))) i q
          (g fun l ↦ replaceBlock s k 2 (s k * s (k + 1)) (i + l)) j)) := by
  rw [smul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  -- The product is before the arguments of `g`, which are shifted by one.
  have hshift : (fun l : Fin q ↦ replaceBlock s k 2 (s k * s (k + 1)) (i + l)) =
      fun l : Fin q ↦ s (i + 1 + l) := funext fun l ↦ by
    rw [replaceBlock_of_gt _ _ _ _ (by have := mem_range.1 hk; omega)]
    exact congrArg s (by omega)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hk)
  have hcomm (v w : A) : replaceBlock (replaceBlock s (k + t + 1 + 1) q v) k 2 w =
      replaceBlock (replaceBlock s k 2 w) (k + t + 1) q v := by
    rw [show k + t + 1 + 1 = k + 2 + t by omega, show k + t + 1 = k + 1 + t by omega,
      replaceBlock_replaceBlock_comm]
  rw [replaceBlock_of_lt _ _ _ _ (show k < k + t + 1 + 1 by omega),
    replaceBlock_of_lt _ _ _ _ (show k + 1 < k + t + 1 + 1 by omega), hcomm, hshift]
  module

/-- The products of two arguments of `g` in `δ(f ∘ g)` cancel against the same products in
`f ∘ δg`. -/
private theorem sum_inside (f : (Fin p → A) →ₘₗ[R] A) (g : (Fin q → A) →ₘₗ[R] A) (s : ℕ → A)
    (i : ℕ) :
    ∑ m ∈ range q, (-1 : ℤ) ^ (i + m + 1) • (-1 : ℤ) ^ (i * (q + 1)) •
        f (fun j ↦ replaceBlock (replaceBlock s (i + m) 2 (s (i + m) * s (i + m + 1))) i q
          (g fun l ↦ replaceBlock s (i + m) 2 (s (i + m) * s (i + m + 1)) (i + l)) j) =
      ∑ m ∈ range q, (-1 : ℤ) ^ (i * (q + 2)) • (-1 : ℤ) ^ (m + 1) •
        f (fun j ↦ replaceBlock s i (q + 1)
          (g fun l ↦ replaceBlock (fun l ↦ s (i + l)) m 2 (s (i + m) * s (i + (m + 1))) l) j) := by
  refine sum_congr rfl fun m hm ↦ ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hm)
  simp only [replaceBlock_replaceBlock_add _ (Nat.le_add_right m r), replaceBlock_add_apply_add]
  module

/-- The products of two arguments after the value of `g` in `δf ∘ g` cancel against the same
products in `δ(f ∘ g)`. -/
private theorem sum_after (f : (Fin p → A) →ₘₗ[R] A) (g : (Fin q → A) →ₘₗ[R] A)
    (h : p + q = n + 1) (s : ℕ → A) (i : ℕ) :
    ∑ t ∈ range (p - 1 - i), (-1 : ℤ) ^ (i * (q + 1)) • (-1 : ℤ) ^ (i + 1 + t + 1) •
        f (fun j ↦ replaceBlock (replaceBlock s i q (g fun l ↦ s (i + l))) (i + 1 + t) 2
          (replaceBlock s i q (g fun l ↦ s (i + l)) (i + 1 + t) *
            replaceBlock s i q (g fun l ↦ s (i + l)) (i + 1 + t + 1)) j) =
      -((-1 : ℤ) ^ q • ∑ t ∈ range (n - i - q), (-1 : ℤ) ^ (i + q + t + 1) •
        (-1 : ℤ) ^ (i * (q + 1)) •
          f (fun j ↦ replaceBlock (replaceBlock s (i + q + t) 2 (s (i + q + t) * s (i + q + t + 1)))
            i q (g fun l ↦ replaceBlock s (i + q + t) 2 (s (i + q + t) * s (i + q + t + 1))
              (i + l)) j)) := by
  have h2 : (-1 : ℤ) ^ q * (-1) ^ q = 1 := pow_mul_pow_eq_one q (by norm_num)
  rw [show n - i - q = p - 1 - i by omega, smul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  -- The product is after the arguments of `g`, which are unchanged.
  have hblock : (fun l : Fin q ↦
      replaceBlock s (i + q + t) 2 (s (i + q + t) * s (i + q + t + 1)) (i + l)) =
      fun l : Fin q ↦ s (i + l) := funext fun l ↦ replaceBlock_of_lt _ _ _ _ (by omega)
  rw [replaceBlock_of_gt _ _ _ _ (show i < i + 1 + t by omega),
    replaceBlock_of_gt _ _ _ _ (show i < i + 1 + t + 1 by omega),
    show i + 1 + t + q - 1 = i + q + t by omega,
    show i + 1 + t + 1 + q - 1 = i + q + t + 1 by omega, replaceBlock_replaceBlock_comm, hblock]
  linear_combination (norm := module) ((-1 : ℤ) ^ (i * (q + 1)) * (-1) ^ (i + t + 1) * h2) •
    f (fun j ↦ replaceBlock (replaceBlock s (i + q + t) 2 (s (i + q + t) * s (i + q + t + 1)))
      i q (g fun l ↦ s (i + l)) j)

/-- The product of the value of `g` with the argument before it in `δf ∘ g` cancels against the
first outer term of `δg` in `f ∘ δg`. -/
private theorem neighbour_before (f : (Fin p → A) →ₘₗ[R] A) (g : (Fin q → A) →ₘₗ[R] A)
    (s : ℕ → A) (i : ℕ) :
    (-1 : ℤ) ^ ((i + 1) * (q + 1)) • (-1 : ℤ) ^ (i + 1) •
        f (fun j ↦ replaceBlock (replaceBlock s (i + 1) q (g fun l ↦ s (i + 1 + l))) i 2
          (replaceBlock s (i + 1) q (g fun l ↦ s (i + 1 + l)) i *
            replaceBlock s (i + 1) q (g fun l ↦ s (i + 1 + l)) (i + 1)) j) =
      (-1 : ℤ) ^ q • (-1 : ℤ) ^ (i * (q + 2)) •
        f (fun j ↦ replaceBlock s i (q + 1) (s i * g fun l ↦ s (i + (l + 1))) j) := by
  have hshift : (fun l : Fin q ↦ s (i + 1 + l)) = fun l : Fin q ↦ s (i + (l + 1)) :=
    funext fun l ↦ congrArg s (by omega)
  have hblock (v w : A) :
      replaceBlock (replaceBlock s (i + 1) q v) i 2 w = replaceBlock s i (q + 1) w := by
    rw [replaceBlock_replaceBlock_add s le_rfl i q w v, add_comm 1 q]
  rw [replaceBlock_of_lt _ _ _ _ i.lt_add_one, replaceBlock_self, hblock, hshift]
  module

/-- The product of the value of `g` with the argument after it in `δf ∘ g` cancels against the
last outer term of `δg` in `f ∘ δg`. -/
private theorem neighbour_after (f : (Fin p → A) →ₘₗ[R] A) (g : (Fin q → A) →ₘₗ[R] A)
    (s : ℕ → A) (i : ℕ) :
    (-1 : ℤ) ^ (i * (q + 1)) • (-1 : ℤ) ^ (i + 1) •
        f (fun j ↦ replaceBlock (replaceBlock s i q (g fun l ↦ s (i + l))) i 2
          (replaceBlock s i q (g fun l ↦ s (i + l)) i *
            replaceBlock s i q (g fun l ↦ s (i + l)) (i + 1)) j) =
      (-1 : ℤ) ^ q • (-1 : ℤ) ^ (i * (q + 2)) • (-1 : ℤ) ^ (q + 1) •
        f (fun j ↦ replaceBlock s i (q + 1) ((g fun l ↦ s (i + l)) * s (i + q)) j) := by
  have h2 : (-1 : ℤ) ^ q * (-1) ^ q = 1 := pow_mul_pow_eq_one q (by norm_num)
  have hblock (v w : A) :
      replaceBlock (replaceBlock s i q v) i 2 w = replaceBlock s i (q + 1) w :=
    (replaceBlock_replaceBlock_add s zero_le_one i q w v).trans (by rw [add_comm 1 q])
  rw [replaceBlock_self, replaceBlock_of_gt _ _ _ _ i.lt_add_one,
    show i + 1 + q - 1 = i + q by omega, hblock]
  linear_combination (norm := module) (-((-1 : ℤ) ^ (i * (q + 1)) * (-1) ^ (i + 1)) * h2) •
    f (fun j ↦ replaceBlock s i (q + 1) ((g fun l ↦ s (i + l)) * s (i + q)) j)

/-- The products of two neighbouring arguments in `δf ∘ g` cancel against `δ(f ∘ g)` and `f ∘ δg`,
except for those of the value of `g` with a neighbour, which are not in `δ(f ∘ g)`. -/
private theorem sum_inner (f : (Fin p → A) →ₘₗ[R] A) (g : (Fin q → A) →ₘₗ[R] A)
    (h : p + q = n + 1) (s : ℕ → A) :
    ∑ i ∈ range (p + 1), (-1 : ℤ) ^ (i * (q + 1)) • ∑ k ∈ range p, (-1 : ℤ) ^ (k + 1) •
        f (fun j ↦ replaceBlock (replaceBlock s i q (g fun l ↦ s (i + l))) k 2
          (replaceBlock s i q (g fun l ↦ s (i + l)) k *
            replaceBlock s i q (g fun l ↦ s (i + l)) (k + 1)) j) =
      (-1 : ℤ) ^ q • (f.gerstenhaberComp (hochschildBimoduleCoboundary R A A q g)
          (show p + (q + 1) = n + 1 + 1 by omega) (fun j ↦ s j) -
        ∑ k ∈ range n, (-1 : ℤ) ^ (k + 1) •
          f.gerstenhaberComp g h (fun j ↦ replaceBlock s k 2 (s k * s (k + 1)) j)) := by
  rw [gerstenhaberComp_hochschildBimoduleCoboundary_apply_seq]
  simp only [MultilinearMap.gerstenhaberComp_apply_seq, smul_sum]
  rw [sum_comm (s := range n), sum_range_succ_sum_range, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_range_add_add _ (show i + q ≤ n by have := mem_range.1 hi; omega), sum_before,
    neighbour_before, neighbour_after, sum_after f g h, sum_inside]
  module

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
  obtain ⟨s, rfl⟩ : ∃ s : ℕ → A, a = fun j : Fin _ ↦ s j :=
    (exists_eq_seqBlock a).imp fun s hs ↦ hs.trans (funext fun j ↦ by rw [seqBlock_apply, zero_add])
  rw [sub_apply, smul_apply, add_apply, smul_apply, sub_apply,
    MultilinearMap.gerstenhaberComp_apply_seq,
    hochschildBimoduleCoboundary_apply_seq (f.gerstenhaberComp g h)]
  simp only [hochschildBimoduleCoboundary_apply_seq f, smul_eq_mul, op_smul_eq_mul, smul_add,
    sum_add_distrib]
  rw [sum_first_outer f g h, sum_last_outer f g h, sum_inner f g h]
  module

/-- The case `p = q = 0` of Gerstenhaber's homotopy formula, where `f ∘ g` and `f ∘ δg` are absent:
`g ∪ f - f ∪ g = δf ∘ g` for degree-zero cochains `f` and `g`. -/
theorem hochschildCupProduct_zero_zero_sub (f g : (Fin 0 → A) →ₘₗ[R] A) :
    hochschildCupProduct R A 0 0 0 rfl g f - hochschildCupProduct R A 0 0 0 rfl f g =
      (hochschildBimoduleCoboundary R A A 0 f).gerstenhaberComp g rfl := by
  ext a
  obtain ⟨s, rfl⟩ : ∃ s : ℕ → A, a = fun j : Fin _ ↦ s j :=
    (exists_eq_seqBlock a).imp fun s hs ↦ hs.trans (funext fun j ↦ by rw [seqBlock_apply, zero_add])
  have hf := hochschildBimoduleCoboundary_apply_seq f (replaceBlock s 0 0 (g fun l ↦ s (0 + l)))
  have hz (φ : (Fin 0 → A) →ₘₗ[R] A) (u v : Fin 0 → A) : φ u = φ v :=
    congrArg φ (Subsingleton.elim u v)
  rw [sub_apply, hochschildCupProduct_apply, hochschildCupProduct_apply,
    MultilinearMap.gerstenhaberComp_apply_seq, sum_range_one, hf, replaceBlock_self]
  simp only [range_zero, sum_empty, smul_eq_mul, op_smul_eq_mul, zero_mul, pow_zero, one_smul,
    add_zero, zero_add, pow_one, neg_smul, ← sub_eq_add_neg]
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

/-- **Graded commutativity in degree one**: for Hochschild cocycles `f` and `g` of degree one,
that is, derivations of `A`, `f ∪ g + g ∪ f = -δ(f ∘ g)`. -/
theorem hochschildCupProduct_one_one_add {f g : (Fin 1 → A) →ₘₗ[R] A}
    (hf : f ∈ hochschildBimoduleCocycles R A A 1) (hg : g ∈ hochschildBimoduleCocycles R A A 1) :
    hochschildCupProduct R A 1 1 2 rfl f g + hochschildCupProduct R A 1 1 2 rfl g f =
      -hochschildBimoduleCoboundary R A A 1 (f.gerstenhaberComp g rfl) := by
  rw [mem_hochschildBimoduleCocycles_iff] at hf hg
  have h := hochschildCupProduct_sub_smul_hochschildCupProduct (n := 1) f g rfl
  rw [hf, hg] at h
  simp only [MultilinearMap.gerstenhaberComp_zero_left, MultilinearMap.gerstenhaberComp_zero_right,
    sub_zero, zero_add] at h
  linear_combination (norm := module) h

end Homotopy

section Cohomology

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {p q n : ℕ}

/-- **Graded commutativity of the cup product on Hochschild cohomology**:
`β ∪ α = (-1)^{pq} α ∪ β` for `α ∈ HHᵖ(A, A)` and `β ∈ HH^q(A, A)`. -/
theorem hochschildBimoduleCohomology.cup_gradedComm (h : p + q = n)
    (α : hochschildBimoduleCohomology R A A p) (β : hochschildBimoduleCohomology R A A q) :
    cup R A q p n ((add_comm q p).trans h) β α = (-1 : ℤ) ^ (p * q) • cup R A p q n h α β := by
  obtain ⟨f, rfl⟩ := mk_surjective R A A p α
  obtain ⟨g, rfl⟩ := mk_surjective R A A q β
  rw [cup_mk_mk, cup_mk_mk, ← map_zsmul, mk_eq_mk_iff]
  exact hochschildCupProduct_sub_smul_mem_hochschildBimoduleCoboundaries h f.property g.property

end Cohomology

end TauCeti
