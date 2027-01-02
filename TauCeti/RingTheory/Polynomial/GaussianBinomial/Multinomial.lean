/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Gaussian multinomial coefficients

The Gaussian multinomial coefficient, or q-multinomial coefficient, with parts `a₁, …, a_r` and
total `n = a₁ + ⋯ + a_r` is `[n; a₁, …, a_r]_q = [n]_q! / ([a₁]_q! ⋯ [a_r]_q!)`. This file defines
it without division, over every semiring, as the product of Gaussian binomials
`[a₁ + ⋯ + a_r  a₁]_q [a₂ + ⋯ + a_r  a₂]_q ⋯ [a_r  a_r]_q`. There are three versions, following
Mathlib's `List.multinomial`, `Multiset.multinomial` and `Finsupp.multinomial`:

* `List.qMultinomial q l`, for a list of parts, by recursion on the list;
* `Multiset.qMultinomial q m`, for a multiset of parts, which is well behaved because the
  coefficient does not depend on the order of the parts (`List.Perm.qMultinomial_eq`);
* `Finsupp.qMultinomial q f`, whose parts are the nonzero values of `f : α →₀ ℕ`.

Each version commutes with semiring homomorphisms, so `[n; a₁, …, a_r]_q` is the value at `q` of a
polynomial with natural coefficients, namely `[n; a₁, …, a_r]_X` in `ℕ[X]`.

## Main results

* `Multiset.qMultinomial_cons`, `Multiset.qMultinomial_add`: splitting off one part, or a
  sub-multiset of the parts.
* `Finsupp.qMultinomial_update`, `Finsupp.qMultinomial_eq_of_support_subset`: splitting off the
  part `f a`, and allowing parts equal to `0`.
* `Multiset.qMultinomial_mul_prod_qFactorial`, `Finsupp.qMultinomial_mul_prod_qFactorial`:
  `[n; a₁, …, a_r]_q [a₁]_q! ⋯ [a_r]_q! = [n]_q!` over every commutative semiring.
* `Multiset.qMultinomial_mul_prod_qPochhammer`, `Finsupp.qMultinomial_mul_prod_qPochhammer`:
  `[n; a₁, …, a_r]_q (q; q)_{a₁} ⋯ (q; q)_{a_r} = (q; q)_n` over every commutative ring.
* `Multiset.qMultinomial_one`, `Finsupp.qMultinomial_one`: at `q = 1` it is the multinomial
  coefficient.
* `TauCeti.prod_gaussianBinomial_eq_qMultinomial`: for multiplicities `c a` of the elements `a` of a
  finite set `S` of a linear order, with cumulative counts `M_a = ∑_{b ∈ S, b ≤ a} c b`, the
  Gaussian multinomial coefficient is `∏_{a ∈ S} [M_a  c a]_q`: choose the positions of the largest
  letter, then of the next largest, and so on. `TauCeti.prod_gaussianBinomial_mul_qFactorial` is
  the factorial form.
* `TauCeti.sum_pow_sum_lt_mul_sum_range_pow`: in the same situation, the blocks of `c a`
  consecutive exponents starting at `∑_{b < a} c b` tile `{0, …, N - 1}`, where `N = ∑_{a ∈ S} c a`,
  so `∑_{a ∈ S} q^(∑_{b < a} c b) [c a]_q = [N]_q`, where `[m]_q = 1 + q + ⋯ + q^(m-1)`.
* `TauCeti.prod_gaussianBinomial_succ_castSucc`,
  `TauCeti.prod_gaussianBinomial_last_sub_castSucc`: if the parts are the gaps `sᵢ₊₁ - sᵢ` of a
  weakly increasing sequence `s₀ ≤ ⋯ ≤ s_k`, the Gaussian multinomial coefficient is
  `∏ᵢ [s_k - sᵢ  sᵢ₊₁ - sᵢ]_q`, and `∏ᵢ [sᵢ₊₁  sᵢ]_q` when `s₀ = 0`.

The products over a finite set `S` and the tiling of exponents compute the inversion generating
function of the rearrangements of a word with given letter multiplicities
(`TauCeti.sum_pow_card_inversions_comp`). The products over the gaps of a sequence compute the one
of the permutations whose descents lie in a given set.

## References

* G. E. Andrews, *The Theory of Partitions*, Encyclopedia of Mathematics and its Applications 2,
  Addison-Wesley, 1976, Chapter 3 (Gaussian polynomials and Gaussian multinomial coefficients).
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Section 1.7, equation (1.66).
* AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa), files `EnumerativeCombinatorics/Definitions.lean` and
  `EnumerativeCombinatorics/Partition/QBinomial.lean`, where the parts are a tuple `Fin m → ℕ`.
  `List.qMultinomial` and `Multiset.qMultinomial_pair` follow `qMultinomial` and
  `qMultinomial_pair` there; `Multiset.qMultinomial_mul_prod_qFactorial` and
  `Finsupp.qMultinomial_one` follow `qFactorial_sum_eq_qMultinomial_mul` and
  `qMultinomial_eval_one`, with their proofs; and `TauCeti.prod_gaussianBinomial_eq_qMultinomial` is
  `qMultinomial_eq_prod` there, with the order of the letters reversed.
* The three versions and their recursions follow Mathlib's `List.multinomial`,
  `Multiset.multinomial` and `Finsupp.multinomial`.
-/

public section

open Finset TauCeti

/-! ### Lists of parts -/

namespace List

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The **Gaussian multinomial coefficient** `[a₁ + ⋯ + a_r; a₁, …, a_r]_q` of a list of parts, as
the product `[a₁ + ⋯ + a_r  a₁]_q [a₂ + ⋯ + a_r  a₂]_q ⋯ [a_r  a_r]_q` of Gaussian binomials. -/
noncomputable def qMultinomial (q : R) : List ℕ → R
  | [] => 1
  | a :: l => gaussianBinomial q (a + l.sum) a * qMultinomial q l

/-- The Gaussian multinomial coefficient without parts is `1`. -/
@[simp]
theorem qMultinomial_nil (q : R) : qMultinomial q [] = 1 := (rfl)

/-- Splitting off the first part `a` of the list. -/
theorem qMultinomial_cons (q : R) (a : ℕ) (l : List ℕ) :
    qMultinomial q (a :: l) = gaussianBinomial q (a + l.sum) a * qMultinomial q l := (rfl)

/-- A first part equal to `0` can be dropped. -/
@[simp]
theorem qMultinomial_zero_cons (q : R) (l : List ℕ) :
    qMultinomial q (0 :: l) = qMultinomial q l := by
  simp [qMultinomial_cons]

/-- The Gaussian multinomial coefficient does not depend on the order of the parts. -/
theorem Perm.qMultinomial_eq {l l' : List ℕ} (h : l.Perm l') (q : R) :
    qMultinomial q l = qMultinomial q l' := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [qMultinomial_cons, qMultinomial_cons, h.sum_eq, ih]
  | swap a b l =>
    have h := gaussianBinomial_add_mul_gaussianBinomial_comm q a b l.sum
    simp only [qMultinomial_cons, sum_cons, ← mul_assoc, ← add_assoc, h, add_comm b a]
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-- Semiring homomorphisms commute with Gaussian multinomial coefficients. -/
@[simp]
theorem _root_.TauCeti.map_list_qMultinomial {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (q : R) (l : List ℕ) :
    f (qMultinomial q l) = qMultinomial (f q) l := by
  induction l with
  | nil => simp
  | cons a l ih => simp [qMultinomial_cons, ih]

/-- At `q = 1` the Gaussian multinomial coefficient is the multinomial coefficient. -/
@[simp]
theorem qMultinomial_one (l : List ℕ) : qMultinomial (1 : R) l = l.multinomial := by
  induction l with
  | nil => simp [Finsupp.multinomial_eq]
  | cons a l ih => simp [qMultinomial_cons, multinomial_cons, ih]

end List

/-! ### Multisets of parts -/

namespace Multiset

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The **Gaussian multinomial coefficient** `[a₁ + ⋯ + a_r; a₁, …, a_r]_q` of a multiset
`{a₁, …, a_r}` of parts: `List.qMultinomial` of the parts in increasing order. Any other order gives
the same value (`Multiset.qMultinomial_coe`). -/
noncomputable def qMultinomial (q : R) (m : Multiset ℕ) : R :=
  List.qMultinomial q m.sort

/-- The Gaussian multinomial coefficient of a multiset can be computed from any list of its
elements. -/
@[simp]
theorem qMultinomial_coe (q : R) (l : List ℕ) :
    qMultinomial q (l : Multiset ℕ) = l.qMultinomial q :=
  (coe_eq_coe.1 (sort_eq (l : Multiset ℕ) (· ≤ ·))).qMultinomial_eq q

/-- The Gaussian multinomial coefficient without parts is `1`. -/
@[simp]
theorem qMultinomial_zero (q : R) : qMultinomial q 0 = 1 := by
  rw [← coe_nil, qMultinomial_coe, List.qMultinomial_nil]

/-- Splitting off one part `a`:
`[a + n; a, a₁, …, a_r]_q = [a + n  a]_q [n; a₁, …, a_r]_q` for `n = a₁ + ⋯ + a_r`. -/
theorem qMultinomial_cons (q : R) (a : ℕ) (m : Multiset ℕ) :
    qMultinomial q (a ::ₘ m) = gaussianBinomial q (a + m.sum) a * qMultinomial q m := by
  induction m using Quotient.inductionOn with
  | h l => simp [List.qMultinomial_cons]

/-- The Gaussian multinomial coefficient with a single part is `1`. -/
@[simp]
theorem qMultinomial_singleton (q : R) (a : ℕ) : qMultinomial q {a} = 1 := by
  simp [← cons_zero, qMultinomial_cons]

/-- The Gaussian multinomial coefficient with two parts is a Gaussian binomial. -/
theorem qMultinomial_pair (q : R) (a b : ℕ) :
    qMultinomial q {a, b} = gaussianBinomial q (a + b) a := by
  simp [insert_eq_cons, qMultinomial_cons]

/-- Parts equal to `0` can be dropped. -/
@[simp]
theorem qMultinomial_zero_cons (q : R) (m : Multiset ℕ) :
    qMultinomial q (0 ::ₘ m) = qMultinomial q m := by
  simp [qMultinomial_cons]

/-- Splitting off a sub-multiset of the parts: with `n` the sum of `m` and `n'` the sum of `m'`, the
Gaussian multinomial coefficient of `m + m'` is `[n + n'  n]_q` times those of `m` and `m'`. -/
theorem qMultinomial_add (q : R) (m m' : Multiset ℕ) :
    qMultinomial q (m + m') =
      gaussianBinomial q (m.sum + m'.sum) m.sum * qMultinomial q m * qMultinomial q m' := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [cons_add, qMultinomial_cons, sum_add, sum_cons, ih, ← mul_assoc, ← add_assoc,
      gaussianBinomial_add_mul_gaussianBinomial_add]

/-- Semiring homomorphisms commute with Gaussian multinomial coefficients. -/
@[simp]
theorem _root_.TauCeti.map_multiset_qMultinomial {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (q : R) (m : Multiset ℕ) :
    f (qMultinomial q m) = qMultinomial (f q) m := by
  simp only [qMultinomial, map_list_qMultinomial]

/-- At `q = 1` the Gaussian multinomial coefficient is the multinomial coefficient. -/
@[simp]
theorem qMultinomial_one (m : Multiset ℕ) : qMultinomial (1 : R) m = m.multinomial := by
  induction m using Quotient.inductionOn with
  -- `Multiset.multinomial` of the multiset of a list is by definition `List.multinomial`.
  | h l => exact (qMultinomial_coe 1 l).trans (List.qMultinomial_one l)

end Semiring

/-- **The factorial form of the Gaussian multinomial coefficient**, without division:
`[n; a₁, …, a_r]_q [a₁]_q! ⋯ [a_r]_q! = [n]_q!` for `n = a₁ + ⋯ + a_r`. -/
theorem qMultinomial_mul_prod_qFactorial {R : Type*} [CommSemiring R] (q : R) (m : Multiset ℕ) :
    qMultinomial q m * (m.map (qFactorial q)).prod = qFactorial q m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [qMultinomial_cons, map_cons, prod_cons, sum_cons,
      ← gaussianBinomial_add_mul_qFactorial_mul_qFactorial, ← ih]
    ring

/-- If the quantum factorial of the sum is nonzero, then so is the product of the
quantum factorials of the parts. -/
theorem prod_qFactorial_ne_zero {R : Type*} [CommSemiring R] {q : R} (m : Multiset ℕ)
    (h : qFactorial q m.sum ≠ 0) : (m.map (qFactorial q)).prod ≠ 0 :=
  ne_zero_of_dvd_ne_zero h (Dvd.intro_left _ (qMultinomial_mul_prod_qFactorial q m))

/-- **The q-Pochhammer form of the Gaussian multinomial coefficient**, without division:
`[n; a₁, …, a_r]_q (q; q)_{a₁} ⋯ (q; q)_{a_r} = (q; q)_n` for `n = a₁ + ⋯ + a_r`. -/
theorem qMultinomial_mul_prod_qPochhammer {R : Type*} [CommRing R] (q : R) (m : Multiset ℕ) :
    qMultinomial q m * (m.map (qPochhammer q q)).prod = qPochhammer q q m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have h := gaussianBinomial_mul_qPochhammer_mul_qPochhammer q (Nat.le_add_right a m.sum)
    rw [Nat.add_sub_cancel_left] at h
    rw [qMultinomial_cons, map_cons, prod_cons, sum_cons, ← h, ← ih]
    ring

end Multiset

/-! ### Finitely supported families of parts -/

namespace Finsupp

variable {α : Type*}

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Splitting off the part `f a` from the parts `f b`, `b ∈ s`. -/
private theorem qMultinomial_map_val_eq_mul_erase [DecidableEq α] (q : R) (f : α → ℕ)
    {s : Finset α} {a : α} (h : a ∈ s) :
    Multiset.qMultinomial q (s.val.map f) =
      gaussianBinomial q (∑ b ∈ s, f b) (f a) *
        Multiset.qMultinomial q ((s.erase a).val.map f) := by
  rw [← Finset.add_sum_erase s f h, ← Finset.sum_map_val, ← Multiset.qMultinomial_cons,
    ← Multiset.map_cons, Finset.erase_val, Multiset.cons_erase h]

/-- The **Gaussian multinomial coefficient** whose parts are the nonzero values, with
multiplicity, of a finitely supported function `f : α →₀ ℕ`. -/
noncomputable def qMultinomial (q : R) (f : α →₀ ℕ) : R :=
  Multiset.qMultinomial q (f.support.val.map f)

/-- `Finsupp.qMultinomial` in terms of the multiset of nonzero values. -/
theorem qMultinomial_def (q : R) (f : α →₀ ℕ) :
    f.qMultinomial q = Multiset.qMultinomial q (f.support.val.map f) := (rfl)

/-- The Gaussian multinomial coefficient of the zero function is `1`. -/
@[simp]
theorem qMultinomial_zero (q : R) : (0 : α →₀ ℕ).qMultinomial q = 1 := by
  simp [qMultinomial_def]

/-- The parts can be read off from any finite set containing the support of `f`: the extra parts are
`0`. -/
theorem qMultinomial_eq_of_support_subset (q : R) {f : α →₀ ℕ} {s : Finset α}
    (h : f.support ⊆ s) : f.qMultinomial q = Multiset.qMultinomial q (s.val.map f) := by
  classical
  induction s using Finset.eraseInduction with
  | H s ih =>
    by_cases hs : f.support = s
    · rw [qMultinomial_def, hs]
    · obtain ⟨a, has, ha⟩ := Finset.exists_of_ssubset (h.ssubset_of_ne hs)
      rw [qMultinomial_map_val_eq_mul_erase q f has, notMem_support_iff.1 ha,
        gaussianBinomial_zero_right, one_mul, ih a has (Finset.subset_erase.2 ⟨h, ha⟩)]

/-- The Gaussian multinomial coefficient of a function supported at one point is `1`. -/
@[simp]
theorem qMultinomial_single (q : R) (a : α) (n : ℕ) : (single a n).qMultinomial q = 1 := by
  simp [qMultinomial_eq_of_support_subset q support_single_subset]

/-- Splitting off the part `f a`. -/
theorem qMultinomial_update (q : R) (a : α) (f : α →₀ ℕ) :
    f.qMultinomial q =
      gaussianBinomial q (f.sum fun _ ↦ id) (f a) * (f.update a 0).qMultinomial q := by
  classical
  by_cases h : a ∈ f.support
  · have hmap : (f.support.erase a).val.map (f.update a 0) = (f.support.erase a).val.map f :=
      Multiset.map_congr rfl fun b hb ↦ by simp [Finset.ne_of_mem_erase hb]
    rw [qMultinomial_def, qMultinomial_def, support_update_zero, hmap,
      qMultinomial_map_val_eq_mul_erase q f h]
    simp only [Finsupp.sum, id_eq]
  · rw [notMem_support_iff] at h
    rw [h, gaussianBinomial_zero_right, one_mul, ← h, update_self]

/-- Semiring homomorphisms commute with Gaussian multinomial coefficients. -/
@[simp]
theorem _root_.TauCeti.map_finsupp_qMultinomial {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (φ : F) (q : R) (f : α →₀ ℕ) :
    φ (f.qMultinomial q) = f.qMultinomial (φ q) := by
  simp [qMultinomial_def]

end Semiring

/-- **The factorial form of the Gaussian multinomial coefficient** of `f : α →₀ ℕ`, without
division: its product with the q-factorials of the values of `f` is the q-factorial of their sum. -/
theorem qMultinomial_mul_prod_qFactorial {R : Type*} [CommSemiring R] (q : R) (f : α →₀ ℕ) :
    f.qMultinomial q * (f.prod fun _ k ↦ qFactorial q k) = qFactorial q (f.sum fun _ ↦ id) := by
  simpa [qMultinomial_def, Finsupp.prod, Finsupp.sum] using
    Multiset.qMultinomial_mul_prod_qFactorial q (f.support.val.map f)

/-- **The q-Pochhammer form of the Gaussian multinomial coefficient** of `f : α →₀ ℕ`, without
division: its product with the q-Pochhammer products `(q; q)_{f a}` is `(q; q)_N`, where `N` is the
sum of the values of `f`. -/
theorem qMultinomial_mul_prod_qPochhammer {R : Type*} [CommRing R] (q : R) (f : α →₀ ℕ) :
    f.qMultinomial q * (f.prod fun _ k ↦ qPochhammer q q k) =
      qPochhammer q q (f.sum fun _ ↦ id) := by
  simpa [qMultinomial_def, Finsupp.prod, Finsupp.sum] using
    Multiset.qMultinomial_mul_prod_qPochhammer q (f.support.val.map f)

/-- At `q = 1` the Gaussian multinomial coefficient is the multinomial coefficient. -/
@[simp]
theorem qMultinomial_one {R : Type*} [Semiring R] (f : α →₀ ℕ) :
    f.qMultinomial (1 : R) = f.multinomial := by
  suffices h : f.qMultinomial (1 : ℕ) = f.multinomial by
    rw [← h, ← Nat.coe_castRingHom, map_finsupp_qMultinomial, map_one]
  -- Both sides, multiplied by the product of the factorials of the parts, are `(∑ a, f a)!`.
  have h := qMultinomial_mul_prod_qFactorial 1 f
  simp only [qFactorial_base_one, Nat.cast_id, Finsupp.prod, Finsupp.sum, id_eq] at h
  refine Nat.eq_of_mul_eq_mul_right (Nat.prod_factorial_pos f.support f) (h.trans ?_)
  rw [multinomial_eq, mul_comm]
  exact (Nat.multinomial_spec f.support f).symm

end Finsupp

/-! ### Multiplicities along a linear order -/

namespace TauCeti

variable {R β : Type*} [CommSemiring R] [LinearOrder β]

/-- **The q-integer splits along a composition.** For multiplicities `c a` of the elements of a
finite set `S` of a linear order, the blocks of exponents `∑_{b < a} c b + j`, `j < c a`, tile the
range below the total `∑_{a ∈ S} c a`:
`∑_{a ∈ S} t^(∑_{b < a} c b) (1 + t + ⋯ + t^(c a - 1)) = 1 + t + ⋯ + t^(∑_a c a - 1)`. -/
theorem sum_pow_sum_lt_mul_sum_range_pow (t : R) (S : Finset β) (c : β → ℕ) :
    ∑ a ∈ S, t ^ (∑ b ∈ S with b < a, c b) * ∑ j ∈ range (c a), t ^ j =
      ∑ j ∈ range (∑ a ∈ S, c a), t ^ j := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have haS : a ∉ S := fun h ↦ lt_irrefl a (ha a h)
    -- Below the new maximum `a` nothing changes, and `a` itself sees all of `S` below it.
    have hlt : ∀ x ∈ S, ∑ b ∈ insert a S with b < x, c b = ∑ b ∈ S with b < x, c b := fun x hx ↦ by
      simp [filter_insert, not_lt.2 (ha x hx).le]
    have htop : ∑ b ∈ insert a S with b < a, c b = ∑ b ∈ S, c b := by
      simp [filter_insert, filter_true_of_mem ha]
    rw [sum_insert haS, sum_insert haS, htop,
      sum_congr rfl fun x hx ↦ congrArg (fun e ↦ t ^ e * ∑ j ∈ range (c x), t ^ j) (hlt x hx), ih,
      add_comm (c a), sum_range_add, mul_sum, add_comm]
    simp only [pow_add]

/-- **The Gaussian multinomial coefficient as a product of Gaussian binomials.** For
multiplicities `c a` of the elements of a finite set `S` of a linear order, with cumulative counts
`M_a = ∑_{b ≤ a} c b`, the product `∏_{a ∈ S} [M_a  c a]_t` is the Gaussian multinomial coefficient
with the parts `c a`, `a ∈ S`. -/
theorem prod_gaussianBinomial_eq_qMultinomial (t : R) (S : Finset β) (c : β → ℕ) :
    ∏ a ∈ S, gaussianBinomial t (∑ b ∈ S with b ≤ a, c b) (c a) =
      Multiset.qMultinomial t (S.val.map c) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have haS : a ∉ S := fun h ↦ lt_irrefl a (ha a h)
    -- Below the new maximum `a` the cumulative counts do not change, and at `a` they are the
    -- total.
    have hle : ∀ x ∈ S, ∑ b ∈ insert a S with b ≤ x, c b = ∑ b ∈ S with b ≤ x, c b := fun x hx ↦ by
      simp [filter_insert, not_le.2 (ha x hx)]
    have htop : ∑ b ∈ insert a S with b ≤ a, c b = c a + ∑ b ∈ S, c b := by
      rw [filter_true_of_mem fun x hx ↦ ?_, sum_insert haS]
      rcases mem_insert.1 hx with rfl | hx
      exacts [le_rfl, (ha x hx).le]
    rw [prod_insert haS, htop, prod_congr rfl fun x hx ↦ congrArg
      (fun e ↦ gaussianBinomial t e (c x)) (hle x hx), ih, insert_val_of_notMem haS,
      Multiset.map_cons, Multiset.qMultinomial_cons, sum_map_val]

/-- The factorial form of `TauCeti.prod_gaussianBinomial_eq_qMultinomial`: for multiplicities `c a`
of the elements of a finite set `S` of a linear order, with cumulative counts
`M_a = ∑_{b ≤ a} c b` and total `N = ∑_{a ∈ S} c a`, the Gaussian binomials and q-factorials
satisfy `∏_{a ∈ S} [M_a c a]_t [c a]_t! = [N]_t!`. -/
theorem prod_gaussianBinomial_mul_qFactorial (t : R) (S : Finset β) (c : β → ℕ) :
    ∏ a ∈ S, gaussianBinomial t (∑ b ∈ S with b ≤ a, c b) (c a) * qFactorial t (c a) =
      qFactorial t (∑ a ∈ S, c a) := by
  rw [prod_mul_distrib, prod_gaussianBinomial_eq_qMultinomial]
  simpa using Multiset.qMultinomial_mul_prod_qFactorial t (S.val.map c)

/-! ### Parts that are the gaps of a weakly increasing sequence -/

variable {k : ℕ} {s : Fin (k + 1) → ℕ}

/-- **Product formula for the gaps of a sequence.** For a weakly increasing sequence
`0 = s₀ ≤ s₁ ≤ ⋯ ≤ s_k`, the product `∏_{i < k} [sᵢ₊₁  sᵢ]_t` is the Gaussian multinomial
coefficient whose parts are the gaps `sᵢ₊₁ - sᵢ`. -/
theorem prod_gaussianBinomial_succ_castSucc (t : R) (hs : Monotone s) (h0 : s 0 = 0) :
    ∏ i : Fin k, gaussianBinomial t (s i.succ) (s i.castSucc) =
      Multiset.qMultinomial t (univ.val.map fun i : Fin k ↦ s i.succ - s i.castSucc) := by
  rw [← prod_gaussianBinomial_eq_qMultinomial]
  refine prod_congr rfl fun a _ ↦ ?_
  have hsum : ∑ i ∈ Iic a, (s i.succ - s i.castSucc) = s a.succ := by
    zify
    rw [sum_congr rfl fun i _ ↦ Nat.cast_sub (hs i.castSucc_le_succ),
      Fin.sum_Iic_sub a fun i ↦ (s i : ℤ), h0, Nat.cast_zero, sub_zero]
  rw [filter_ge_eq_Iic, hsum, gaussianBinomial_symm t (hs a.castSucc_le_succ)]

/-- **Second product formula for the gaps of a sequence.** For a weakly increasing sequence
`s₀ ≤ s₁ ≤ ⋯ ≤ s_k`, the product `∏_{i < k} [s_k - sᵢ  sᵢ₊₁ - sᵢ]_t` is the Gaussian multinomial
coefficient whose parts are the gaps `sᵢ₊₁ - sᵢ`. -/
theorem prod_gaussianBinomial_last_sub_castSucc (t : R) (hs : Monotone s) :
    ∏ i : Fin k, gaussianBinomial t (s (Fin.last k) - s i.castSucc) (s i.succ - s i.castSucc) =
      Multiset.qMultinomial t (univ.val.map fun i : Fin k ↦ s i.succ - s i.castSucc) := by
  -- Apply the previous lemma to the sequence `i ↦ s_k - s_{k-i}`, whose gaps are those of `s` in
  -- the opposite order.
  have h := prod_gaussianBinomial_succ_castSucc t (s := fun i ↦ s (Fin.last k) - s i.rev)
    (fun _ _ hij ↦ Nat.sub_le_sub_left (hs (Fin.rev_le_rev.2 hij)) _) (by simp)
  simp only [Fin.rev_succ, Fin.rev_castSucc, tsub_tsub_tsub_cancel_left (hs (Fin.le_last _))] at h
  rw [← Equiv.prod_comp Fin.revPerm, ← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
  simp only [Fin.revPerm_apply, Function.comp_def]
  rw [← h]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← gaussianBinomial_symm t (Nat.sub_le_sub_left (hs i.rev.castSucc_le_succ) _),
    tsub_tsub_tsub_cancel_left (hs (Fin.le_last _))]

end TauCeti
