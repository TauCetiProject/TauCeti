/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.CyclicSum
public import TauCeti.LinearAlgebra.Multilinear.EvalList
public import TauCeti.RingTheory.CyclicCohomology.Normalized.Map
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Data.List.Rotate.Basic
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Normalized Hochschild chains of words

The normalized Hochschild chain of a word is the class of the pure tensor of its letters, and zero
if the length of the word does not match the degree of the chain. With this convention, the
Hochschild boundary `b` and Connes' boundary `B` are given by sums over words, without casts between
chains of equal degrees: `b` is `List.hochschildSum`, and `B` is the signed sum `List.cyclicSum`
over the rotations, with an initial unit.

## Main definitions

* `TauCeti.normalizedHochschildChains.word`: the normalized chain of a word.

## Main statements

* `TauCeti.normalizedHochschildChains.b_word`: the Hochschild boundary of a word.
* `TauCeti.normalizedHochschildChains.B_word`: Connes' boundary of a word.
* `TauCeti.normalizedHochschildChains.map_word`: functoriality in the algebra.
* `TauCeti.normalizedHochschildChains.hom_ext₂_word`: bilinear maps on normalized chains are
  determined by their values on words.

## References

* J.-L. Loday, *Cyclic Homology*, §§1.1 and 2.1.
-/

public section

noncomputable section

namespace TauCeti

open List

namespace normalizedHochschildChains

section Words

variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] [One A]

/-- The normalized chain of degree `n` given by a word of `n + 1` letters, the class of the pure
tensor of its letters. Words of other lengths give zero. -/
def word (n : ℕ) (w : List A) : normalizedHochschildChains R A n :=
  (tensor R A n).evalList w

/-- The chain of a word is the value of the multilinear map `tensor` at the list of its letters. -/
theorem word_def (n : ℕ) (w : List A) : word R A n w = (tensor R A n).evalList w := (rfl)

/-- The chain of the word of entries of a tuple is the tensor of the tuple. This is not a `simp`
lemma, because `List.ofFn_succ` rewrites its left side; `simp` uses `word_cons_ofFn` instead. -/
theorem word_ofFn {n : ℕ} (a : Fin (n + 1) → A) : word R A n (ofFn a) = tensor R A n a :=
  MultilinearMap.evalList_ofFn _ a

/-- The chain of the word of entries of a tuple, separating the initial entry. -/
@[simp]
theorem word_cons_ofFn {n : ℕ} (c : A) (a : Fin n → A) :
    word R A n (c :: ofFn a) = tensor R A n (Fin.cons c a) := by
  rw [← ofFn_cons, word_ofFn]

/-- The tensor of a tuple is the chain of a word. -/
theorem tensor_eq_word {n : ℕ} (a : Fin (n + 1) → A) :
    tensor R A n a = word R A n (a 0 :: ofFn (Fin.tail a)) := by
  rw [word_cons_ofFn, Fin.cons_self_tail]

/-- Bilinear maps on normalized chains are determined by their values on pairs of words of the
appropriate lengths. -/
theorem hom_ext₂_word {R A A' M : Type*} [CommRing R] [AddCommGroup A] [Module R A] [One A]
    [AddCommGroup A'] [Module R A'] [One A'] [AddCommGroup M] [Module R M] {p q : ℕ}
    {φ ψ : normalizedHochschildChains R A p →ₗ[R] normalizedHochschildChains R A' q →ₗ[R] M}
    (h : ∀ (a : A) (u : List A) (b : A') (v : List A'), u.length = p → v.length = q →
      φ (word R A p (a :: u)) (word R A' q (b :: v)) =
        ψ (word R A p (a :: u)) (word R A' q (b :: v))) : φ = ψ :=
  hom_ext₂ fun a b ↦ by
    rw [tensor_eq_word, tensor_eq_word]
    exact h _ _ _ _ length_ofFn length_ofFn

/-- Words which do not have `n + 1` letters give the zero chain of degree `n`. -/
theorem word_eq_zero_of_length_ne {n : ℕ} {w : List A} (h : w.length ≠ n + 1) :
    word R A n w = 0 :=
  MultilinearMap.evalList_of_length_ne _ h

/-- A word with a unit after its initial letter gives the zero normalized chain. -/
theorem word_cons_eq_zero_of_one_mem {n : ℕ} (c : A) {w : List A} (h : 1 ∈ w) :
    word R A n (c :: w) = 0 := by
  by_cases hn : w.length = n
  · obtain ⟨a, rfl⟩ := exists_ofFn_eq hn
    obtain ⟨i, hi⟩ := (mem_ofFn' _ _).1 h
    rw [word_cons_ofFn]
    exact tensor_eq_zero R A _ i.succ i.succ_ne_zero (by rw [Fin.cons_succ, hi])
  · exact word_eq_zero_of_length_ne R A (by simpa using hn)

/-- Connes' boundary of a word is the signed sum over its rotations, with an initial unit. -/
theorem B_word (n : ℕ) (c : A) (w : List A) : B R A n (word R A n (c :: w)) =
    cyclicSum c w (fun t ↦ word R A (n + 1) (1 :: t)) := by
  by_cases hn : w.length = n
  · obtain ⟨a, rfl⟩ := exists_ofFn_eq hn
    rw [word_cons_ofFn, B_tensor, cyclicSum_eq_splitSum, splitSum_eq_sum, length_ofFn,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hr : (finRotate (n + 1) ^ (n - i)).symm = finRotate (n + 1) ^ (i + 1) := by
      rw [← Equiv.Perm.inv_def, inv_eq_iff_mul_eq_one, ← pow_add,
        show n - i + (i + 1) = n + 1 by omega, Fin.finRotate_pow_self]
    have hl : ofFn (Fin.cons c a ∘ (finRotate (n + 1) ^ (n - i)).symm : Fin (n + 1) → A) =
        (ofFn a).drop i ++ c :: (ofFn a).take i := by
      rw [hr, ofFn_comp_finRotate_pow, ofFn_cons,
        rotate_eq_drop_append_take (by simpa using hi), drop_succ_cons, take_succ_cons]
    rw [show n + 1 - 1 - i = n - i by omega, ← word_cons_ofFn, hl, length_drop, length_ofFn]
  · rw [word_eq_zero_of_length_ne R A (by simpa using hn), map_zero, ← cyclicSum_zero c w]
    refine cyclicSum_congr fun s p hs ↦ (word_eq_zero_of_length_ne R A ?_).symm
    rw [← hs] at hn
    simp at hn ⊢; omega

end Words

section Boundary

variable (R A : Type*) [CommRing R] [NonAssocRing A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A]

/-- The Hochschild boundary of a word. -/
theorem b_word (n : ℕ) (c : A) (w : List A) : b R A n (word R A (n + 1) (c :: w)) =
    hochschildSum c w (fun d t ↦ word R A n (d :: t)) := by
  by_cases hn : w.length = n + 1
  · obtain ⟨a, rfl⟩ := exists_ofFn_eq hn
    have h (i : Fin (n + 1)) : tensor R A n (hochschildFace i.castSucc (Fin.cons c a)) =
        word R A n ((c :: ofFn a).contractNth i (· * ·)) := by
      rw [hochschildFace_castSucc, ← word_ofFn, ofFn_contractNth, ofFn_cons]
    have hl : ofFn a = ofFn (Fin.init a) ++ [a (Fin.last n)] := by
      rw [ofFn_succ', concat_eq_append]
      exact congrArg (· ++ _) (congrArg ofFn (Fin.init_def (q := a)).symm)
    have hlast : tensor R A n (hochschildFace (Fin.last (n + 1)) (Fin.cons c a)) =
        elimLast (fun d t ↦ word R A n (d * c :: t)) (ofFn a) := by
      rw [hochschildFace_last, hl, elimLast_concat, word_cons_ofFn, Fin.cons_last, Fin.cons_zero]
      simp only [Fin.cons_succ, ← Fin.init_def]
    rw [word_cons_ofFn, b_tensor, Fin.sum_univ_castSucc, hlast, hochschildSum_def,
      ← barSum_cons c (ofFn a) fun t ↦ word R A n t, barSum_eq_sum, length_ofFn, Fin.val_last]
    simp only [h, Fin.val_castSucc, length_cons, length_ofFn, Nat.add_sub_cancel]
    rw [Fin.sum_univ_eq_sum_range
      fun i ↦ (-1 : ℤ) ^ i • word R A n ((c :: ofFn a).contractNth i (· * ·))]
  · rw [word_eq_zero_of_length_ne R A (by simpa using hn), map_zero,
      hochschildSum_congr (L := fun _ _ ↦ (0 : normalizedHochschildChains R A n)) fun d t ht ↦
        word_eq_zero_of_length_ne R A (by simp; omega),
      hochschildSum_zero]

/-- The Hochschild boundary `bPred` of a word. -/
theorem bPred_word {n : ℕ} (c : A) {w : List A} (hw : w.length = n) :
    bPred R A n (word R A n (c :: w)) =
      hochschildSum c w (fun d t ↦ word R A (n - 1) (d :: t)) := by
  cases n with
  | zero => simp [length_eq_zero_iff.1 hw]
  | succ n => rw [bPred_succ]; exact b_word R A n c w

end Boundary

section Functoriality

variable {R A C : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring C] [Algebra R C]

/-- The map on normalized chains induced by an algebra homomorphism applies it to the letters. -/
@[simp]
theorem map_word (f : A →ₐ[R] C) (n : ℕ) (w : List A) :
    map f n (word R A n w) = word R C n (w.map f) := by
  by_cases hn : w.length = n + 1
  · obtain ⟨a, rfl⟩ := exists_ofFn_eq hn
    rw [word_ofFn, map_tensor, map_ofFn, word_ofFn]
  · rw [word_eq_zero_of_length_ne R A hn, map_zero,
      word_eq_zero_of_length_ne R C (by rwa [length_map])]

/-- A linear map applied to the Hochschild boundary of a word, in terms of its values at words.
These are given by a function `L` of the images of the letters under an algebra map `f`. -/
theorem apply_bPred_word (f : A →ₐ[R] C) {M : Type*} [AddCommGroup M] [Module R M] {p : ℕ}
    (φ : normalizedHochschildChains R A (p - 1) →ₗ[R] M) {L : C → List C → M}
    (h : ∀ d t, t.length = p - 1 → φ (word R A (p - 1) (d :: t)) = L (f d) (t.map f)) (a : A)
    {u : List A} (hu : u.length = p) :
    φ (bPred R A p (word R A p (a :: u))) = hochschildSum (f a) (u.map f) L := by
  rw [bPred_word R A a hu, map_hochschildSum, hochschildSum_map f f (map_mul f) (map_mul f)
    (map_mul f)]
  exact hochschildSum_congr fun d t ht ↦ h d t (by omega)

/-- A linear map applied to Connes' boundary of a word, in terms of its values at words.
These are given by a function `L` of the images of the letters under an algebra map `f`. -/
theorem apply_B_word (f : A →ₐ[R] C) {M : Type*} [AddCommGroup M] [Module R M] {p : ℕ}
    (φ : normalizedHochschildChains R A (p + 1) →ₗ[R] M) {L : List C → M}
    (h : ∀ t, t.length = p + 1 → φ (word R A (p + 1) (1 :: t)) = L (t.map f)) (a : A)
    {u : List A} (hu : u.length = p) :
    φ (B R A p (word R A p (a :: u))) = cyclicSum (f a) (u.map f) L := by
  rw [B_word, map_cyclicSum, cyclicSum_map]
  refine cyclicSum_congr fun s r hs ↦ h _ ?_
  rw [← hu, ← hs]; simp; omega

end Functoriality

end normalizedHochschildChains

end TauCeti
