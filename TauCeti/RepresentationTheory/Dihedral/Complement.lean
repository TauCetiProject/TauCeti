/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Dihedral.Longest
import TauCeti.GroupTheory.Coxeter.AlternatingWord

/-!
# Complementary words in the dihedral algebra

Choose a shortest normal word with nonzero coefficient. Completing it to length `2q`
kills every other term, either by repeating a letter or by exceeding the maximal length.
The same complement works on both sides. Over a field this forces every nonzero one-sided
ideal to contain the longest word.
-/

public section

namespace TauCeti.Dihedral.WordAlgebra

open Bool (altBool altBool_eq_iff_even)

noncomputable section

variable {R : Type*} [CommSemiring R] {q : ℕ}

local notation "J" => Bool × Fin q × Bool
local notation "W" => alternatingWordProd (letter R q)

private def wordLength (i : J) : ℕ := 2 * i.2.1.val + i.1.toNat + i.2.2.toNat

private lemma wordLength_le (i : J) : wordLength i ≤ 2 * q := by
  have := i.1.toNat_le
  have := i.2.2.toNat_le
  unfold wordLength
  omega

private lemma next_letter (i : J) : altBool i.2.2 (wordLength i) = i.1 := by
  obtain ⟨a, k, b⟩ := i
  have he (c : Bool) : altBool c (2 * k.val) = c :=
    (altBool_eq_iff_even _ _).mpr (even_two_mul _)
  cases a <;> cases b <;> simp [wordLength, he]

private lemma word_eq_alternatingWordProd (R : Type*) [CommSemiring R] (i : J) :
    word R q i = alternatingWordProd (letter R q) i.2.2 (wordLength i) := by
  obtain ⟨a, k, b⟩ := i
  cases a <;> cases b <;> simp [wordLength, word_def, alternatingWordProd_succ_left,
    alternatingWordProd_two_mul, mul_pow_mul]

private lemma full_length (b : Bool) : W b (2 * q) = longest R q := by
  rw [alternatingWordProd_two_mul]
  simpa only [Bool.not_not] using letter_mul_pow_eq_longest R q (!b)

private lemma too_long [NeZero q] (b : Bool) {n : ℕ} (h : 2 * q < n) :
    W b n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [Nat.add_assoc, alternatingWordProd_add, full_length, alternatingWordProd_succ_left,
    mul_assoc, letter_mul_longest, mul_zero]

private lemma product_zero [NeZero q] {a b : Bool} {m n : ℕ} (h : 2 * q ≤ n + m)
    (ht : n + m = 2 * q → 0 < m ∧ 0 < n ∧ a ≠ altBool b n) :
    W a m * W b n = 0 := by
  by_cases e : a = altBool b n
  · rw [e, ← alternatingWordProd_add]
    exact too_long b (lt_of_le_of_ne h fun he ↦ (ht he.symm).2.2 e)
  rcases m with _ | m
  · rw [alternatingWordProd_zero, one_mul]
    exact too_long b (by omega)
  rcases n with _ | n
  · rw [alternatingWordProd_zero, mul_one]
    exact too_long a (by omega)
  rw [Bool.altBool_succ, Bool.not_eq_not] at e
  rw [alternatingWordProd_succ_left, alternatingWordProd_succ, mul_assoc,
    ← mul_assoc (letter R q a), e, letter_mul_self, zero_mul, mul_zero]

private lemma distinct_of_same_length {i j : J} (h : wordLength i = wordLength j) (hne : j ≠ i) :
    0 < wordLength i ∧ wordLength i < 2 * q ∧ i.1 ≠ j.1 ∧ i.2.2 ≠ j.2.2 := by
  obtain ⟨a, k, b⟩ := i
  obtain ⟨c, l, d⟩ := j
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [wordLength, Fin.ext_iff] at h hne ⊢ <;> omega

private def complement (R : Type*) [CommSemiring R] (i : J) : WordAlgebra R q :=
  alternatingWordProd (letter R q) i.1 (2 * q - wordLength i)

private lemma next_complement (i : J) : altBool i.1 (2 * q - wordLength i) = i.2.2 := by
  rw [← next_letter i, ← Bool.altBool_add, Nat.add_sub_of_le (wordLength_le i)]
  exact (altBool_eq_iff_even _ _).mpr (even_two_mul _)

private lemma mul_complement_self (R : Type*) [CommSemiring R] (i : J) :
    complement R i * word R q i = longest R q ∧ word R q i * complement R i = longest R q := by
  rw [word_eq_alternatingWordProd, complement]
  constructor
  · rw [← next_letter i, ← alternatingWordProd_add, Nat.add_sub_of_le (wordLength_le i),
      full_length]
  · rw [← next_complement i, ← alternatingWordProd_add, Nat.sub_add_cancel (wordLength_le i),
      full_length]

private lemma mul_complement_other (R : Type*) [CommSemiring R] {i j : J}
    (h : wordLength i ≤ wordLength j) (hne : j ≠ i) :
    complement R i * word R q j = 0 ∧ word R q j * complement R i = 0 := by
  let : NeZero q := i.2.1.neZero
  have hi := wordLength_le i
  rw [word_eq_alternatingWordProd, complement]
  constructor
  · apply product_zero (by omega)
    intro he
    obtain ⟨_, _, ha, _⟩ := distinct_of_same_length (by omega) hne
    rw [next_letter]
    exact ⟨by omega, by omega, ha⟩
  · apply product_zero (by omega)
    intro he
    obtain ⟨_, _, _, hb⟩ := distinct_of_same_length (by omega) hne
    rw [next_complement]
    exact ⟨by omega, by omega, hb.symm⟩

/-- A nonzero element can be multiplied on either side by the same element to give a
nonzero scalar multiple of the longest word. The scalar is a shortest word's coefficient. -/
theorem exists_mul_eq_smul_longest [NeZero q] {a : WordAlgebra R q} (ha : a ≠ 0) :
    ∃ (b : WordAlgebra R q) (c : R), c ≠ 0 ∧
      b * a = c • longest R q ∧ a * b = c • longest R q := by
  let v := (wordBasis R q).repr a
  have hv : v ≠ 0 := (map_ne_zero_iff _ (wordBasis R q).repr.injective).mpr ha
  obtain ⟨i, hi, hmin⟩ := v.support.exists_min_image wordLength
    (Finsupp.support_nonempty_iff.mpr hv)
  have eval (f : WordAlgebra R q →ₗ[R] WordAlgebra R q) (h : f (word R q i) = longest R q)
      (hz : ∀ j ∈ v.support, j ≠ i → f (word R q j) = 0) : f a = v i • longest R q := by
    have ha' : v.sum (fun j c ↦ c • word R q j) = a := by
      simpa only [Finsupp.linearCombination_apply, wordBasis_apply] using
        (wordBasis R q).linearCombination_repr a
    rw [← ha', map_finsuppSum, Finsupp.sum_eq_single i, map_smul, h]
    · intro j hj hji
      rw [map_smul, hz j (Finsupp.mem_support_iff.mpr hj) hji, smul_zero]
    · simp
  obtain ⟨hl, hr⟩ := mul_complement_self R i
  refine ⟨complement R i, v i, Finsupp.mem_support_iff.mp hi, ?_, ?_⟩
  · exact eval (LinearMap.mulLeft R _) hl fun j hj hji ↦
      (mul_complement_other R (hmin j hj) hji).1
  · exact eval (LinearMap.mulRight R _) hr fun j hj hji ↦
      (mul_complement_other R (hmin j hj) hji).2

end

end TauCeti.Dihedral.WordAlgebra
