/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.SpanSingletonMatrix
import TauCeti.Algebra.BigOperators.Finset.Filter

/-!
# Split complexes of principal left ideals

Let `A` be a semiring, and consider a finite complex

`0 → A e₀ → A e₁ → ⋯ → A eₘ → 0`

given by right multiplication by `d_l ∈ A e_(l+1)`, with a contracting homotopy given by right
multiplication by `h_l ∈ A e_l`, so that `d₀ h₀ = e₀` and
`d_(l+1) h_(l+1) + h_l d_l = e_(l+1)`. If moreover `h_(l+1) h_l = 0`, then the sum of the
differential and the homotopy is an isomorphism from the sum of the terms in even degrees to the sum
of the terms in odd degrees (`TauCeti.evenOddSpanSingletonLinearEquiv`). It is the alternating sum
identity for the classes of the terms, realized by an explicit map. The isomorphism is the case of
`TauCeti.piSpanSingletonLinearEquivOfMatrix` in which the matrix has the differentials and the
homotopies as its entries.
-/

public section

namespace TauCeti

section Entries

variable {A : Type*} [Zero A]

/-- The matrix of the sum of a differential `d` and a homotopy `h` on a sequence of principal left
ideals: the entry from position `a` to position `b` is `d a` if `b = a + 1`, is `h b` if
`a = b + 1`, and vanishes otherwise. -/
def splitComplexEntry (d h : ℕ → A) (a b : ℕ) : A :=
  if b = a + 1 then d a else if a = b + 1 then h b else 0

@[simp]
theorem splitComplexEntry_succ_right (d h : ℕ → A) (a : ℕ) :
    splitComplexEntry d h a (a + 1) = d a := by simp [splitComplexEntry]

@[simp]
theorem splitComplexEntry_succ_left (d h : ℕ → A) (b : ℕ) :
    splitComplexEntry d h (b + 1) b = h b := by
  rw [splitComplexEntry, ite_eq_right (by omega), ite_eq_left rfl]

theorem splitComplexEntry_eq_zero (d h : ℕ → A) {a b : ℕ} (h₁ : b ≠ a + 1) (h₂ : a ≠ b + 1) :
    splitComplexEntry d h a b = 0 := by simp [splitComplexEntry, h₁, h₂]

end Entries

section Complex

variable {A : Type*} [Semiring A] {m : ℕ} {e d h : ℕ → A}
  (hd : ∀ l < m, d l * e (l + 1) = d l) (hh : ∀ l < m, h l * e l = h l)
  (hdm : d m = 0) (hdd : ∀ l, l + 2 ≤ m → d l * d (l + 1) = 0)
  (hhh : ∀ l, l + 2 ≤ m → h (l + 1) * h l = 0)
  (h₀ : d 0 * h 0 = e 0) (h₁ : ∀ l < m, d (l + 1) * h (l + 1) + h l * d l = e (l + 1))

include hd hh in
private theorem splitComplexEntry_mul {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    splitComplexEntry d h a b * e b = splitComplexEntry d h a b := by
  rw [splitComplexEntry]
  split_ifs with h₁ h₂
  · rw [h₁, hd _ (by omega)]
  · rw [hh _ (by omega)]
  · rw [zero_mul]

include hdm hdd hhh h₀ h₁ in
private theorem sum_splitComplexEntry_mul {a c : ℕ} (ha : a ≤ m) (hc : c ≤ m) :
    ∑ b ∈ Finset.range (m + 1), splitComplexEntry d h a b * splitComplexEntry d h b c =
      if a = c then e a else 0 := by
  have hsum : ∑ b ∈ Finset.range (m + 1), splitComplexEntry d h a b * splitComplexEntry d h b c =
      ∑ b ∈ Finset.range (m + 2), splitComplexEntry d h a b * splitComplexEntry d h b c := by
    rw [Finset.sum_range_succ _ (m + 1)]
    rcases ha.eq_or_lt with rfl | ha
    · rw [splitComplexEntry_succ_right, hdm, zero_mul, add_zero]
    · rw [splitComplexEntry_eq_zero (a := a) (b := m + 1) _ _ (by omega) (by omega), zero_mul,
        add_zero]
  rw [hsum]
  cases a with
  | zero =>
    rw [Finset.sum_eq_single_of_mem 1 (by simp) fun b _ hb => by
      rw [splitComplexEntry_eq_zero _ _ (by omega) (by omega), zero_mul]]
    rw [splitComplexEntry_succ_right]
    rcases eq_or_ne c 0 with rfl | hc₀
    · rw [splitComplexEntry_succ_left, h₀, ite_eq_left rfl]
    rw [ite_eq_right (Ne.symm hc₀)]
    rcases eq_or_ne c 2 with rfl | hc₂
    · rw [splitComplexEntry_succ_right, hdd _ (by omega)]
    · rw [splitComplexEntry_eq_zero _ _ (by omega) (by omega), mul_zero]
  | succ a =>
    rw [Finset.sum_eq_add_of_mem (a + 2) a (by simp; omega) (by simp; omega) (by omega)
      fun b _ hb => by rw [splitComplexEntry_eq_zero _ _ (by omega) (by omega), zero_mul],
      splitComplexEntry_succ_right, splitComplexEntry_succ_left]
    rcases eq_or_ne c (a + 1) with rfl | hac
    · simpa only [splitComplexEntry_succ_left, splitComplexEntry_succ_right, ite_true] using
        h₁ a (by omega)
    rw [ite_eq_right (Ne.symm hac)]
    rcases eq_or_ne c (a + 3) with rfl | hc₃
    · rw [splitComplexEntry_succ_right, hdd _ (by omega),
        splitComplexEntry_eq_zero _ _ (by omega) (by omega), mul_zero, add_zero]
    rw [splitComplexEntry_eq_zero (a := a + 2) (b := c) _ _ (by omega) (by omega), mul_zero,
      zero_add]
    rcases eq_or_ne a (c + 1) with rfl | hc'
    · rw [splitComplexEntry_succ_left, hhh _ (by omega)]
    · rw [splitComplexEntry_eq_zero _ _ (by omega) hc', mul_zero]

private theorem splitComplexEntry_eq_zero_of_parity (d h : ℕ → A) {a b : ℕ}
    (hab : Even a ↔ Even b) : splitComplexEntry d h a b = 0 := by
  refine splitComplexEntry_eq_zero d h ?_ ?_ <;> rintro rfl <;>
    grind

include hdm hdd hhh h₀ h₁ in
/-- The matrix of the sum of the differential and the homotopy squares to the diagonal matrix of
the idempotents, also when the intermediate positions are restricted to those of the parity opposite
to the outer ones. -/
private theorem sum_subtype_splitComplexEntry_mul {p : ℕ → Prop} [DecidablePred p]
    {a c : ℕ} (ha : a ≤ m) (hc : c ≤ m) (hp : ∀ b, ¬p b → (Even a ↔ Even b)) :
    ∑ b : {b : Fin (m + 1) // p b}, splitComplexEntry d h a b * splitComplexEntry d h b c =
      if a = c then e a else 0 := by
  rw [← sum_splitComplexEntry_mul hdm hdd hhh h₀ h₁ ha hc, ← Fin.sum_univ_eq_sum_range
    (fun b => splitComplexEntry d h a b * splitComplexEntry d h b c)]
  exact Finset.sum_subtype_eq_sum_of_mem (p := fun b : Fin (m + 1) => p b) Finset.univ
    (fun _ _ => Finset.mem_univ _)
    (fun b => splitComplexEntry d h a b * splitComplexEntry d h b c) fun b _ hb => by
      rw [splitComplexEntry_eq_zero_of_parity d h (hp b hb), zero_mul]

include hd hh hdm hdd hhh h₀ h₁ in
private theorem isIdempotentElem_of_splitComplex {a : ℕ} (ha : a ≤ m) :
    IsIdempotentElem (e a) := by
  have hs : ∑ b ∈ Finset.range (m + 1), splitComplexEntry d h a b * splitComplexEntry d h b a =
      e a := by simpa only [ite_true] using sum_splitComplexEntry_mul hdm hdd hhh h₀ h₁ ha ha
  calc e a * e a = (∑ b ∈ Finset.range (m + 1),
        splitComplexEntry d h a b * splitComplexEntry d h b a) * e a := by rw [hs]
    _ = ∑ b ∈ Finset.range (m + 1), splitComplexEntry d h a b * splitComplexEntry d h b a := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b hb ↦ by
        rw [mul_assoc, splitComplexEntry_mul hd hh (Nat.le_of_lt_succ (Finset.mem_range.mp hb)) ha]
    _ = e a := hs

include hd hh hdm hdd hhh h₀ h₁ in
/-- **The even and odd parts of a split complex of principal left ideals are isomorphic.** Let
`d_l ∈ A e_(l+1)` be a complex, `d_l d_(l+1) = 0`, with a contracting homotopy `h_l ∈ A e_l`,
`d₀ h₀ = e₀` and `d_(l+1) h_(l+1) + h_l d_l = e_(l+1)`, such that `h_(l+1) h_l = 0`, and suppose
that `d_m = 0`, so that the terms in positions `l ≤ m` split off. Right multiplication by the sum of
the differential and the homotopy is an isomorphism from the product of the `A e_l` for even `l ≤ m`
to the product of those for odd `l ≤ m`, and its inverse is given by the same formula. -/
def evenOddSpanSingletonLinearEquiv :
    (∀ a : {a : Fin (m + 1) // Even (a : ℕ)}, (Ideal.span {e a} : Ideal A)) ≃ₗ[A]
      (∀ b : {b : Fin (m + 1) // Odd (b : ℕ)}, (Ideal.span {e b} : Ideal A)) :=
  piSpanSingletonLinearEquivOfMatrix
    (u := fun a b => splitComplexEntry d h a b) (v := fun b a => splitComplexEntry d h b a)
    (fun a => isIdempotentElem_of_splitComplex hd hh hdm hdd hhh h₀ h₁
      (Nat.le_of_lt_succ a.val.isLt))
    (fun b => isIdempotentElem_of_splitComplex hd hh hdm hdd hhh h₀ h₁
      (Nat.le_of_lt_succ b.val.isLt))
    (fun a a' => by
      simpa only [Subtype.ext_iff, Fin.ext_iff] using
        sum_subtype_splitComplexEntry_mul hdm hdd hhh h₀ h₁ (p := fun b => Odd b)
          (Nat.le_of_lt_succ a.val.isLt) (Nat.le_of_lt_succ a'.val.isLt)
          (fun b hb => iff_of_true a.property (Nat.not_odd_iff_even.mp hb)))
    (fun b b' => by
      simpa only [Subtype.ext_iff, Fin.ext_iff] using
        sum_subtype_splitComplexEntry_mul hdm hdd hhh h₀ h₁ (p := fun b => Even b)
          (Nat.le_of_lt_succ b.val.isLt) (Nat.le_of_lt_succ b'.val.isLt)
          (fun a ha => iff_of_false (Nat.not_even_iff_odd.mpr b.property) ha))

@[simp]
theorem coe_evenOddSpanSingletonLinearEquiv_apply
    (x : ∀ a : {a : Fin (m + 1) // Even (a : ℕ)}, (Ideal.span {e a} : Ideal A))
    (b : {b : Fin (m + 1) // Odd (b : ℕ)}) :
    (evenOddSpanSingletonLinearEquiv hd hh hdm hdd hhh h₀ h₁ x b : A) =
      ∑ a, (x a : A) * splitComplexEntry d h a b :=
  coe_piSpanSingletonLinearEquivOfMatrix_apply _ _ _ _ x b

@[simp]
theorem coe_evenOddSpanSingletonLinearEquiv_symm_apply
    (y : ∀ b : {b : Fin (m + 1) // Odd (b : ℕ)}, (Ideal.span {e b} : Ideal A))
    (a : {a : Fin (m + 1) // Even (a : ℕ)}) :
    ((evenOddSpanSingletonLinearEquiv hd hh hdm hdd hhh h₀ h₁).symm y a : A) =
      ∑ b, (y b : A) * splitComplexEntry d h b a :=
  coe_piSpanSingletonLinearEquivOfMatrix_symm_apply _ _ _ _ y a

end Complex

end TauCeti
