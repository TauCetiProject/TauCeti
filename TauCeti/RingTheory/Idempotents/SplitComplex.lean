/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Primitive.Basic

/-!
# Split complexes of principal left ideals

Let `A` be a semiring. A matrix `u a b` of elements with `u a b ∈ A f_b` acts by right
multiplication as a map `⨁ₐ A eₐ → ⨁_b A f_b`, and two matrices which are inverse to each other
relative to the `eₐ` and `f_b` give an isomorphism
(`TauCeti.piSpanSingletonLinearEquivOfMatrix`).

The case of interest is a finite complex

`0 → A e₀ → A e₁ → ⋯ → A eₘ → 0`

given by right multiplication by `d_l ∈ A e_(l+1)`, with a contracting homotopy given by right
multiplication by `h_l ∈ A e_l`, so that `d₀ h₀ = e₀` and
`d_(l+1) h_(l+1) + h_l d_l = e_(l+1)`. If moreover `h_(l+1) h_l = 0`, then the sum of the
differential and the homotopy is an isomorphism from the sum of the terms in even degrees to the sum
of the terms in odd degrees (`TauCeti.evenOddSpanSingletonLinearEquiv`). It is the alternating sum
identity for the classes of the terms, realized by an explicit map.
-/

public section

namespace TauCeti

section Matrix

variable {A ι κ : Type*} [Semiring A] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {e : ι → A} {f : κ → A} {u : ι → κ → A} {v : κ → ι → A}
  (hu : ∀ a b, u a b * f b = u a b) (hv : ∀ b a, v b a * e a = v b a)
  (huv : ∀ a a', ∑ b, u a b * v b a' = if a = a' then e a else 0)
  (hvu : ∀ b b', ∑ a, v b a * u a b' = if b = b' then f b else 0)

omit [Fintype ι] [DecidableEq κ] in
include hv huv in
private theorem isIdempotentElem_of_matrix (a : ι) : IsIdempotentElem (e a) := by
  have h := huv a a
  rw [ite_eq_left rfl] at h
  calc e a * e a = (∑ b, u a b * v b a) * e a := by rw [h]
    _ = e a := by
      simp only [Finset.sum_mul, mul_assoc, hv]
      exact h

/-- **An isomorphism of sums of principal left ideals from a pair of inverse matrices.** Right
multiplication by the matrix `u`, that is `x ↦ (∑ₐ xₐ * u a b)_b`, is an isomorphism from the
product of the left ideals `A eₐ` to the product of the left ideals `A f_b`, with inverse right
multiplication by `v`, when `u a b ∈ A f_b`, `v b a ∈ A eₐ`, and `u v` and `v u` are the diagonal
matrices with entries `eₐ` and `f_b`. -/
def piSpanSingletonLinearEquivOfMatrix :
    (∀ a, (Ideal.span {e a} : Ideal A)) ≃ₗ[A] (∀ b, (Ideal.span {f b} : Ideal A)) where
  toFun x b := ⟨∑ a, (x a : A) * u a b, Submodule.sum_mem _ fun a _ =>
    Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton'.2 ⟨u a b, hu a b⟩)⟩
  map_add' x y := funext fun b => Subtype.ext (by simp [add_mul, Finset.sum_add_distrib])
  map_smul' c x := funext fun b => Subtype.ext (by simp [mul_assoc, Finset.mul_sum])
  invFun y a := ⟨∑ b, (y b : A) * v b a, Submodule.sum_mem _ fun b _ =>
    Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton'.2 ⟨v b a, hv b a⟩)⟩
  left_inv x := by
    ext a
    have hx := (mem_span_singleton_iff_mul_eq_self (isIdempotentElem_of_matrix hv huv a)).1
      (x a).property
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, huv, hx]
  right_inv y := by
    ext b
    have hy := (mem_span_singleton_iff_mul_eq_self (isIdempotentElem_of_matrix hu hvu b)).1
      (y b).property
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hvu, hy]

@[simp]
theorem coe_piSpanSingletonLinearEquivOfMatrix_apply (x : ∀ a, (Ideal.span {e a} : Ideal A))
    (b : κ) :
    (piSpanSingletonLinearEquivOfMatrix hu hv huv hvu x b : A) = ∑ a, (x a : A) * u a b :=
  (rfl)

@[simp]
theorem coe_piSpanSingletonLinearEquivOfMatrix_symm_apply
    (y : ∀ b, (Ideal.span {f b} : Ideal A)) (a : ι) :
    ((piSpanSingletonLinearEquivOfMatrix hu hv huv hvu).symm y a : A) = ∑ b, (y b : A) * v b a :=
  (rfl)

end Matrix

section Complex

variable {A : Type*} [Semiring A] {m : ℕ} {e d h : ℕ → A}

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

variable (hd : ∀ l, d l * e (l + 1) = d l) (hh : ∀ l, h l * e l = h l)
  (hm : ∀ l, m < l → e l = 0) (hdd : ∀ l, d l * d (l + 1) = 0) (hhh : ∀ l, h (l + 1) * h l = 0)
  (h₀ : d 0 * h 0 = e 0) (h₁ : ∀ l, d (l + 1) * h (l + 1) + h l * d l = e (l + 1))

include hd hh in
private theorem splitComplexEntry_mul (a b : ℕ) :
    splitComplexEntry d h a b * e b = splitComplexEntry d h a b := by
  rw [splitComplexEntry]
  split_ifs with h₁ h₂
  · rw [h₁, hd]
  · rw [hh]
  · rw [zero_mul]

include hd hm hdd hhh h₀ h₁ in
private theorem sum_splitComplexEntry_mul {a : ℕ} (ha : a ≤ m) (c : ℕ) :
    ∑ b ∈ Finset.range (m + 1), splitComplexEntry d h a b * splitComplexEntry d h b c =
      if a = c then e a else 0 := by
  have hdm : d m = 0 := by rw [← hd, hm _ (Nat.lt_succ_self m), mul_zero]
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
    · rw [splitComplexEntry_succ_right, hdd]
    · rw [splitComplexEntry_eq_zero _ _ (by omega) (by omega), mul_zero]
  | succ a =>
    rw [Finset.sum_eq_add_of_mem (a + 2) a (by simp; omega) (by simp; omega) (by omega)
      fun b _ hb => by rw [splitComplexEntry_eq_zero _ _ (by omega) (by omega), zero_mul],
      splitComplexEntry_succ_right, splitComplexEntry_succ_left]
    rcases eq_or_ne c (a + 1) with rfl | hc
    · simp [h₁]
    rw [ite_eq_right (Ne.symm hc)]
    rcases eq_or_ne c (a + 3) with rfl | hc₃
    · rw [splitComplexEntry_succ_right, hdd,
        splitComplexEntry_eq_zero _ _ (by omega) (by omega), mul_zero, add_zero]
    rw [splitComplexEntry_eq_zero (a := a + 2) (b := c) _ _ (by omega) (by omega), mul_zero,
      zero_add]
    rcases eq_or_ne a (c + 1) with rfl | hc'
    · rw [splitComplexEntry_succ_left, hhh]
    · rw [splitComplexEntry_eq_zero _ _ (by omega) hc', mul_zero]

private theorem splitComplexEntry_eq_zero_of_parity (d h : ℕ → A) {a b : ℕ}
    (hab : Even a ↔ Even b) : splitComplexEntry d h a b = 0 := by
  refine splitComplexEntry_eq_zero d h ?_ ?_ <;> rintro rfl <;>
    grind

include hd hm hdd hhh h₀ h₁ in
/-- The matrix of the sum of the differential and the homotopy squares to the diagonal matrix of
the idempotents, also when the intermediate positions are restricted to those of the parity opposite
to the outer ones. -/
private theorem sum_subtype_splitComplexEntry_mul {p : ℕ → Prop} [DecidablePred p]
    {a : ℕ} (ha : a ≤ m) (hp : ∀ b, ¬p b → (Even a ↔ Even b)) (c : ℕ) :
    ∑ b : {b : Fin (m + 1) // p b}, splitComplexEntry d h a b * splitComplexEntry d h b c =
      if a = c then e a else 0 := by
  rw [← sum_splitComplexEntry_mul hd hm hdd hhh h₀ h₁ ha c, ← Fin.sum_univ_eq_sum_range
    (fun b => splitComplexEntry d h a b * splitComplexEntry d h b c),
    ← Finset.sum_subtype (Finset.univ.filter fun b : Fin (m + 1) => p b) (by simp)
      (fun b => splitComplexEntry d h a b * splitComplexEntry d h b c)]
  refine Finset.sum_filter_of_ne fun b _ hb => ?_
  by_contra hpb
  exact hb (by rw [splitComplexEntry_eq_zero_of_parity d h (hp b hpb), zero_mul])

include hd hh hm hdd hhh h₀ h₁ in
/-- **The even and odd parts of a split complex of principal left ideals are isomorphic.** Let
`d_l ∈ A e_(l+1)` be a complex, `d_l d_(l+1) = 0`, with a contracting homotopy `h_l ∈ A e_l`,
`d₀ h₀ = e₀` and `d_(l+1) h_(l+1) + h_l d_l = e_(l+1)`, such that `h_(l+1) h_l = 0`, and suppose
that `e_l = 0` for `l > m`. Right multiplication by the sum of the differential and the homotopy
is an isomorphism from the product of the `A e_l` for even `l ≤ m` to the product of those for odd
`l ≤ m`, and its inverse is given by the same formula. -/
def evenOddSpanSingletonLinearEquiv :
    (∀ a : {a : Fin (m + 1) // Even (a : ℕ)}, (Ideal.span {e a} : Ideal A)) ≃ₗ[A]
      (∀ b : {b : Fin (m + 1) // Odd (b : ℕ)}, (Ideal.span {e b} : Ideal A)) :=
  piSpanSingletonLinearEquivOfMatrix
    (u := fun a b => splitComplexEntry d h a b) (v := fun b a => splitComplexEntry d h b a)
    (fun _ _ => splitComplexEntry_mul hd hh _ _) (fun _ _ => splitComplexEntry_mul hd hh _ _)
    (fun a a' => by
      simpa only [Subtype.ext_iff, Fin.ext_iff] using
        sum_subtype_splitComplexEntry_mul hd hm hdd hhh h₀ h₁ (p := fun b => Odd b) (by omega)
          (fun b hb => iff_of_true a.property (Nat.not_odd_iff_even.mp hb)) a')
    (fun b b' => by
      simpa only [Subtype.ext_iff, Fin.ext_iff] using
        sum_subtype_splitComplexEntry_mul hd hm hdd hhh h₀ h₁ (p := fun b => Even b) (by omega)
          (fun a ha => iff_of_false (Nat.not_even_iff_odd.mpr b.property) ha) b')

@[simp]
theorem coe_evenOddSpanSingletonLinearEquiv_apply
    (x : ∀ a : {a : Fin (m + 1) // Even (a : ℕ)}, (Ideal.span {e a} : Ideal A))
    (b : {b : Fin (m + 1) // Odd (b : ℕ)}) :
    (evenOddSpanSingletonLinearEquiv hd hh hm hdd hhh h₀ h₁ x b : A) =
      ∑ a, (x a : A) * splitComplexEntry d h a b := (rfl)

@[simp]
theorem coe_evenOddSpanSingletonLinearEquiv_symm_apply
    (y : ∀ b : {b : Fin (m + 1) // Odd (b : ℕ)}, (Ideal.span {e b} : Ideal A))
    (a : {a : Fin (m + 1) // Even (a : ℕ)}) :
    ((evenOddSpanSingletonLinearEquiv hd hh hm hdd hhh h₀ h₁).symm y a : A) =
      ∑ b, (y b : A) * splitComplexEntry d h b a := (rfl)

end Complex

end TauCeti
