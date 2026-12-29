/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The approximation theorem for independent valuations

Two valuation subrings `A` and `B` of a field `K` are *independent* when no valuation subring other
than `K` itself contains both. In the order on `ValuationSubring K` this is Mathlib's
`Codisjoint A B`, so no new predicate is introduced here.

This file proves the approximation theorem for finitely many pairwise independent nontrivial
valuations, with value groups of arbitrary rank: elements `a i` of `K` can be approximated
simultaneously, to any prescribed precision for each valuation. For valuations of rank one it
is the Artin–Whaples theorem, whose proof through limits of the powers `z ^ n / (1 + z ^ n)` is not
available when the value group is not archimedean.

## Main results

* `ValuationSubring.codisjoint_iff_forall_exists_mul_eq`: `A` and `B` are independent exactly when
  every element of `K` is a product `a * b` with `a ∈ A` and `b ∈ B`.
* `ValuationSubring.codisjoint_of_not_le`: a valuation subring of rank at most one is independent
  of every valuation subring that it does not contain.
* `Valuation.exists_forall_sub_lt_of_pairwise_codisjoint`: the approximation theorem.
* `Valuation.exists_forall_map_eq_of_pairwise_codisjoint`: values of nonzero elements can be
  prescribed simultaneously.

## References

* A. J. Engler, A. Prestel, *Valued Fields*, Springer, 2005, Section 2.3 and Theorem 2.4.1.
-/

public section

namespace ValuationSubring

variable {K : Type*} [Field K] {A B : ValuationSubring K}

/-- Two valuation subrings of `K` are independent exactly when every element of `K` is a product
of an element of the first and an element of the second. -/
theorem codisjoint_iff_forall_exists_mul_eq :
    Codisjoint A B ↔ ∀ x : K, ∃ a ∈ A, ∃ b ∈ B, a * b = x := by
  simp_rw [codisjoint_iff, SetLike.ext_iff, mem_sup_iff, mem_top, iff_true]

/-- A valuation subring `A` of rank at most one is independent of every valuation subring that it
does not contain. In particular distinct valuation subrings of rank one are independent. -/
theorem codisjoint_of_not_le [Ring.KrullDimLE 1 A] (h : ¬B ≤ A) : Codisjoint A B := by
  rcases eq_self_or_eq_top_of_le (le_sup_left : A ≤ A ⊔ B) with h' | h'
  · exact absurd (h'.symm ▸ le_sup_right) h
  · exact codisjoint_iff.mpr h'

end ValuationSubring

namespace Valuation

variable {K : Type*} [Field K]

section Two

variable {Γ₀ Γ₁ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]

/-- For independent valuations `v` and `w` there is an element whose value is at most a prescribed
nonzero value for `v`, and at least a prescribed value for `w`. -/
theorem exists_map_le_and_le_map_of_codisjoint {v : Valuation K Γ₀} {w : Valuation K Γ₁}
    (h : Codisjoint v.valuationSubring w.valuationSubring) {b : K} (hb : b ≠ 0) (c : K) :
    ∃ y, v y ≤ v b ∧ w c ≤ w y := by
  obtain ⟨s, hs, t, ht, hst⟩ :=
    ValuationSubring.codisjoint_iff_forall_exists_mul_eq.mp h (c / b)
  rw [mem_valuationSubring_iff] at hs ht
  have hc : c = b * s * t := by rw [mul_assoc, hst, mul_div_cancel₀ _ hb]
  refine ⟨b * s, ?_, ?_⟩
  · simpa using mul_le_mul_right hs (v b)
  · rw [hc, map_mul]
    exact mul_le_of_le_one_right' ht

/-- For independent nontrivial valuations `v` and `w` there is an element that is close to `1` for
`v` and close to `0` for `w`. -/
private theorem exists_sub_one_lt_and_lt {v : Valuation K Γ₀} {w : Valuation K Γ₁}
    (hv : v.IsNontrivial) (hw : w.IsNontrivial)
    (h : Codisjoint v.valuationSubring w.valuationSubring) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ e, v (e - 1) < v a ∧ w e < w b := by
  obtain ⟨p, hp0, hpa, hp1⟩ := hv.exists_ne_zero_map_lt ha
  obtain ⟨q, hq0, hqb, hq1⟩ := hw.exists_ne_zero_map_lt hb
  obtain ⟨y, hyw, hyv⟩ := exists_map_le_and_le_map_of_codisjoint h.symm hq0 p⁻¹
  -- `y` is large for `v` and small for `w`, so `y / (1 + y)` is the required element.
  have hvp : 0 < v p := v.pos_iff.mpr hp0
  have hy1 : 1 < v y := lt_of_lt_of_le (by rw [map_inv₀]; exact (one_lt_inv₀ hvp).mpr hp1) hyv
  have hv1 : v (1 + y) = v y := v.map_add_eq_of_lt_right (by rwa [map_one])
  have hw1 : w (1 + y) = 1 := w.map_one_add_of_lt (hyw.trans_lt hq1)
  have hne : 1 + y ≠ 0 := fun h0 ↦ by simp [h0] at hw1
  refine ⟨y / (1 + y), ?_, ?_⟩
  · have he : y / (1 + y) - 1 = -(1 + y)⁻¹ := by field_simp; ring
    rw [he, v.map_neg, map_inv₀, hv1]
    refine lt_of_le_of_lt ?_ hpa
    rw [map_inv₀] at hyv
    exact inv_le_of_inv_le₀ hvp hyv
  · rw [map_div₀, hw1, div_one]
    exact hyw.trans_lt hqb

end Two

section Truncation

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {e u : K}

/-- One of the two elements `e / (1 + e * (e - 1))` and `e / (1 + e * (e - 1) * e)` is integral for
`v`. If `e` is integral, this is because the two denominators generate the unit ideal. -/
private theorem exists_map_div_le_one (e : K) :
    ∃ u, (u = 1 ∨ u = e) ∧ v (e / (1 + e * (e - 1) * u)) ≤ 1 := by
  rcases lt_or_ge 1 (v e) with he | he
  · refine ⟨1, Or.inl rfl, ?_⟩
    have h0 : 0 < v e := zero_lt_one.trans he
    have h1 : v (e * (e - 1)) = v e * v e := by
      rw [map_mul, v.map_sub_eq_of_lt_left (by rwa [map_one])]
    have h2 : v (1 + e * (e - 1) * 1) = v e * v e := by
      rw [mul_one, v.map_add_eq_of_lt_right, h1]
      rw [h1, map_one]
      exact one_lt_mul'' he he
    rw [map_div₀, h2, div_le_one₀ (mul_pos h0 h0)]
    exact le_mul_of_one_le_right' he.le
  · -- The identity `(1 - e ^ 2) * D₁ + e * D₂ = 1` for the two denominators `D₁` and `D₂`.
    have key : (1 - e ^ 2) * (1 + e * (e - 1) * 1) + e * (1 + e * (e - 1) * e) = 1 := by ring
    have hsq : v (1 - e ^ 2) ≤ 1 :=
      v.map_sub_le (map_one v).le (by rw [map_pow]; exact pow_le_one he 2)
    have main : 1 ≤ v (1 + e * (e - 1) * 1) ∨ 1 ≤ v (1 + e * (e - 1) * e) := by
      by_contra! hlt
      have := v.map_add_lt (x := (1 - e ^ 2) * (1 + e * (e - 1) * 1))
        (y := e * (1 + e * (e - 1) * e)) (g := 1)
        (by rw [map_mul]; exact (mul_le_of_le_one_left' hsq).trans_lt hlt.1)
        (by rw [map_mul]; exact (mul_le_of_le_one_left' he).trans_lt hlt.2)
      rw [key, map_one] at this
      exact this.false
    rcases main with h | h
    · exact ⟨1, Or.inl rfl, by rw [map_div₀]; exact div_le_one_of_le₀ (he.trans h) zero_le⟩
    · exact ⟨e, Or.inr rfl, by rw [map_div₀]; exact div_le_one_of_le₀ (he.trans h) zero_le⟩

variable {v}

/-- Passing from `e` to `e / (1 + e * (e - 1) * u)` does not change the value of `e` if that
value is less than `1`. -/
private theorem map_div_eq_of_map_lt_one (hu : u = 1 ∨ u = e) (he : v e < 1) :
    v (e / (1 + e * (e - 1) * u)) = v e := by
  have hsub : v (e - 1) ≤ 1 := v.map_sub_le he.le (map_one v).le
  have hu1 : v u ≤ 1 := by rcases hu with rfl | rfl <;> simp [he.le]
  have hD : v (1 + e * (e - 1) * u) = 1 := by
    refine v.map_one_add_of_lt ?_
    rw [map_mul, map_mul]
    exact mul_lt_one_of_lt_of_le (mul_lt_one_of_lt_of_le he hsub) hu1
  rw [map_div₀, hD, div_one]

/-- If `e` is close to `1`, then `e / (1 + e * (e - 1) * u)` is at least as close to `1`. -/
private theorem map_div_sub_one_le (hu : u = 1 ∨ u = e) (he : v (e - 1) < 1) :
    v (e / (1 + e * (e - 1) * u) - 1) ≤ v (e - 1) := by
  have he1 : v e = 1 := by simpa using v.map_one_add_of_lt he
  have hu1 : v u ≤ 1 := by rcases hu with rfl | rfl <;> simp [he1]
  have hD : v (1 + e * (e - 1) * u) = 1 := by
    refine v.map_one_add_of_lt ?_
    rw [map_mul, map_mul, he1, one_mul]
    exact mul_lt_one_of_lt_of_le he hu1
  have hne : 1 + e * (e - 1) * u ≠ 0 := fun h0 ↦ by simp [h0] at hD
  have hid : e / (1 + e * (e - 1) * u) - 1 =
      (e - 1) * (1 - e * u) / (1 + e * (e - 1) * u) := by
    field_simp
    ring
  rw [hid, map_div₀, hD, div_one, map_mul]
  refine mul_le_of_le_one_right' (v.map_sub_le (map_one v).le ?_)
  rwa [map_mul, he1, one_mul]

end Truncation

variable {ι : Type*} {Γ₀ : ι → Type*} [∀ i, LinearOrderedCommGroupWithZero (Γ₀ i)]

/-- If a nontrivial valuation `v i` is independent of each of the nontrivial valuations `v j` with
`j ∈ s`, there is an element that is close to `1` for `v i` and close to `0` for all these
`v j`. -/
private theorem exists_sub_one_lt_and_forall_lt (v : ∀ i, Valuation K (Γ₀ i))
    (hv : ∀ i, (v i).IsNontrivial) (i : ι) (s : Finset ι)
    (hind : ∀ j ∈ s, Codisjoint (v i).valuationSubring (v j).valuationSubring)
    (a : K) (ha : a ≠ 0) (b : ι → K) (hb : ∀ j, b j ≠ 0) :
    ∃ e, v i (e - 1) < v i a ∧ ∀ j ∈ s, v j e < v j (b j) := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty => exact ⟨1, by simpa [(v i).pos_iff] using ha, by simp⟩
  | insert k s hk ih =>
    obtain ⟨a', ha'0, ha'a, ha'1⟩ := (hv i).exists_ne_zero_map_lt ha
    -- `f` treats the pair `v i`, `v k`; `e` treats `s`, with a precision depending on `f`.
    obtain ⟨f, hfi, hfk⟩ := exists_sub_one_lt_and_lt (hv i) (hv k)
      (hind k (Finset.mem_insert_self k s)) ha'0 (hb k)
    have hf1 : v i f = 1 := by simpa using (v i).map_one_add_of_lt (hfi.trans ha'1)
    have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hf1
    choose c hc0 hcb hc1 using fun j ↦
      (hv j).exists_ne_zero_map_lt (div_ne_zero (hb j) hf0)
    obtain ⟨e, hei, hes⟩ := ih (fun j hj ↦ hind j (Finset.mem_insert_of_mem hj)) a' ha'0 c hc0
    -- Replace `e` by an element that is moreover integral for `v k`.
    obtain ⟨u, hu, huk⟩ := (v k).exists_map_div_le_one e
    set e' := e / (1 + e * (e - 1) * u) with he'
    have he'i : v i (e' - 1) < v i a' :=
      (map_div_sub_one_le hu (hei.trans ha'1)).trans_lt hei
    have he'1 : v i e' = 1 := by simpa using (v i).map_one_add_of_lt (he'i.trans ha'1)
    refine ⟨e' * f, ?_, fun j hj ↦ ?_⟩
    · have hid : e' * f - 1 = e' * (f - 1) + (e' - 1) := by ring
      rw [hid]
      exact ((v i).map_add_lt (by rwa [map_mul, he'1, one_mul]) he'i).trans ha'a
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [map_mul]
        exact (mul_le_of_le_one_left' huk).trans_lt hfk
      · have hlt : v j e' < v j (b j / f) := by
          rw [he', map_div_eq_of_map_lt_one hu ((hes j hj).trans (hc1 j))]
          exact (hes j hj).trans (hcb j)
        rwa [map_div₀ (v j) (b j) f, lt_div_iff₀ ((v j).pos_iff.mpr hf0), ← map_mul] at hlt

/-- **The approximation theorem for independent valuations.** Let `v i` be finitely many nontrivial
valuations on a field `K`, of arbitrary rank, whose valuation subrings are pairwise independent.
Given elements `a i` and nonzero elements `b i` of `K`, some `x` in `K` satisfies
`v i (x - a i) < v i (b i)` for all `i`.

The precision is given by the value of a nonzero element of `K`, not by an arbitrary nonzero element
of `Γ₀ i`, which could be smaller than all nonzero values of `v i`. -/
theorem exists_forall_sub_lt_of_pairwise_codisjoint [Finite ι] (v : ∀ i, Valuation K (Γ₀ i))
    (hv : ∀ i, (v i).IsNontrivial)
    (hind : Pairwise fun i j ↦ Codisjoint (v i).valuationSubring (v j).valuationSubring)
    (a b : ι → K) (hb : ∀ i, b i ≠ 0) : ∃ x, ∀ i, v i (x - a i) < v i (b i) := by
  classical
  have := Fintype.ofFinite ι
  -- `t j i` is the precision needed at `v i` for the coefficient of `a j`.
  let t (j i : ι) : K := if a j = 0 then 1 else b i / a j
  have ht (j i : ι) : t j i ≠ 0 := by
    simp only [t]
    split_ifs with h
    · exact one_ne_zero
    · exact div_ne_zero (hb i) h
  have hmul {j i : ι} {y : K} (hy : v i y < v i (t j i)) : v i (a j * y) < v i (b i) := by
    by_cases h : a j = 0
    · simpa [h, (v i).pos_iff] using hb i
    · simp only [t, h, ↓reduceIte, map_div₀] at hy
      rwa [lt_div_iff₀' ((v i).pos_iff.mpr h), ← map_mul] at hy
  choose e he he' using fun j ↦ exists_sub_one_lt_and_forall_lt v hv j (Finset.univ.erase j)
    (fun i hi ↦ hind (Finset.ne_of_mem_erase hi).symm) (t j j) (ht j j) (t j) (ht j)
  refine ⟨∑ j, a j * e j, fun i ↦ ?_⟩
  have hsum : ∑ j, a j * e j - a i = a i * (e i - 1) + ∑ j ∈ Finset.univ.erase i, a j * e j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  rw [hsum]
  refine (v i).map_add_lt (hmul (he i)) ((v i).map_sum_lt ((v i).ne_zero_iff.mpr (hb i)) ?_)
  exact fun j hj ↦ hmul (he' j i (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm,
    Finset.mem_univ i⟩))

/-- For finitely many pairwise independent valuations `v i` on a field `K`, the values can be
prescribed simultaneously: given nonzero `b i` in `K`, some `x` in `K` has the same value as `b i`
for `v i`, for all `i`. -/
theorem exists_forall_map_eq_of_pairwise_codisjoint [Finite ι] (v : ∀ i, Valuation K (Γ₀ i))
    (hind : Pairwise fun i j ↦ Codisjoint (v i).valuationSubring (v j).valuationSubring)
    (b : ι → K) (hb : ∀ i, b i ≠ 0) : ∃ x, ∀ i, v i x = v i (b i) := by
  -- Approximate for the nontrivial `v i`; a trivial `v i` only requires that `x` is nonzero.
  obtain ⟨y, hy⟩ := exists_forall_sub_lt_of_pairwise_codisjoint
    (fun i : {i // (v i).IsNontrivial} ↦ v i) (fun i ↦ i.property)
    (hind.comp_of_injective Subtype.val_injective) (fun i ↦ b i) (fun i ↦ b i) fun i ↦ hb i
  have hy' (i : ι) (hi : (v i).IsNontrivial) : v i y = v i (b i) :=
    (v i).map_eq_of_sub_lt (hy ⟨i, hi⟩)
  obtain ⟨x, hx0, hx⟩ : ∃ x ≠ 0, ∀ i, (v i).IsNontrivial → v i x = v i (b i) := by
    by_cases h : ∃ i, (v i).IsNontrivial
    · obtain ⟨i, hi⟩ := h
      exact ⟨y, (v i).ne_zero_iff.mp (hy' i hi ▸ (v i).ne_zero_iff.mpr (hb i)), hy'⟩
    · exact ⟨1, one_ne_zero, fun i hi ↦ absurd ⟨i, hi⟩ h⟩
  refine ⟨x, fun i ↦ ?_⟩
  by_cases hi : (v i).IsNontrivial
  · exact hx i hi
  · have h1 {z : K} (hz : z ≠ 0) : v i z = 1 := by
      by_contra hz1
      exact hi ⟨z, (v i).ne_zero_iff.mpr hz, hz1⟩
    rw [h1 hx0, h1 (hb i)]

end Valuation
