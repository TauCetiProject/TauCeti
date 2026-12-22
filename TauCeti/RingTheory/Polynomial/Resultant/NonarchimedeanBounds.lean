/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Abv.Eval
public import TauCeti.RingTheory.Polynomial.Resultant.BinaryForm

import Mathlib.Data.Fintype.Order
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.RingTheory.Valuation.AbsoluteValue

/-!
# Nonarchimedean bounds for binary forms

* `IsNonarchimedean.binaryResultant_mul_iSup_pow_max_le`: a weighted lower bound for
  integral binary forms of degrees `m` and `n`, with input exponent `max m n`.
* `IsNonarchimedean.binaryResultant_mul_iSup_pow_le`: for integral binary forms of common
  degree `d > 0`, the output maximum is at least the absolute value of the resultant times
  the input maximum to the power `d`. It specializes a weighted estimate for differing degrees.
* `IsNonarchimedean.iSup_eval_eq_pow_of_binaryResultant`: when the resultant has absolute
  value one, the output maximum equals the input maximum to the power `d`.
* `IsNonarchimedean.iSup_iterate_eval_eq_pow_of_binaryResultant`: after `n` iterations,
  the output maximum equals the input maximum to the power `d ^ n`.

The lower bound uses `MvPolynomial.IsHomogeneous.exists_mul_add_mul_eq_C_binaryResultant_mul_X_pow`
over the subring of integral elements. The upper bound uses
`IsNonarchimedean.eval_mvPolynomial_le_pow_of_coeff_le_one`.
These are the nonarchimedean estimates of Baker and Rumely, *Equidistribution of small
points, rational dynamics, and potential theory*, Remark 3.3 and Lemma 3.9.
-/

public section

open MvPolynomial

namespace IsNonarchimedean

variable {K : Type*} [CommRing K] {v : AbsoluteValue K ℝ}

variable {F G : MvPolynomial (Fin 2) K} {d : ℕ}

/-- Evaluate the integral resultant certificate at a coordinate attaining the input maximum.
The powers in the estimate are the degrees of the certificate's homogeneous terms. -/
private theorem binaryResultant_mul_iSup_pow_add_sub_one_le_max (hv : IsNonarchimedean v)
    {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hmn : m ≠ 0 ∨ n ≠ 0)
    (hcF : ∀ s, v (F.coeff s) ≤ 1) (hcG : ∀ s, v (G.coeff s) ≤ 1) (x : Fin 2 → K) :
    v (F.binaryResultant G m n) * (⨆ i, v (x i)) ^ (m + n - 1) ≤
      max ((⨆ i, v (x i)) ^ (n - 1) * v (F.eval x))
          ((⨆ i, v (x i)) ^ (m - 1) * v (G.eval x)) := by
  rcases subsingleton_or_nontrivial K with _ | _
  · simp [Subsingleton.eq_zero (α := K)]
  let O := (v.toValuation hv).integer
  let incl : O →+* K := O.subtype
  have lift {P : MvPolynomial (Fin 2) K} (hc : ∀ s, v (P.coeff s) ≤ 1) :
      ∃ Q, map incl Q = P := by
    rw [← Set.mem_range, mem_range_map_iff_coeffs_subset]
    rintro _ hc'
    obtain ⟨s, -, rfl⟩ := mem_coeffs_iff.mp hc'
    refine Set.mem_range.mpr ⟨⟨_, (AbsoluteValue.mem_toValuation_integer_iff hv).mpr (hc s)⟩, ?_⟩
    rw [Subring.subtype_apply]
  obtain ⟨F₀, hF₀⟩ := lift hcF
  obtain ⟨G₀, hG₀⟩ := lift hcG
  let r := ⨆ i, v (x i)
  obtain ⟨k, hk⟩ : ∃ k, v (x k) = r := exists_eq_ciSup_of_finite
  obtain ⟨A, B, hA, hB, h⟩ := IsHomogeneous.exists_mul_add_mul_eq_C_binaryResultant_mul_X_pow
    (.of_map O.subtype_injective (hF₀ ▸ hF)) (.of_map O.subtype_injective (hG₀ ▸ hG)) hmn k
  have he := congrArg (fun P ↦ eval x (map incl P)) h
  simp only [map_add, map_mul, map_pow, map_C, map_X, eval_C, eval_X] at he
  rw [← binaryResultant_map, hF₀, hG₀] at he
  have hbound {P : MvPolynomial (Fin 2) O} {e : ℕ} (hP : P.IsHomogeneous e) :
      v (eval x (map incl P)) ≤ r ^ e := by
    refine hv.eval_mvPolynomial_le_pow_of_coeff_le_one (hP.map incl) (fun s ↦ ?_) x
    rw [coeff_map, Subring.subtype_apply]
    exact (AbsoluteValue.mem_toValuation_integer_iff hv).mp (P.coeff s).property
  have hcert : v (F.binaryResultant G m n) * r ^ (m + n - 1) =
      v (eval x (map incl A) * F.eval x + eval x (map incl B) * G.eval x) := by
    rw [← hk, ← v.map_pow, ← v.map_mul, ← he]
  rw [hcert]
  refine (hv _ _).trans ?_
  simp only [v.map_mul]
  exact max_le_max (mul_le_mul_of_nonneg_right (hbound hA) (v.nonneg _))
    (mul_le_mul_of_nonneg_right (hbound hB) (v.nonneg _))

/-- For integral binary forms of degrees `m` and `n`, at least one positive, put
`D = max m n` and let `r` be the maximum coordinate absolute value. Then `v(Res) * r ^ D`
is bounded by the maximum of `r ^ (D - m) * v(F.eval x)` and `r ^ (D - n) * v(G.eval x)`. -/
theorem binaryResultant_mul_iSup_pow_max_le (hv : IsNonarchimedean v)
    {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (hmn : m ≠ 0 ∨ n ≠ 0)
    (hcF : ∀ s, v (F.coeff s) ≤ 1) (hcG : ∀ s, v (G.coeff s) ≤ 1) (x : Fin 2 → K) :
    v (F.binaryResultant G m n) * (⨆ i, v (x i)) ^ max m n ≤
      max ((⨆ i, v (x i)) ^ (max m n - m) * v (F.eval x))
          ((⨆ i, v (x i)) ^ (max m n - n) * v (G.eval x)) := by
  rcases subsingleton_or_nontrivial K with _ | _
  · simp [Subsingleton.eq_zero (α := K)]
  let r := ⨆ i, v (x i)
  have hr : 0 ≤ r := Real.iSup_nonneg_of_nonnegHomClass v _
  have eval_const {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous 0) (y : Fin 2 → K) :
      P.eval y = P.coeff 0 := by
    have h : P = C (P.coeff 0) :=
      totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr hP)
    exact (congrArg (eval y) h).trans (eval_C _)
  have pow_bound {a : K} (ha : v a ≤ 1) {k : ℕ} (hk : k ≠ 0) :
      v a ^ k * r ^ k ≤ r ^ k * v a := by
    rw [mul_comm (r ^ k)]
    gcongr
    exact pow_le_of_le_one (v.nonneg _) ha hk
  by_cases hm : m = 0
  · subst m
    simp only [binaryResultant_zero_left_deg, v.map_pow, zero_max, Nat.sub_zero, eval_const hF]
    exact le_max_of_le_left (pow_bound (hcF 0) (hmn.resolve_left (not_not_intro rfl)))
  by_cases hn : n = 0
  · subst n
    simp only [binaryResultant_zero_right_deg, v.map_pow, max_zero, Nat.sub_zero, eval_const hG]
    exact le_max_of_le_right (pow_bound (hcG 0) hm)
  rcases hr.eq_or_lt with hr_zero | hr_pos
  · have hz : (⨆ i, v (x i)) = 0 := hr_zero.symm
    rw [hz, zero_pow (by lia), mul_zero]
    exact le_max_of_le_left (mul_nonneg (pow_nonneg le_rfl _) (v.nonneg _))
  -- Cancel the common power left over after shifting to the larger degree.
  have h := hv.binaryResultant_mul_iSup_pow_add_sub_one_le_max hF hG hmn hcF hcG x
  have hL : max m n + (min m n - 1) = m + n - 1 := by omega
  have hF' : max m n - m + (min m n - 1) = n - 1 := by omega
  have hG' : max m n - n + (min m n - 1) = m - 1 := by omega
  apply le_of_mul_le_mul_right _ (pow_pos hr_pos (min m n - 1))
  rwa [mul_assoc, ← pow_add, hL, max_mul_of_nonneg _ _ (pow_nonneg hr _),
    mul_right_comm (r ^ (max m n - m)), mul_right_comm (r ^ (max m n - n)),
    ← pow_add, hF', ← pow_add, hG']

/-- For two integral binary forms of the same positive degree, the absolute value of their
resultant times the degree power of the input maximum bounds the output maximum from below.
The estimate also holds when the resultant vanishes. -/
theorem binaryResultant_mul_iSup_pow_le (hv : IsNonarchimedean v)
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous d) (hd : d ≠ 0)
    (hcF : ∀ s, v (F.coeff s) ≤ 1) (hcG : ∀ s, v (G.coeff s) ≤ 1) (x : Fin 2 → K) :
    v (F.binaryResultant G d d) * (⨆ i, v (x i)) ^ d ≤
      ⨆ i, v (![F.eval x, G.eval x] i) := by
  have h := hv.binaryResultant_mul_iSup_pow_max_le hF hG (.inl hd) hcF hcG x
  simp only [max_self, Nat.sub_self, pow_zero, one_mul] at h
  exact h.trans (max_le
    (Finite.le_ciSup (fun i ↦ v (![F.eval x, G.eval x] i)) 0)
    (Finite.le_ciSup (fun i ↦ v (![F.eval x, G.eval x] i)) 1))

/-- An integral binary lift of positive degree with resultant of absolute value one
raises the maximum coordinate absolute value to the degree power. -/
theorem iSup_eval_eq_pow_of_binaryResultant (hv : IsNonarchimedean v)
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous d) (hd : d ≠ 0)
    (hcF : ∀ s, v (F.coeff s) ≤ 1) (hcG : ∀ s, v (G.coeff s) ≤ 1)
    (hres : v (F.binaryResultant G d d) = 1) (x : Fin 2 → K) :
    (⨆ i, v (![F.eval x, G.eval x] i)) = (⨆ i, v (x i)) ^ d := by
  refine le_antisymm (ciSup_le (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)) ?_
  · simpa only [Matrix.cons_val_zero] using hv.eval_mvPolynomial_le_pow_of_coeff_le_one hF hcF x
  · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using
      hv.eval_mvPolynomial_le_pow_of_coeff_le_one hG hcG x
  · simpa only [hres, one_mul] using hv.binaryResultant_mul_iSup_pow_le hF hG hd hcF hcG x

/-- Iterating a pair of integral binary forms with resultant of absolute value one and
common positive degree `d` raises the maximum coordinate absolute value to `d ^ n`
after `n` iterations. -/
theorem iSup_iterate_eval_eq_pow_of_binaryResultant (hv : IsNonarchimedean v)
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous d) (hd : d ≠ 0)
    (hcF : ∀ s, v (F.coeff s) ≤ 1) (hcG : ∀ s, v (G.coeff s) ≤ 1)
    (hres : v (F.binaryResultant G d d) = 1) (x : Fin 2 → K) (n : ℕ) :
    (⨆ i, v (((fun y ↦ ![F.eval y, G.eval y])^[n]) x i)) = (⨆ i, v (x i)) ^ (d ^ n) := by
  have h : Function.Semiconj (fun y : Fin 2 → K ↦ ⨆ i, v (y i))
      (fun y ↦ ![F.eval y, G.eval y]) (fun r : ℝ ↦ r ^ d) :=
    hv.iSup_eval_eq_pow_of_binaryResultant hF hG hd hcF hcG hres
  simpa only [pow_iterate] using h.iterate_right n x

end IsNonarchimedean
