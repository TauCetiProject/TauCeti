/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RingTheory.Polynomial.Dickson.Explicit

/-!
# Rigidity of Dickson polynomials and the polynomial Pell equation

This file proves two characterizations of Dickson polynomials `D_n(X, 1)`:
1. **Rigidity** (`TauCeti.eq_of_dickson_one_one_comp_add_C_eq`): linear equivalences of
   `D_n(X, 1)` for `n > 1` nonzero in `F`.
2. **Polynomial Pell equation** (`TauCeti.eq_dickson_or_neg_dickson_of_sub_two_mul_add_two_eq`,
   `TauCeti.exists_eq_dickson_of_sub_C_mul_sub_C_eq`): classification of solutions to
   `(Q - q₁)(Q - q₂) = (X - ξ₁)(X - ξ₂) S ^ 2` (`2 ≠ 0`, `ξ₁ ≠ ξ₂`) over any field.

## References
* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge Univ. Press, 2000,
  Section 1.4, Lemmas 4–5 (pp. 27–29) and Lemmas 13–16 (pp. 42–44).
-/

public section

open Polynomial Finset

namespace TauCeti

/-! ### Rigidity of Dickson polynomials -/

section Rigidity

variable {R : Type*} [CommRing R]

private theorem coeff_dickson_one_one_sub_two {n : ℕ} (hn : 2 ≤ n) :
    (dickson 1 (1 : R) n).coeff (n - 2) = -(n : R) := by
  rw [dickson_one_eq_sum (1 : R) (by omega), finsetSum_coeff, Finset.sum_eq_single 1]
  · have h := dicksonCoeff_eq_choose_add_choose (n - 2) 0
    rw [show n - 2 + 0 + 2 = n by omega, show (0 : ℕ) + 1 = 1 by rfl, Nat.choose_one_right,
      Nat.choose_zero_right] at h; simp [show dicksonCoeff n 1 = n by omega]
  · intro i hi h1; rw [Finset.mem_range] at hi
    rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  · exact fun h1 ↦ absurd (Finset.mem_range.mpr (by omega)) h1

private theorem dickson_one_one_comp_neg_X (n : ℕ) :
    (dickson 1 (1 : R) n).comp (-X) = C ((-1 : R) ^ n) * dickson 1 (1 : R) n := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih₀ ih₁ =>
    rw [dickson_add_two, sub_comp, mul_comp, mul_comp, C_comp, X_comp, ih₀, ih₁]
    simp only [pow_succ, C_mul, C_neg, C_1]; ring

private theorem natDegree_C_mul_X_add_C_pow_le (a b : R) (m : ℕ) :
    ((C a * X + C b) ^ m).natDegree ≤ m :=
  natDegree_pow_le.trans <| (Nat.mul_le_mul_left m <|
    natDegree_add_C.trans_le ((natDegree_C_mul_le a X).trans natDegree_X_le)).trans_eq (mul_one m)

private theorem coeff_C_mul_X_add_C_pow_top (a b : R) (m : ℕ) :
    ((C a * X + C b) ^ (m + 1)).coeff (m + 1) = a ^ (m + 1) ∧
      ((C a * X + C b) ^ (m + 1)).coeff m = ((m + 1 : ℕ) : R) * a ^ m * b := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hgt : ((C a * X + C b) ^ (m + 1)).coeff (m + 2) = 0 := coeff_eq_zero_of_natDegree_lt
      ((natDegree_C_mul_X_add_C_pow_le a b (m + 1)).trans_lt (by omega))
    refine ⟨?_, ?_⟩ <;>
      rw [pow_succ', add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul, coeff_C_mul, ih.left]
    · rw [hgt]; ring
    · rw [ih.right]; push_cast; ring

private theorem coeff_comp_C_mul_X (p : R[X]) (a : R) (k : ℕ) :
    (p.comp (C a * X)).coeff k = a ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [add_comp, ihp, ihq, mul_add]
  | monomial n r =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : k = n <;> simp [h, mul_comm]

private theorem coeff_dickson_comp_top (a b : R) {n : ℕ} (hn : 2 ≤ n) :
    ((dickson 1 (1 : R) n).comp (C a * X + C b)).coeff n = a ^ n ∧
      ((dickson 1 (1 : R) n).comp (C a * X + C b)).coeff (n - 1) = (n : R) * a ^ (n - 1) * b := by
  have hsingle (k : ℕ) (hk : n - 1 ≤ k) :
      ((dickson 1 (1 : R) n).comp (C a * X + C b)).coeff k = ((C a * X + C b) ^ n).coeff k := by
    rw [dickson_one_eq_sum (1 : R) (by omega), Polynomial.sum_comp, finsetSum_coeff,
      Finset.sum_eq_single 0]
    · simp [show n ≠ 0 by omega]
    · intro i _ hi; rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_X_add_C_pow_le a b (n - 2 * i)).trans_lt
          (by omega)), mul_zero]
    · exact fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa [hsingle (m + 1) (by omega), hsingle m (by omega)] using coeff_C_mul_X_add_C_pow_top a b m

/-- **Rigidity of Dickson polynomials** under linear changes of variable: over a field `F`, for
`n > 1` nonzero in `F` and `a ≠ 0`, `D_n(a X + b, 1) + d = c D_n(X, 1)` forces `b = 0`,
`c = a ^ n`, and either `n = 2` or (`d = 0` and `a = ±1`) (Schinzel, Section 1.4, Lemma 5). -/
theorem eq_of_dickson_one_one_comp_add_C_eq {F : Type*} [Field F] {n : ℕ} (hn : 1 < n)
    (hnF : (n : F) ≠ 0) {a b c d : F} (ha : a ≠ 0)
    (h : (dickson 1 (1 : F) n).comp (C a * X + C b) + C d = C c * dickson 1 (1 : F) n) :
    b = 0 ∧ c = a ^ n ∧ (n = 2 ∨ (d = 0 ∧ (a = 1 ∨ a = -1))) := by
  obtain ⟨htop, hsub⟩ := coeff_dickson_comp_top a b hn
  obtain ⟨hdtop, hdsub⟩ := by simpa using coeff_dickson_comp_top (1 : F) 0 hn
  have hcn : c = a ^ n := by
    simpa [htop, hdtop, coeff_C, show n ≠ 0 by omega] using (congrArg (fun p ↦ p.coeff n) h).symm
  have hb : b = 0 := by
    have h1 := congrArg (fun p ↦ p.coeff (n - 1)) h
    rw [coeff_add, hsub, coeff_C, ite_eq_right_iff.mpr (by omega), add_zero, coeff_C_mul, hdsub,
      mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hnF (pow_ne_zero _ ha))
  refine ⟨hb, hcn, ?_⟩
  rcases eq_or_ne n 2 with rfl | hn2; · exact Or.inl rfl
  right; subst hb; subst hcn; simp only [map_zero, add_zero] at h
  have ha2 : a = 1 ∨ a = -1 := by
    have h1 := congrArg (fun p ↦ p.coeff (n - 2)) h
    rw [coeff_add, coeff_comp_C_mul_X, coeff_C, ite_eq_right_iff.mpr (by omega), add_zero,
      coeff_C_mul, coeff_dickson_one_one_sub_two hn] at h1
    have hpow : a ^ n = a ^ (n - 2) * a ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hn]
    exact sq_eq_one_iff.mp (sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination h1 + -(n : F) * hpow : a ^ (n - 2) * -(n : F) * (1 - a ^ 2) = 0)
      ).resolve_left (mul_ne_zero (pow_ne_zero _ ha) (neg_ne_zero.mpr hnF)))).symm
  rw [show (dickson 1 (1 : F) n).comp (C a * X) = C (a ^ n) * dickson 1 (1 : F) n by
    rcases ha2 with rfl | rfl <;> simp [dickson_one_one_comp_neg_X]] at h
  exact ⟨C_eq_zero.mp (add_left_cancel (h.trans (add_zero _).symm)), ha2⟩

end Rigidity

/-! ### The polynomial Pell equation -/

section Pell

variable {F : Type*} [Field F]

private theorem eq_of_eval_ne_zero [IsAlgClosed F] {p q : F[X]}
    (h : ∀ z : F, z ≠ 0 → p.eval z = q.eval z) : p = q :=
  eq_of_infinite_eval_eq p q ((Set.finite_singleton (0 : F)).infinite_compl.mono fun z hz ↦
    h z (Set.mem_compl_singleton_iff.mp hz))

private theorem exists_sq_of_even_rootMultiplicity [IsAlgClosed F] {f : F[X]}
    (heven : ∀ r : F, Even (f.rootMultiplicity r)) : ∃ g : F[X], f = g ^ 2 := by
  classical
  obtain ⟨c, hc⟩ := IsAlgClosed.isSquare f.leadingCoeff
  refine ⟨C c * ∏ r ∈ f.roots.toFinset, (X - C r) ^ (f.rootMultiplicity r / 2), ?_⟩
  rw [mul_pow, ← C_pow, sq c, ← hc, ← Finset.prod_pow,
    show ∏ r ∈ f.roots.toFinset, ((X - C r) ^ (f.rootMultiplicity r / 2)) ^ 2 =
        (f.roots.map fun r ↦ X - C r).prod by
      rw [Finset.prod_multiset_map_count]; refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [← pow_mul, count_roots]; obtain ⟨k, hk⟩ := heven r; rw [hk]; congr 1; omega]
  exact (IsAlgClosed.splits f).eq_prod_roots

private theorem exists_mul_X_pow_of_mul_eq_C_mul_X_pow {c : F} (hc : c ≠ 0) :
    ∀ {d : ℕ} {p q : F[X]}, p * q = C c * X ^ d →
      ∃ u v : F, ∃ j ≤ d, p = C u * X ^ j ∧ q = C v * X ^ (d - j) ∧ u * v = c
  | 0, p, q, h => by
    simp only [pow_zero, mul_one] at h; have hne : p * q ≠ 0 := h.symm ▸ C_ne_zero.mpr hc
    have hdeg : p.natDegree + q.natDegree = 0 := by
      rw [← natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), h, natDegree_C]
    obtain ⟨u, rfl⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right hdeg)
    obtain ⟨v, rfl⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left hdeg)
    exact ⟨u, v, 0, le_rfl, by simp, by simp, C_inj.mp (by simpa [C_mul] using h)⟩
  | d + 1, p, q, h => by
    rcases (Polynomial.prime_X (R := F)).dvd_or_dvd
      (by rw [h, pow_succ']; exact ⟨C c * X ^ d, by ring⟩ : X ∣ p * q) with ⟨p', rfl⟩ | ⟨q', rfl⟩
    · obtain ⟨u, v, j, hj, rfl, rfl, huv⟩ := exists_mul_X_pow_of_mul_eq_C_mul_X_pow hc
        (mul_left_cancel₀ (X_ne_zero (R := F)) (by linear_combination h : X * (p' * q) = _))
      exact ⟨u, v, j + 1, by omega, by rw [pow_succ']; ring, by rw [Nat.succ_sub_succ], huv⟩
    · obtain ⟨u, v, j, hj, rfl, rfl, huv⟩ := exists_mul_X_pow_of_mul_eq_C_mul_X_pow hc
        (mul_left_cancel₀ (X_ne_zero (R := F)) (by linear_combination h : X * (p * q') = _))
      exact ⟨u, v, j, Nat.le_succ_of_le hj, rfl, by rw [Nat.succ_sub hj, pow_succ']; ring, huv⟩

private noncomputable def dicksonLift (d : ℕ) (f : F[X]) : F[X] :=
  ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * (X ^ 2 + 1) ^ i * X ^ (d - i)

private theorem dicksonLift_eval {d : ℕ} {f : F[X]} (hf : f.natDegree ≤ d) {z : F} (hz : z ≠ 0) :
    (dicksonLift d f).eval z = z ^ d * f.eval (z + z⁻¹) := by
  rw [dicksonLift, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi; simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
  rw [← show z * (z + z⁻¹) = z ^ 2 + 1 by field_simp, mul_pow,
    show z ^ d = z ^ i * z ^ (d - i) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]; ring

private theorem dicksonLift_eval_zero (d : ℕ) (f : F[X]) :
    (dicksonLift d f).eval 0 = f.coeff d := by
  rw [dicksonLift, eval_finsetSum, Finset.sum_eq_single d]
  · simp
  · intro i hi _; simp [zero_pow (by rw [Finset.mem_range] at hi; omega : d - i ≠ 0)]
  · exact fun hd ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd

private theorem dicksonLift_mul [IsAlgClosed F] {d₁ d₂ : ℕ} {f g : F[X]}
    (hf : f.natDegree ≤ d₁) (hg : g.natDegree ≤ d₂) :
    dicksonLift (d₁ + d₂) (f * g) = dicksonLift d₁ f * dicksonLift d₂ g :=
  eq_of_eval_ne_zero fun z hz ↦ by
    rw [eval_mul, dicksonLift_eval (natDegree_mul_le.trans (Nat.add_le_add hf hg)) hz,
      dicksonLift_eval hf hz, dicksonLift_eval hg hz, eval_mul, pow_add]; ring

private theorem dicksonLift_sub_pell [IsAlgClosed F] (P : F[X]) :
    dicksonLift P.natDegree (P + 2) - dicksonLift P.natDegree (P - 2) =
      C (4 : F) * X ^ P.natDegree :=
  eq_of_eval_ne_zero fun z hz ↦ by
    rw [eval_sub, dicksonLift_eval (by rw [← C_ofNat, natDegree_add_C]) hz,
      dicksonLift_eval (by rw [← C_ofNat, natDegree_sub_C]) hz]; simp; ring

private theorem dicksonLift_mul_pell_eq_sq [IsAlgClosed F] {P T : F[X]} (hP : 1 ≤ P.natDegree)
    (h : (P - 2) * (P + 2) = (X - 2) * (X + 2) * T ^ 2) :
    dicksonLift P.natDegree (P - 2) * dicksonLift P.natDegree (P + 2) =
      ((X - 1) * (X + 1) * dicksonLift T.natDegree T) ^ 2 := by
  set d := P.natDegree
  have hdegm : (P - 2).natDegree = d := by rw [← C_ofNat, natDegree_sub_C]
  have hdegp : (P + 2).natDegree = d := by rw [← C_ofNat, natDegree_add_C]
  have hPm : P - 2 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hPp : P + 2 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hT : T ≠ 0 := fun h0 ↦ mul_ne_zero hPm hPp (by rw [h, h0, zero_pow two_ne_zero, mul_zero])
  have hq : ((X - 2 : F[X]) * (X + 2)).natDegree = 2 := by compute_degree!
  have hTdeg : d + d = 2 + (T.natDegree + T.natDegree) := by
    have hdeg := congrArg natDegree h
    rw [natDegree_mul hPm hPp, hdegm, hdegp, natDegree_mul
      (ne_zero_of_natDegree_gt (n := 0) (by omega)) (pow_ne_zero 2 hT), hq, natDegree_pow] at hdeg
    omega
  have hL12 : dicksonLift 2 ((X - 2 : F[X]) * (X + 2)) = ((X - 1) * (X + 1)) ^ 2 :=
    eq_of_eval_ne_zero fun z hz ↦ by rw [dicksonLift_eval hq.le hz]; simp; field_simp; ring
  rw [← dicksonLift_mul hdegm.le hdegp.le, h, hTdeg, sq T,
    dicksonLift_mul hq.le natDegree_mul_le, dicksonLift_mul le_rfl le_rfl, hL12]; ring

private theorem exists_dicksonLift_sq_of_pell [IsAlgClosed F] (h2 : (2 : F) ≠ 0) {P T : F[X]}
    (hP : 1 ≤ P.natDegree) (hP2 : P.eval 2 = 2)
    (h : (P - 2) * (P + 2) = (X - 2) * (X + 2) * T ^ 2) :
    ∃ S₁ S₂ : F[X], dicksonLift P.natDegree (P - 2) = S₁ ^ 2 ∧
      dicksonLift P.natDegree (P + 2) = S₂ ^ 2 ∧ S₁.eval 1 = 0 ∧ S₂.eval 0 ≠ 0 := by
  set d := P.natDegree; set L₁ := dicksonLift d (P - 2); set L₂ := dicksonLift d (P + 2)
  set R := (X - 1) * (X + 1) * dicksonLift T.natDegree T
  have hprod : L₁ * L₂ = R ^ 2 := dicksonLift_mul_pell_eq_sq hP h
  have hL0 (c : F) : (dicksonLift d (P + C c)).eval 0 ≠ 0 := by
    rw [dicksonLift_eval_zero, coeff_add, coeff_C, ite_eq_right_iff.mpr (by omega), add_zero]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))
  have hL₁0 : L₁.eval 0 ≠ 0 := by simpa [L₁, sub_eq_add_neg, map_neg, C_ofNat] using hL0 (-2)
  have hL₂0 : L₂.eval 0 ≠ 0 := by simpa [L₂, C_ofNat] using hL0 2
  have hLne : L₁ * L₂ ≠ 0 := mul_ne_zero (fun h ↦ hL₁0 (by simp [h])) (fun h ↦ hL₂0 (by simp [h]))
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have heven (r : F) : Even (L₁.rootMultiplicity r) ∧ Even (L₂.rootMultiplicity r) := by
    have hm := congrArg (rootMultiplicity r) (by simpa [sq] using hprod)
    rw [rootMultiplicity_mul hLne, rootMultiplicity_mul (by rw [← sq, ← hprod]; exact hLne)] at hm
    by_cases hr : L₁.IsRoot r
    · have h2' : L₂.rootMultiplicity r = 0 := rootMultiplicity_eq_zero fun hr2 ↦ by
        have hsub := congrArg (eval r) (dicksonLift_sub_pell P)
        rw [eval_sub, hr2.eq_zero, hr.eq_zero, sub_self, eval_mul, eval_C, eval_pow, eval_X] at hsub
        exact hL₂0 (by simpa [eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hsub.symm).resolve_left h4)]
          using hr2.eq_zero)
      rw [h2', add_zero] at hm; exact ⟨⟨R.rootMultiplicity r, by omega⟩, h2' ▸ Even.zero⟩
    · have h1 : L₁.rootMultiplicity r = 0 := rootMultiplicity_eq_zero hr
      rw [h1, zero_add] at hm; exact ⟨h1 ▸ Even.zero, ⟨R.rootMultiplicity r, by omega⟩⟩
  obtain ⟨S₁, hS₁⟩ := exists_sq_of_even_rootMultiplicity fun r ↦ (heven r).left
  obtain ⟨S₂, hS₂⟩ := exists_sq_of_even_rootMultiplicity fun r ↦ (heven r).right
  refine ⟨S₁, S₂, hS₁, hS₂, ?_, fun h0 ↦ hL₂0 (by rw [hS₂, eval_pow, h0, zero_pow two_ne_zero])⟩
  have hev := congrArg (eval 1) hS₁
  rw [dicksonLift_eval (by rw [← C_ofNat, natDegree_sub_C]) one_ne_zero] at hev
  simpa [one_add_one_eq_two, hP2] using hev.symm

private theorem eq_dickson_of_dicksonLift_add_two_sq [IsAlgClosed F] {P : F[X]}
    (hsq : dicksonLift P.natDegree (P + 2) = (X ^ P.natDegree + 1) ^ 2) :
    P = dickson 1 (1 : F) P.natDegree := by
  set d := P.natDegree
  refine eq_of_infinite_eval_eq P (dickson 1 (1 : F) d) (Set.infinite_univ.mono fun x _ ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ 2 - C x * X + 1 : F[X])
    (by rw [show (X ^ 2 - C x * X + 1 : F[X]).degree = 2 by compute_degree!]; decide)
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [IsRoot, h0] at hz
  have hxz : z + z⁻¹ = x := by
    simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, eval_one] at hz
    field_simp; linear_combination hz
  have hev := congrArg (eval z) hsq
  rw [dicksonLift_eval (by rw [← C_ofNat, natDegree_add_C]) hz0] at hev
  simp only [eval_add, eval_ofNat, eval_pow, eval_X, eval_one] at hev
  rw [← hxz, dickson_one_one_eval_add_inv z z⁻¹ (mul_inv_cancel₀ hz0)]
  apply mul_left_cancel₀ (pow_ne_zero d hz0)
  linear_combination hev - (by rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow] : z ^ d * z⁻¹ ^ d = 1)

private theorem eq_dickson_of_eval_two_eq_two [IsAlgClosed F] (h2 : (2 : F) ≠ 0) {P T : F[X]}
    (hP : 1 ≤ P.natDegree) (hP2 : P.eval 2 = 2)
    (h : (P - 2) * (P + 2) = (X - 2) * (X + 2) * T ^ 2) :
    P = dickson 1 (1 : F) P.natDegree := by
  set d := P.natDegree
  obtain ⟨S₁, S₂, hS₁, hS₂, hS₁1, hS₂0⟩ := exists_dicksonLift_sq_of_pell h2 hP hP2 h
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  obtain ⟨u, v, j, hj, hsub, hadd, huv⟩ := exists_mul_X_pow_of_mul_eq_C_mul_X_pow h4
    (by linear_combination hS₂.symm - hS₁.symm + dicksonLift_sub_pell P :
      (S₂ - S₁) * (S₂ + S₁) = C (4 : F) * X ^ d)
  have hj0d : j = 0 ∨ j = d := by
    by_contra hmid; push Not at hmid
    have he1 : S₂.eval 0 - S₁.eval 0 = 0 := by simpa [hmid.left] using congrArg (eval 0) hsub
    have he2 : S₂.eval 0 + S₁.eval 0 = 0 := by
      simpa [show d - j ≠ 0 by omega] using congrArg (eval 0) hadd
    exact hS₂0 ((mul_eq_zero.mp (by linear_combination he1 + he2)).resolve_left h2)
  have huv_eq : u = v := (by simpa [hS₁1] using congrArg (eval 1) hsub : S₂.eval 1 = u).symm.trans
    (by simpa [hS₁1] using congrArg (eval 1) hadd)
  have h2S₂ : 2 * S₂ = C u * (X ^ d + 1) := by
    rcases hj0d with rfl | rfl <;> (
      simp only [pow_zero, mul_one, Nat.sub_zero, Nat.sub_self, ← huv_eq] at hsub hadd
      linear_combination hsub + hadd)
  refine eq_dickson_of_dicksonLift_add_two_sq (hS₂.trans (mul_left_cancel₀ (C_ne_zero.mpr h4) ?_))
  rw [show C (4 : F) * S₂ ^ 2 = (2 * S₂) ^ 2 by rw [mul_pow, C_ofNat]; norm_num,
    h2S₂, mul_pow, ← C_pow, show u ^ 2 = 4 by rw [sq, ← huv, huv_eq]]

private theorem eq_dickson_or_neg_dickson_of_isAlgClosed [IsAlgClosed F] (h2 : (2 : F) ≠ 0)
    {P T : F[X]} (h : (P - 2) * (P + 2) = (X - 2) * (X + 2) * T ^ 2) :
    P = dickson 1 (1 : F) P.natDegree ∨ P = -dickson 1 (1 : F) P.natDegree := by
  have hev2 : (P.eval 2 - 2) * (P.eval 2 + 2) = 0 := by simpa using congrArg (eval 2) h
  rcases eq_or_ne P.natDegree 0 with hd0 | hd0
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hd0
    rcases (by simpa using hev2 : c - 2 = 0 ∨ c + 2 = 0) with h1 | h1
    · exact Or.inl (by rw [sub_eq_zero.mp h1, natDegree_C, dickson_zero, C_ofNat]; norm_num)
    · exact Or.inr (by
        rw [eq_neg_of_add_eq_zero_left h1, natDegree_C, dickson_zero, map_neg, C_ofNat]; norm_num)
  · rcases mul_eq_zero.mp hev2 with hpos | hneg
    · exact Or.inl (eq_dickson_of_eval_two_eq_two h2 (Nat.one_le_iff_ne_zero.mpr hd0)
        (sub_eq_zero.mp hpos) h)
    · have hres := eq_dickson_of_eval_two_eq_two h2
        (by rw [natDegree_neg]; exact Nat.one_le_iff_ne_zero.mpr hd0)
        (by rw [eval_neg]; exact neg_eq_iff_add_eq_zero.mpr (by linear_combination hneg))
        (by linear_combination h : (-P - 2) * (-P + 2) = (X - 2) * (X + 2) * T ^ 2)
      rw [natDegree_neg] at hres; exact Or.inr (neg_eq_iff_eq_neg.mp hres)

/-- **Normalized polynomial Pell equation**: over any field with `2 ≠ 0`, every polynomial `P`
satisfying `(P - 2) * (P + 2) = (X - 2) * (X + 2) * T ^ 2` equals `±D_d(X, 1)` where
`d = deg P`. -/
theorem eq_dickson_or_neg_dickson_of_sub_two_mul_add_two_eq (h2 : (2 : F) ≠ 0) {P T : F[X]}
    (h : (P - 2) * (P + 2) = (X - 2) * (X + 2) * T ^ 2) :
    P = dickson 1 (1 : F) P.natDegree ∨ P = -dickson 1 (1 : F) P.natDegree := by
  let φ := algebraMap F (AlgebraicClosure F); have hφ : Function.Injective φ := φ.injective
  have hK := eq_dickson_or_neg_dickson_of_isAlgClosed
    (by simpa only [map_ofNat, map_zero] using hφ.ne h2)
    (by simpa [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow] using
      congrArg (Polynomial.map φ) h)
  rw [natDegree_map_eq_of_injective hφ] at hK
  exact hK.imp (fun hpos ↦ map_injective φ hφ (by simpa [map_dickson] using hpos))
    (fun hneg ↦ map_injective φ hφ (by simpa [map_dickson] using hneg))

private theorem pell_affine_normalize {Q S : F[X]} {α μ γ β : F} (hα : α ≠ 0) (hγ : γ ≠ 0)
    (h : (Q - C (μ + 2 * α)) * (Q - C (μ - 2 * α)) =
      (X - C (β + 2 * γ)) * (X - C (β - 2 * γ)) * S ^ 2) :
    ∃ P T : F[X], (P - 2) * (P + 2) = (X - 2) * (X + 2) * T ^ 2 ∧ P.natDegree = Q.natDegree ∧
      Q = (C α * X + C μ).comp (P.comp (C γ⁻¹ * (X - C β))) := by
  set M : F[X] := C γ * X + C β; set P : F[X] := C α⁻¹ * (Q.comp M - C μ)
  have hQM : Q.comp M = C α * P + C μ := by simp [P, ← mul_assoc, ← C_mul, hα]
  refine ⟨P, C (γ / α) * S.comp M, ?_, ?_, ?_⟩
  · have hc := congrArg (fun p ↦ p.comp M) h
    simp only [mul_comp, sub_comp, C_comp, X_comp, pow_comp] at hc
    have h1 : Q.comp M - C (μ + 2 * α) = C α * (P - 2) ∧
        Q.comp M - C (μ - 2 * α) = C α * (P + 2) := by
      rw [hQM]; constructor <;> (simp only [map_add, map_sub, map_mul, C_ofNat]; ring)
    have h2 : M - C (β + 2 * γ) = C γ * (X - 2) ∧ M - C (β - 2 * γ) = C γ * (X + 2) := by
      constructor <;> (simp only [M, map_add, map_sub, map_mul, C_ofNat]; ring)
    rw [h1.left, h1.right, h2.left, h2.right] at hc
    apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 2 hα))
    have hmul : C α ^ 2 * C (γ / α) ^ 2 = C γ ^ 2 := by
      rw [← C_pow, ← C_pow, ← C_mul, ← C_pow]; congr 1; field_simp [hα]
    rw [C_pow, mul_pow]; linear_combination hc - (X - 2) * (X + 2) * S.comp M ^ 2 * hmul
  · rw [natDegree_C_mul (inv_ne_zero hα), natDegree_sub_C, natDegree_comp,
      natDegree_add_C, natDegree_C_mul hγ, natDegree_X, mul_one]
  · have hMMinv : M.comp (C γ⁻¹ * (X - C β)) = X := by simp [M, ← mul_assoc, ← C_mul, hγ]
    conv_lhs => rw [← comp_X (p := Q), ← hMMinv, ← comp_assoc, hQM]
    simp only [add_comp, mul_comp, C_comp, X_comp]

private theorem eq_C_of_sq_eq_mul_sq {Q S : F[X]} {q ξ₁ ξ₂ : F} (hξ : ξ₁ ≠ ξ₂)
    (h : (Q - C q) * (Q - C q) = (X - C ξ₁) * (X - C ξ₂) * S ^ 2) : Q = C q := by
  classical
  have hS0 : S = 0 := by
    by_contra hSne
    have hXne : (X - C ξ₁) * (X - C ξ₂) ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    have hne := mul_ne_zero hXne (mul_ne_zero hSne hSne)
    have hm := congrArg (rootMultiplicity ξ₁) (by simpa [sq] using h)
    rw [rootMultiplicity_mul (by rw [h, sq]; exact hne), rootMultiplicity_mul hne,
      rootMultiplicity_mul hXne, rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C,
      rootMultiplicity_mul (mul_ne_zero hSne hSne), ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_right_iff.mpr fun he ↦ absurd he hξ] at hm; omega
  rw [hS0, zero_pow two_ne_zero, mul_zero] at h; exact sub_eq_zero.mp (mul_self_eq_zero.mp h)

/-- **The polynomial Pell equation** (Schinzel, Section 1.4, Lemma 4, extended to arbitrary fields
with `2 ≠ 0` by base change to `AlgebraicClosure F`). The hypothesis `q₁ ≠ q₂` is not needed:
when `q₁ = q₂`, the only solution is `Q = C q₁` with `S = 0`, for which the formula also holds. -/
theorem exists_eq_dickson_of_sub_C_mul_sub_C_eq (h2 : (2 : F) ≠ 0)
    {Q S : F[X]} {q₁ q₂ ξ₁ ξ₂ : F} (hξ : ξ₁ ≠ ξ₂)
    (h : (Q - C q₁) * (Q - C q₂) = (X - C ξ₁) * (X - C ξ₂) * S ^ 2) :
    ∃ ε : F, (ε = 1 ∨ ε = -1) ∧
      Q = (C (ε * (q₁ - q₂) / 4) * X + C ((q₁ + q₂) / 2)).comp
        ((dickson 1 (1 : F) Q.natDegree).comp
          (C (4 / (ξ₁ - ξ₂)) * (X - C ((ξ₁ + ξ₂) / 2)))) := by
  by_cases hq : q₁ = q₂
  · subst hq; refine ⟨1, Or.inl rfl, ?_⟩
    rw [eq_C_of_sq_eq_mul_sq hξ h, natDegree_C, dickson_zero]; simp; field_simp; ring
  · have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    have hid (x y : F) : (x + y) / 2 + 2 * ((x - y) / 4) = x ∧
        (x + y) / 2 - 2 * ((x - y) / 4) = y := by constructor <;> (field_simp; ring)
    obtain ⟨P, T, hPeq, hPdeg, hQ⟩ := pell_affine_normalize
      (div_ne_zero (sub_ne_zero.mpr hq) h4) (div_ne_zero (sub_ne_zero.mpr hξ) h4)
      (by rwa [(hid q₁ q₂).left, (hid q₁ q₂).right, (hid ξ₁ ξ₂).left, (hid ξ₁ ξ₂).right])
    rcases eq_dickson_or_neg_dickson_of_sub_two_mul_add_two_eq h2 hPeq with hpos | hneg
    · refine ⟨1, Or.inl rfl, ?_⟩; (conv_lhs => rw [hQ]); rw [hpos, hPdeg, inv_div, one_mul]
    · refine ⟨-1, Or.inr rfl, ?_⟩; (conv_lhs => rw [hQ]); rw [hneg, hPdeg, inv_div]
      simp only [add_comp, mul_comp, C_comp, X_comp, neg_comp, neg_one_mul, neg_div, map_neg]; ring

end Pell


/-! ### Sharpness and concrete checks -/

section Examples

/-- Rigidity at `n = 2`: `a = 2 ≠ ±1` and `d = -6 ≠ 0` solve `D_2(2 X, 1) - 6 = 4 D_2(X, 1)`. -/
example : (dickson 1 (1 : ℚ) 2).comp (C 2 * X + C 0) + C (-6) = C 4 * dickson 1 (1 : ℚ) 2 := by
  rw [dickson_two]; simp [sub_comp, pow_comp, C_ofNat]; ring

/-- Rigidity sharpness for `(n : F) ≠ 0`: over `ZMod 7`, `D_7(X + 1, 1) - 1 = D_7(X, 1)`. -/
example : (dickson 1 (1 : ZMod 7) 7).comp (C 1 * X + C 1) + C (-1) =
    C 1 * dickson 1 (1 : ZMod 7) 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩; rw [dickson_one_one_zmod_p 7]
  simp [pow_comp, add_pow_char]

/-- Rigidity sharpness for `a ≠ 0`: over `ℚ`, `D_3(0 * X + 1, 1) + 2 = 0 * D_3(X, 1)`. -/
example : (dickson 1 (1 : ℚ) 3).comp (C 0 * X + C 1) + C 2 = C 0 * dickson 1 (1 : ℚ) 3 := by
  rw [dickson_add_two, dickson_two, dickson_one]; simp [C_ofNat]; norm_num

/-- Pell sharpness for `2 ≠ 0`: over `ZMod 2`, `Q = X`, `S = 1` violate the Pell formula. -/
example : ((X : (ZMod 2)[X]) - C 0) * (X - C 1) = (X - C 0) * (X - C 1) * 1 ^ 2 ∧
    ¬ ∃ ε : ZMod 2, (ε = 1 ∨ ε = -1) ∧ (X : (ZMod 2)[X]) =
      (C (ε * (0 - 1) / 4) * X + C ((0 + 1) / 2)).comp ((dickson 1 (1 : ZMod 2)
        (X : (ZMod 2)[X]).natDegree).comp (C (4 / (0 - 1)) * (X - C ((0 + 1) / 2)))) :=
  ⟨by ring, fun ⟨_, _, hX⟩ ↦ by
    simp [show (4 : ZMod 2) = 0 by decide, show (2 : ZMod 2) = 0 by decide] at hX⟩

/-- Pell sharpness for `ξ₁ ≠ ξ₂`: over `ℚ`, `Q = X`, `S = 1` at `q₁ = q₂ = ξ₁ = ξ₂ = 0`. -/
example : ((X : ℚ[X]) - C 0) * (X - C 0) = (X - C 0) * (X - C 0) * 1 ^ 2 ∧
    ¬ ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧ (X : ℚ[X]) = (C (ε * (0 - 0) / 4) * X + C ((0 + 0) / 2)).comp
      ((dickson 1 (1 : ℚ) (X : ℚ[X]).natDegree).comp (C (4 / (0 - 0)) * (X - C ((0 + 0) / 2)))) :=
  ⟨by ring, fun ⟨_, _, hX⟩ ↦ by simp at hX⟩


end Examples

end TauCeti
