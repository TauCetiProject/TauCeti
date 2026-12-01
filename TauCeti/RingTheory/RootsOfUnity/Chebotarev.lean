/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# Chebotarev's theorem on roots of unity

This file proves Chebotarev's theorem on roots of unity: for a prime `p`, a primitive `p`-th root
of unity `ζ` in a characteristic-zero integral domain `K`, and injective maps `a, b : ι → ZMod p`
from a finite index type `ι`, the square minor `(ζ ^ (a i * b j).val)` has nonzero determinant
(`IsPrimitiveRoot.det_pow_mul_ne_zero`).

The proof follows P. E. Frenkel's one-variable polynomial argument. Setting
`f(X) = det (X ^ ((a i).val * (b j).val))` over `ℤ` and substituting `X = t + 1`, every minor of
`(choose (a i * b j) (r i))` vanishes unless `r` is a permutation of `Fin n`, so
`t ^ (n * (n - 1) / 2)` divides `f(t + 1)` over `ℤ` with leading coefficient
`V(a) * V(b) / ∏ k!`. If `f(ζ) = 0`, the `p`-th cyclotomic polynomial divides the quotient in
`ℤ[X]`; evaluating at `1` shows `p` divides `V(a) * V(b)`, contradicting distinctness of `a` and
`b` modulo `p`.

## Main results

* `IsPrimitiveRoot.det_pow_mul_ne_zero`: Chebotarev's theorem on roots of unity over any
  characteristic-zero integral domain.

## References

* N. G. Chebotarev (1926), as proved in P. E. Frenkel, *Simple proof of Chebotarev's theorem on
  roots of unity*, arXiv:math/0312398.
-/

public section

open Finset Function Polynomial
open scoped Matrix

private lemma sum_range_sub_add_one (n : ℕ) :
    ∑ k ∈ Finset.range n, (n - (k + 1)) = n * (n - 1) / 2 := by
  calc
    ∑ k ∈ Finset.range n, (n - (k + 1))
        = ∑ k ∈ Finset.range n, (n - 1 - k) :=
      Finset.sum_congr rfl fun k _ => by omega
    _ = ∑ k ∈ Finset.range n, k := by
      rw [Finset.sum_range_reflect (fun k => k) n]
    _ = n * (n - 1) / 2 := Finset.sum_range_id n

private lemma sum_filter_gt_le_sum {n : ℕ} (r : Fin n → ℕ) :
    ∑ k ∈ Finset.range n, (Finset.univ.filter fun i : Fin n => k < r i).card ≤
      ∑ i : Fin n, r i := by
  calc
    ∑ k ∈ Finset.range n, (Finset.univ.filter fun i : Fin n => k < r i).card
        = ∑ k ∈ Finset.range n, ∑ i : Fin n, (if k < r i then 1 else 0) :=
      Finset.sum_congr rfl fun k _ => by rw [Finset.card_filter]
    _ = ∑ i : Fin n, ∑ k ∈ Finset.range n, (if k < r i then 1 else 0) := Finset.sum_comm
    _ = ∑ i : Fin n, min (r i) n := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.card_filter]
      simp_rw [← Finset.mem_range (n := r i), Finset.filter_mem_eq_inter,
        Finset.range_inter_range, Finset.card_range, min_comm]
    _ ≤ ∑ i : Fin n, r i := Finset.sum_le_sum fun i _ => min_le_left _ _

private lemma injective_of_card_filter_lt_eq {n : ℕ} (r : Fin n → ℕ)
    (hle : ∀ k : ℕ, (Finset.univ.filter fun i : Fin n => r i < k).card ≤ k)
    (hfilt : ∀ k ∈ Finset.range n,
      (Finset.univ.filter fun i : Fin n => r i < k + 1).card = k + 1) :
    (∀ i, r i < n) ∧ Function.Injective r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  · have hlt : ∀ i, r i < n := fun i => by
      have htop : (Finset.univ.filter fun i : Fin n => r i < n).card = n := by
        have h' := hfilt (n - 1) (Finset.mem_range.2 (Nat.sub_lt hn zero_lt_one))
        have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
        simpa [hsub] using h'
      have heq := Finset.eq_univ_of_card (Finset.univ.filter fun i : Fin n => r i < n)
        (by simpa using htop)
      have hi : i ∈ Finset.univ.filter fun i : Fin n => r i < n := heq.symm ▸ Finset.mem_univ i
      exact (Finset.mem_filter.1 hi).2
    have hsurj : Finset.range n ⊆ Finset.univ.image r := fun k hk => by
      have hcard_succ := hfilt k hk
      have hcard_lt := hle k
      have hsub : (Finset.univ.filter fun i : Fin n => r i < k) ⊂
          Finset.univ.filter fun i : Fin n => r i < k + 1 :=
        Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _,
          lt_trans (Finset.mem_filter.1 hx).2 (Nat.lt_succ_self k)⟩,
          fun heq => by have := congrArg Finset.card heq; omega⟩
      obtain ⟨i, hi1, hi2⟩ := Finset.exists_of_ssubset hsub
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi1 hi2
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, by omega⟩
    have hcard_img : (Finset.univ.image r).card = (Finset.univ : Finset (Fin n)).card :=
      le_antisymm Finset.card_image_le (by simpa using Finset.card_le_card hsurj)
    exact ⟨hlt, fun _ _ h => Finset.card_image_iff.1 hcard_img
      (Finset.mem_coe.2 (Finset.mem_univ _)) (Finset.mem_coe.2 (Finset.mem_univ _)) h⟩

private lemma exists_card_filter_lt_of_sum_le {n : ℕ} (r : Fin n → ℕ)
    (hsum : ∑ i, r i ≤ n * (n - 1) / 2)
    (hnot : ¬ ((∀ i, r i < n) ∧ Function.Injective r)) :
    ∃ k : ℕ, k < (Finset.univ.filter fun i => r i < k).card := by
  by_contra! hle
  have hge : ∀ k ∈ Finset.range n,
      n - (k + 1) ≤ (Finset.univ.filter fun i : Fin n => k < r i).card := fun k _ => by
    have hc := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not (fun i => k < r i)
    simp only [not_lt, ← Nat.lt_add_one_iff, Finset.card_fin] at hc
    have hk' := hle (k + 1)
    omega
  have heq_sum : ∑ k ∈ Finset.range n, (n - (k + 1)) =
      ∑ k ∈ Finset.range n, (Finset.univ.filter fun i : Fin n => k < r i).card := by
    refine le_antisymm (Finset.sum_le_sum hge) ?_
    calc
      ∑ k ∈ Finset.range n, (Finset.univ.filter fun i : Fin n => k < r i).card
          ≤ ∑ i : Fin n, r i := sum_filter_gt_le_sum r
      _ ≤ n * (n - 1) / 2 := hsum
      _ = ∑ k ∈ Finset.range n, (n - (k + 1)) := (sum_range_sub_add_one n).symm
  have hfilt : ∀ k ∈ Finset.range n,
      (Finset.univ.filter fun i : Fin n => r i < k + 1).card = k + 1 := fun k hk => by
    have h1 := ((Finset.sum_eq_sum_iff_of_le hge).mp heq_sum k hk).symm
    have hc := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not (fun i => k < r i)
    simp only [not_lt, ← Nat.lt_add_one_iff, Finset.card_fin] at hc
    rw [Finset.mem_range] at hk
    omega
  exact hnot (injective_of_card_filter_lt_eq r hle hfilt)

private noncomputable def choosePoly (b r : ℕ) : ℚ[X] :=
  ((r.factorial : ℚ)⁻¹) • (descPochhammer ℚ r).comp (C (b : ℚ) * X)

private lemma natDegree_choosePoly_le (b r : ℕ) : (choosePoly b r).natDegree ≤ r :=
  (Polynomial.natDegree_smul_le _ _).trans
    ((Polynomial.natDegree_comp_C_mul_X_le _ _).trans (by rw [descPochhammer_natDegree]))

private lemma eval_choosePoly (a b r : ℕ) :
    (choosePoly b r).eval (a : ℚ) = ((a * b).choose r : ℚ) := by
  simp only [choosePoly, Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul]
  rw [← Nat.cast_mul, mul_comm b a, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul]

private lemma choosePoly_coeff (b r : ℕ) :
    (choosePoly b r).coeff r = (r.factorial : ℚ)⁻¹ * (b : ℚ) ^ r := by
  simp only [choosePoly, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    Polynomial.comp_C_mul_X_coeff]
  have hlc : (descPochhammer ℚ r).coeff r = 1 := by
    simpa [descPochhammer_natDegree] using (monic_descPochhammer (R := ℚ) r).coeff_natDegree
  rw [hlc, one_mul]

private lemma det_choose_eq_zero_of_sum_le {n : ℕ} (α β r : Fin n → ℕ)
    (hsum : ∑ i, r i ≤ n * (n - 1) / 2)
    (hnot : ¬ ((∀ i, r i < n) ∧ Function.Injective r)) :
    (Matrix.of fun i j => ((α j * β i).choose (r i) : ℚ)).det = 0 := by
  obtain ⟨k, hk⟩ := exists_card_filter_lt_of_sum_le r hsum hnot
  let Q : Fin n → ℚ[X] := fun i => choosePoly (β i) (r i)
  have hkQ : k < (Finset.univ.filter fun i => (Q i).natDegree < k).card :=
    lt_of_lt_of_le hk (Finset.card_le_card fun i hi => Finset.mem_filter.2
      ⟨Finset.mem_univ _, lt_of_le_of_lt (natDegree_choosePoly_le _ _) (Finset.mem_filter.1 hi).2⟩)
  have hmat : (Matrix.of fun i j => ((α j * β i).choose (r i) : ℚ)) =
      Matrix.of fun i j => (Q i).eval (α j : ℚ) := by
    ext i j; exact (eval_choosePoly (α j) (β i) (r i)).symm
  rw [hmat]
  exact Matrix.det_of_eval_eq_zero_of_natDegree_lt (fun j => (α j : ℚ)) Q hkQ

private lemma det_choose_perm {n : ℕ} (α β : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    (Matrix.of fun i j => ((α j * β i).choose (σ i : ℕ) : ℚ)).det =
      (Equiv.Perm.sign σ : ℚ) * (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) *
        (∏ i : Fin n, (β i : ℚ) ^ (σ i : ℕ)) *
          (Matrix.vandermonde fun j => (α j : ℚ)).det := by
  let p : Fin n → ℚ[X] := fun d => choosePoly (β (σ.symm d)) (d : ℕ)
  have hdeg : ∀ d : Fin n, (p d).natDegree ≤ (d : ℕ) :=
    fun d => natDegree_choosePoly_le _ _
  have hfactor :
      ((Matrix.of fun i j => ((α j * β i).choose (σ i : ℕ) : ℚ)).submatrix σ.symm id)ᵀ =
        (Matrix.vandermonde fun j => (α j : ℚ)) *
          (Matrix.of fun k d : Fin n => (p d).coeff k) := by
    rw [← Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials _ p hdeg]
    ext j d
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.of_apply, p]
    rw [Equiv.apply_symm_apply, eval_choosePoly]
  have htri : (Matrix.of fun k d : Fin n => (p d).coeff k).det =
      (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) * ∏ i : Fin n, (β i : ℚ) ^ (σ i : ℕ) := by
    rw [Matrix.det_of_isUpperTriangular (Matrix.matrixOfPolynomials_isUpperTriangular p hdeg)]
    have hdiag : ∀ d : Fin n, (Matrix.of fun k d : Fin n => (p d).coeff k) d d =
        ((d : ℕ).factorial : ℚ)⁻¹ * (β (σ.symm d) : ℚ) ^ (d : ℕ) := fun d => by
      simp only [Matrix.of_apply, p, choosePoly_coeff]
    rw [Finset.prod_congr rfl fun d _ => hdiag d, Finset.prod_mul_distrib]
    congr 1
    rw [← Equiv.prod_comp σ.symm fun i => (β i : ℚ) ^ (σ i : ℕ)]
    simp
  have hdet := congrArg Matrix.det hfactor
  rw [Matrix.det_transpose, Matrix.det_permute, Matrix.det_mul, htri, Equiv.Perm.sign_symm] at hdet
  have hsign2 : ((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  calc
    (Matrix.of fun i j => ((α j * β i).choose (σ i : ℕ) : ℚ)).det
        = ((Equiv.Perm.sign σ : ℤ) : ℚ) *
            (((Equiv.Perm.sign σ : ℤ) : ℚ) *
              (Matrix.of fun i j => ((α j * β i).choose (σ i : ℕ) : ℚ)).det) := by
      rw [← mul_assoc, hsign2, one_mul]
    _ = _ := by rw [hdet]; ring

private lemma det_X_add_one_pow_coeff_eq {n : ℕ} (α β : Fin n → ℕ) (M : ℕ)
    (hM : ∀ i j, α j * β i ≤ M) (m : ℕ) :
    (Matrix.of fun i j => (X + 1 : ℚ[X]) ^ (α j * β i)).det.coeff m =
      ∑ r ∈ (Fintype.piFinset (fun _ : Fin n => Finset.range (M + 1))).filter
        (fun r => ∑ i, r i = m),
        (Matrix.of fun i j => ((α j * β i).choose (r i) : ℚ)).det := by
  have hrow : ∀ i j, (X + 1 : ℚ[X]) ^ (α j * β i) =
      ∑ r ∈ Finset.range (M + 1), C (((α j * β i).choose r : ℕ) : ℚ) * X ^ r := by
    intro i j
    rw [add_pow]
    simp only [one_pow, mul_one, C_eq_natCast]
    rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hM i j)))]
    · refine Finset.sum_congr rfl fun r _ => by ring
    · intro r _ hr
      rw [Finset.mem_range, not_lt] at hr
      simp [Nat.choose_eq_zero_of_lt hr]
  have hmat : (Matrix.of fun i j => (X + 1 : ℚ[X]) ^ (α j * β i)) =
      Matrix.of fun i j => ∑ r ∈ Finset.range (M + 1),
        C (((α j * β i).choose r : ℕ) : ℚ) * X ^ r :=
    Matrix.ext fun i j => hrow i j
  have hf_expand : (Matrix.of fun i j => (X + 1 : ℚ[X]) ^ (α j * β i)).det =
      ∑ r ∈ Fintype.piFinset (fun _ : Fin n => Finset.range (M + 1)),
        C ((Matrix.of fun i j => ((α j * β i).choose (r i) : ℚ)).det) * X ^ (∑ i, r i) := by
    rw [hmat, Matrix.det_of_sum_rows]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcol : (Matrix.of fun i j => C (((α j * β i).choose (r i) : ℕ) : ℚ) * X ^ r i) =
        Matrix.of fun i j => (X ^ r i : ℚ[X]) *
          ((C : ℚ →+* ℚ[X]).mapMatrix
            (Matrix.of fun i j => ((α j * β i).choose (r i) : ℚ))) i j := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      rw [mul_comm]
    rw [hcol, Matrix.det_mul_column, Finset.prod_pow_eq_pow_sum, mul_comm, ← RingHom.map_det]
  rw [hf_expand, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun r _ => by simp [eq_comm]

private lemma exists_perm_of_lt_of_injective {n : ℕ} {r : Fin n → ℕ}
    (hlt : ∀ i, r i < n) (hinj : Function.Injective r) :
    ∃ σ : Equiv.Perm (Fin n), (fun i => (σ i : ℕ)) = r := by
  have hbij : Function.Bijective (fun i : Fin n => (⟨r i, hlt i⟩ : Fin n)) :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun i j h => hinj (congrArg Fin.val h), rfl⟩
  exact ⟨Equiv.ofBijective _ hbij, funext fun i => by simp [Equiv.ofBijective_apply]⟩

private lemma sum_perm_val {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, (σ i : ℕ) = n * (n - 1) / 2 := by
  rw [Equiv.sum_comp σ (fun k : Fin n => (k : ℕ)), ← Finset.sum_range_id n,
    ← Fin.sum_univ_eq_sum_range]

private lemma nat_le_mul_pred_div_two_add_one (n : ℕ) : n ≤ n * (n - 1) / 2 + 1 := by
  rcases n with _ | _ | k
  · omega
  · omega
  · have h2 : (k + 1) * 2 ≤ (k + 2) * (k + 1) := by
      rw [mul_comm (k + 2)]
      exact Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ k + 2)
    have h3 : k + 1 ≤ (k + 2) * (k + 1) / 2 := (Nat.le_div_iff_mul_le zero_lt_two).2 h2
    simpa [Nat.add_sub_cancel] using Nat.succ_le_succ h3

private lemma sum_det_choose_eq_perm_sum {n : ℕ} (α β : Fin n → ℕ) (M : ℕ)
    (hn_le : n ≤ M + 1) :
    ∑ r ∈ (Fintype.piFinset (fun _ : Fin n => Finset.range (M + 1))).filter
      (fun r => ∑ i, r i = n * (n - 1) / 2),
      (Matrix.of fun i j => ((α j * β i).choose (r i) : ℚ)).det =
    ∑ σ : Equiv.Perm (Fin n),
      (Matrix.of fun i j => ((α j * β i).choose (σ i : ℕ) : ℚ)).det := by
  set K := n * (n - 1) / 2
  have hterm : ∀ r ∈ (Fintype.piFinset (fun _ : Fin n => Finset.range (M + 1))).filter
      (fun r => ∑ i, r i = K),
      (¬ ∃ σ : Equiv.Perm (Fin n), (fun i => (σ i : ℕ)) = r) →
        (Matrix.of fun i j => ((α j * β i).choose (r i) : ℚ)).det = 0 := by
    intro r hr hnot
    refine det_choose_eq_zero_of_sum_le α β r (Finset.mem_filter.1 hr).2.le ?_
    rintro ⟨hlt, hinj⟩
    exact hnot (exists_perm_of_lt_of_injective hlt hinj)
  rw [← Finset.sum_filter_of_ne (p := fun r =>
      ∃ σ : Equiv.Perm (Fin n), (fun i => (σ i : ℕ)) = r)
    (fun r hr hne => by_contra fun hnot => hne (hterm r hr hnot))]
  refine (Finset.sum_bij (fun σ _ => fun i => (σ i : ℕ)) ?_
    (fun σ₁ _ σ₂ _ h => Equiv.ext fun i => Fin.ext (congrFun h i))
    (fun r hr => ⟨(Finset.mem_filter.1 hr).2.choose, Finset.mem_univ _,
      (Finset.mem_filter.1 hr).2.choose_spec⟩)
    (fun _ _ => rfl)).symm
  · intro σ _
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, ?_⟩,
      ⟨σ, rfl⟩⟩
    · exact Finset.mem_range.2 ((σ i).isLt.trans_le hn_le)
    · exact sum_perm_val σ

private lemma sum_det_choose_perm_eq_vandermonde {n : ℕ} (α β : Fin n → ℕ) :
    ∑ σ : Equiv.Perm (Fin n),
        (Matrix.of fun i j => ((α j * β i).choose (σ i : ℕ) : ℚ)).det =
      (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) *
        (Matrix.vandermonde fun i => (β i : ℚ)).det *
          (Matrix.vandermonde fun j => (α j : ℚ)).det := by
  simp_rw [det_choose_perm]
  rw [← Finset.sum_mul]
  simp_rw [mul_assoc]
  have hvanβ : (Matrix.vandermonde fun i => (β i : ℚ)).det =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℚ) *
        ∏ i : Fin n, (β i : ℚ) ^ (σ i : ℕ) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  have hsum_comm : (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℚ) *
      ((∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) * ∏ i : Fin n, (β i : ℚ) ^ (σ i : ℕ))) =
      (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) *
        (Matrix.vandermonde fun i => (β i : ℚ)).det := by
    rw [hvanβ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hsum_comm]
  ring

private lemma det_X_add_one_pow_coeff {n : ℕ} (α β : Fin n → ℕ) :
    let f : ℚ[X] := (Matrix.of fun i j => (X + 1 : ℚ[X]) ^ (α j * β i)).det
    (∀ m < n * (n - 1) / 2, f.coeff m = 0) ∧
      f.coeff (n * (n - 1) / 2) = (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) *
        (Matrix.vandermonde fun i => (β i : ℚ)).det *
          (Matrix.vandermonde fun j => (α j : ℚ)).det := by
  intro f
  set K := n * (n - 1) / 2
  set M := max K (Finset.univ.sup fun p : Fin n × Fin n => α p.2 * β p.1)
  have hM : ∀ i j, α j * β i ≤ M := fun i j =>
    (Finset.le_sup (f := fun p : Fin n × Fin n => α p.2 * β p.1)
      (Finset.mem_univ (i, j))).trans (le_max_right _ _)
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [det_X_add_one_pow_coeff_eq α β M hM m]
    refine Finset.sum_eq_zero fun r hr => ?_
    refine det_choose_eq_zero_of_sum_le α β r ((Finset.mem_filter.1 hr).2.le.trans hm.le) ?_
    rintro ⟨hlt, hinj⟩
    obtain ⟨σ, hσ⟩ := exists_perm_of_lt_of_injective hlt hinj
    have hsum_r : ∑ i : Fin n, r i = K := by
      rw [← hσ, sum_perm_val σ]
    rw [← (Finset.mem_filter.1 hr).2, hsum_r] at hm
    exact hm.false
  · have hn_le : n ≤ M + 1 :=
      (nat_le_mul_pred_div_two_add_one n).trans (Nat.succ_le_succ (le_max_left _ _))
    rw [det_X_add_one_pow_coeff_eq α β M hM K, sum_det_choose_eq_perm_sum α β M hn_le,
      sum_det_choose_perm_eq_vandermonde]

private lemma map_det_comp_X_add_one {n : ℕ} (α β : Fin n → ℕ) :
    ((Matrix.of fun i j => (X : ℤ[X]) ^ (α j * β i)).det.comp (X + 1)).map
        (Int.castRingHom ℚ) =
      (Matrix.of fun i j => (X + 1 : ℚ[X]) ^ (α j * β i)).det := by
  have halg : Int.castRingHom ℚ = algebraMap ℤ ℚ := RingHom.ext fun x => by simp
  rw [halg, ← Polynomial.aeval_X_left_eq_map (S := ℚ), Polynomial.aeval_comp]
  simp only [map_add, aeval_X, map_one, AlgHom.map_det]
  congr 1; refine Matrix.ext fun i j => ?_
  simp [AlgHom.mapMatrix_apply]

private lemma dvd_coeff_X_add_one_of_det_eq_zero {K : Type*} [Field K] [CharZero K]
    {p n : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) (α β : Fin n → ℕ)
    (hzero : aeval ζ (Matrix.of fun i j => (X : ℤ[X]) ^ (α j * β i)).det = 0) :
    let f : ℤ[X] := (Matrix.of fun i j => (X : ℤ[X]) ^ (α j * β i)).det
    (p : ℤ) ∣ (f.comp (X + 1)).coeff (n * (n - 1) / 2) := by
  intro f
  have : Fact p.Prime := ⟨hp⟩
  let f₁ : ℤ[X] := f.comp (X + 1)
  have hf₁_van : ∀ m < n * (n - 1) / 2, f₁.coeff m = 0 := fun m hm => by
    have := (det_X_add_one_pow_coeff α β).1 m hm
    rw [← map_det_comp_X_add_one α β, Polynomial.coeff_map] at this
    exact Int.cast_eq_zero.1 this
  obtain ⟨h, hf₁_eq⟩ := Polynomial.X_pow_dvd_iff.mpr hf₁_van
  let q : ℤ[X] := h.comp (X - 1)
  have hf_eq : f = (X - 1) ^ (n * (n - 1) / 2) * q := by
    have hcomp : f = f₁.comp (X - 1) := by simp [f₁, Polynomial.comp_assoc]
    rw [hcomp, hf₁_eq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hζ_ne : ζ ≠ 1 := fun h1 => hp.ne_one (by simpa [h1] using hζ.eq_orderOf)
  have hq_root : aeval ζ q = 0 := by
    have hzero' : aeval ζ f = 0 := hzero
    rw [hf_eq, map_mul, map_pow, map_sub, aeval_X, map_one] at hzero'
    exact (mul_eq_zero.1 hzero').resolve_left (pow_ne_zero _ (sub_ne_zero.2 hζ_ne))
  have hdvd : Polynomial.cyclotomic p ℤ ∣ q := by
    rw [Polynomial.cyclotomic_eq_minpoly hζ hp.pos]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.pos) hq_root
  have hq1_eq : q.eval 1 = f₁.coeff (n * (n - 1) / 2) := by
    simp only [q, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      sub_self]
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_X_pow_mul h (n * (n - 1) / 2) 0,
      zero_add, ← hf₁_eq]
  obtain ⟨r, hr⟩ := hdvd
  exact ⟨r.eval 1, by rw [← hq1_eq, hr, Polynomial.eval_mul, Polynomial.eval_one_cyclotomic_prime]⟩

private lemma map_det_vandermonde {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (v : Fin n → R) :
    φ (Matrix.vandermonde v).det = (Matrix.vandermonde fun i => φ (v i)).det := by
  rw [RingHom.map_det, Matrix.vandermonde_eq_projVandermonde, ← Matrix.projVandermonde_map]
  simp [Matrix.vandermonde_eq_projVandermonde, Pi.one_def]

private lemma dvd_vandermonde_of_det_pow_mul_eq_zero {K : Type*} [Field K] [CharZero K]
    {p n : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) (α β : Fin n → ℕ)
    (hzero : aeval ζ (Matrix.of fun i j => (X : ℤ[X]) ^ (α j * β i)).det = 0) :
    (p : ℤ) ∣ (Matrix.vandermonde fun i => (β i : ℤ)).det *
      (Matrix.vandermonde fun j => (α j : ℤ)).det := by
  let f : ℤ[X] := (Matrix.of fun i j => (X : ℤ[X]) ^ (α j * β i)).det
  let f₁ : ℤ[X] := f.comp (X + 1)
  have hp_dvd_f₁ : (p : ℤ) ∣ f₁.coeff (n * (n - 1) / 2) :=
    dvd_coeff_X_add_one_of_det_eq_zero hp hζ α β hzero
  have hprod_eq : ((f₁.coeff (n * (n - 1) / 2) : ℤ) : ℚ) *
      (∏ d : Fin n, ((d : ℕ).factorial : ℚ)) =
      (Matrix.vandermonde fun i => (β i : ℚ)).det *
        (Matrix.vandermonde fun j => (α j : ℚ)).det := by
    have hcoeff' : (f₁.coeff (n * (n - 1) / 2) : ℚ) = (Matrix.of (fun i j =>
        (X + 1 : ℚ[X]) ^ (α j * β i))).det.coeff (n * (n - 1) / 2) := by
      rw [← map_det_comp_X_add_one α β, Polynomial.coeff_map, eq_intCast]
    rw [hcoeff', (det_X_add_one_pow_coeff α β).2]
    calc
      (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) * (Matrix.vandermonde fun i => (β i : ℚ)).det *
          (Matrix.vandermonde fun j => (α j : ℚ)).det * (∏ d : Fin n, ((d : ℕ).factorial : ℚ))
          = (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹ * ((d : ℕ).factorial : ℚ)) *
              ((Matrix.vandermonde fun i => (β i : ℚ)).det *
                (Matrix.vandermonde fun j => (α j : ℚ)).det) := by
        rw [Finset.prod_mul_distrib]; ring
      _ = _ := by
        have hinv : ∀ d : Fin n,
            ((d : ℕ).factorial : ℚ)⁻¹ * ((d : ℕ).factorial : ℚ) = 1 := fun d =>
          inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℚ).2 (Nat.factorial_ne_zero _))
        rw [Finset.prod_congr rfl fun d _ => hinv d, Finset.prod_const_one, one_mul]
  have hprod_int : f₁.coeff (n * (n - 1) / 2) * (∏ d : Fin n, ((d : ℕ).factorial : ℤ)) =
      (Matrix.vandermonde fun i => (β i : ℤ)).det *
        (Matrix.vandermonde fun j => (α j : ℤ)).det := by
    have hvan : ∀ γ : Fin n → ℕ,
        ((Matrix.vandermonde fun i => (γ i : ℤ)).det : ℚ) =
          (Matrix.vandermonde fun i => (γ i : ℚ)).det := fun γ => by
      simpa [eq_intCast] using map_det_vandermonde (Int.castRingHom ℚ) fun i => (γ i : ℤ)
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_mul, Int.cast_prod, Int.cast_natCast, hvan]
    exact hprod_eq
  rw [← hprod_int]
  exact dvd_mul_of_dvd_left hp_dvd_f₁ _

private lemma det_pow_mul_ne_zero_of_field {K : Type*} [Field K] [CharZero K]
    {p n : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {a b : Fin n → ZMod p} (ha : Function.Injective a) (hb : Function.Injective b) :
    (Matrix.of fun i j => ζ ^ (a i * b j).val).det ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let α : Fin n → ℕ := fun j => (b j).val
  let β : Fin n → ℕ := fun i => (a i).val
  have hf_eval : aeval ζ (Matrix.of fun i j => (X : ℤ[X]) ^ (α j * β i)).det =
      (Matrix.of fun i j => ζ ^ (a i * b j).val).det := by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_pow, aeval_X]
    rw [mul_comm (α j) (β i), ← Nat.mod_add_div (β i * α j) p, pow_add, pow_mul, hζ.pow_eq_one,
      one_pow, mul_one, ← ZMod.val_mul]
  intro hzero
  rw [← hf_eval] at hzero
  have hp_dvd := dvd_vandermonde_of_det_pow_mul_eq_zero hp hζ α β hzero
  have hndvd : ∀ {γ : Fin n → ZMod p}, Function.Injective γ →
      ¬ (p : ℤ) ∣ (Matrix.vandermonde fun i => ((γ i).val : ℤ)).det := by
    intro γ hγ hdvd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod p)),
      map_det_vandermonde] at hdvd
    have hγ' : (fun i => (Int.castRingHom (ZMod p)) ((γ i).val : ℤ)) = γ :=
      funext fun i => by simp
    exact Matrix.det_vandermonde_ne_zero_iff.2 hγ (hγ' ▸ hdvd)
  rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd hp_dvd with h1 | h2
  · exact hndvd ha h1
  · exact hndvd hb h2

/-- **Chebotarev's theorem on roots of unity.** Let `p` be a prime, let `ζ` be a primitive
`p`-th root of unity in a characteristic-zero integral domain `K`, and let `a, b : ι → ZMod p`
be injective maps from a finite index type `ι`. Then the minor `(ζ ^ (a i * b j).val)` has
nonzero determinant. Proved via P. E. Frenkel's one-variable polynomial method
(`arXiv:math/0312398`). -/
theorem IsPrimitiveRoot.det_pow_mul_ne_zero {K ι : Type*} [CommRing K] [IsDomain K] [CharZero K]
    [Fintype ι] [DecidableEq ι] {p : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {a b : ι → ZMod p} (ha : Function.Injective a) (hb : Function.Injective b) :
    (Matrix.of fun i j => ζ ^ (a i * b j).val).det ≠ 0 := by
  let e := Fintype.equivFin ι
  rw [← Matrix.det_reindex_self e]
  let a' : Fin (Fintype.card ι) → ZMod p := a ∘ e.symm
  let b' : Fin (Fintype.card ι) → ZMod p := b ∘ e.symm
  have hreidx : Matrix.reindex e e (Matrix.of fun i j => ζ ^ (a i * b j).val) =
      Matrix.of fun i j => ζ ^ (a' i * b' j).val := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, a', b']
  rw [hreidx]
  let φ : K →+* FractionRing K := algebraMap K (FractionRing K)
  have hφ : Function.Injective φ := IsFractionRing.injective K (FractionRing K)
  have hζ' : IsPrimitiveRoot (φ ζ) p := hζ.map_of_injective hφ
  have hdet := det_pow_mul_ne_zero_of_field hp hζ' (ha.comp e.symm.injective)
    (hb.comp e.symm.injective)
  intro hzero
  apply hdet
  have hmap : (Matrix.of fun i j => φ ζ ^ (a' i * b' j).val) =
      (Matrix.of fun i j => ζ ^ (a' i * b' j).val).map φ := by
    ext i j; simp
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hzero, map_zero]
