/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Multiset.CountLE
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.RingTheory.Polynomial.Cyclotomic.Specialization

/-!
# Chebotarev's theorem on roots of unity

This file proves Chebotarev's theorem on roots of unity: for a prime `p`, a primitive `p`-th root
of unity `ζ` in a characteristic-zero integral domain `K`, and injective maps `a, b : ι → ZMod p`
from a finite index type `ι`, the square minor `(ζ ^ (a i * b j).val)` has nonzero determinant
(`IsPrimitiveRoot.det_pow_mul_ne_zero`).

The proof follows P. E. Frenkel's one-variable polynomial argument. Setting
`f(X) = det (X ^ ((b j).val * (a i).val))` over `ℤ` and substituting `X = t + 1`, the determinant
`det (choose ((b j).val * (a i).val) (r i))` vanishes for every `r : Fin n → ℕ` with
`∑ i, r i ≤ n * (n - 1) / 2` unless `r` is a permutation of `Fin n`, so `t ^ (n * (n - 1) / 2)`
divides `f(t + 1)` over `ℤ`, and the coefficient of `t ^ (n * (n - 1) / 2)` (the constant term of
the quotient `f(t + 1) / t ^ (n * (n - 1) / 2)`) is `V(a) * V(b) / ∏ k!`. If `f(ζ) = 0`, the
`p`-th cyclotomic polynomial divides the quotient `f(X) / (X - 1) ^ (n * (n - 1) / 2)` in `ℤ[X]`;
evaluating at `1` shows `p` divides `V(a) * V(b)`, contradicting distinctness of `a` and `b`
modulo `p`.

## Main results

* `IsPrimitiveRoot.det_pow_mul_ne_zero`: Chebotarev's theorem on roots of unity over any
  characteristic-zero integral domain.

## References

* N. G. Chebotarev (1926), as proved in P. E. Frenkel, *Simple proof of Chebotarev's theorem on
  roots of unity*, arXiv:math/0312398.
-/

public section

open Finset Polynomial
open scoped Matrix

private abbrev binomMat {n : ℕ} (α β r : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => ((α j * β i).choose (r i) : ℚ)

private noncomputable abbrev shiftPowMat {n : ℕ} (α β : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ[X] :=
  Matrix.of fun i j => (X + 1 : ℚ[X]) ^ (α j * β i)

private lemma det_choose_eq_zero_of_sum_le {n : ℕ} (α β r : Fin n → ℕ)
    (hsum : ∑ i, r i ≤ n * (n - 1) / 2)
    (hnot : ¬ ∃ σ : Equiv.Perm (Fin n), (fun i => (σ i : ℕ)) = r) :
    (binomMat α β r).det = 0 := by
  obtain ⟨k, hk⟩ := TauCeti.exists_lt_card_filter_lt_of_sum_le r hsum hnot
  let Q : Fin n → ℚ[X] := fun i =>
    (Polynomial.preHilbertPoly ℚ (r i) (r i)).comp (C (β i : ℚ) * X)
  have hkQ : k < (Finset.univ.filter fun i => (Q i).natDegree < k).card :=
    lt_of_lt_of_le hk (Finset.card_le_card fun i hi => Finset.mem_filter.2
      ⟨Finset.mem_univ _, lt_of_le_of_lt
        ((Polynomial.natDegree_comp_C_mul_X_le _ _).trans_eq
          (Polynomial.natDegree_preHilbertPoly ℚ _ _))
        (Finset.mem_filter.1 hi).2⟩)
  have hmat : binomMat α β r = Matrix.of fun i j => (Q i).eval (α j : ℚ) := by
    ext i j
    simp only [binomMat, Q, Matrix.of_apply, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [← Nat.cast_mul, mul_comm (β i),
      Polynomial.preHilbertPoly_eq_choose_add_sub ℚ (r i) (Nat.le_add_left (r i) _),
      Nat.add_sub_cancel]
  rw [hmat]
  exact TauCeti.det_eq_zero_of_lt_card_natDegree_lt (fun j => (α j : ℚ)) Q hkQ

private lemma det_choose_perm {n : ℕ} (α β : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    (binomMat α β fun i => (σ i : ℕ)).det =
      (Equiv.Perm.sign σ : ℚ) * (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) *
        (∏ i : Fin n, (β i : ℚ) ^ (σ i : ℕ)) *
          (Matrix.vandermonde fun j => (α j : ℚ)).det := by
  let p : Fin n → ℚ[X] := fun d =>
    (Polynomial.preHilbertPoly ℚ (d : ℕ) (d : ℕ)).comp (C (β (σ.symm d) : ℚ) * X)
  have hdeg : ∀ d : Fin n, (p d).natDegree ≤ (d : ℕ) := fun d =>
    (Polynomial.natDegree_comp_C_mul_X_le _ _).trans_eq
      (Polynomial.natDegree_preHilbertPoly ℚ _ _)
  have hfactor := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde_mul
    (fun j => (α j : ℚ)) p hdeg
  have hlhs : (Matrix.of fun j d : Fin n => (p d).eval (α j : ℚ)).det =
      ((Equiv.Perm.sign σ : ℤ) : ℚ) * (binomMat α β fun i => (σ i : ℕ)).det := by
    have hmat : (Matrix.of fun j d : Fin n => (p d).eval (α j : ℚ)) =
        ((binomMat α β fun i => (σ i : ℕ)).submatrix σ.symm id)ᵀ := by
      ext j d
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
        binomMat, p, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Equiv.apply_symm_apply]
      rw [← Nat.cast_mul, mul_comm (β (σ.symm d)),
        Polynomial.preHilbertPoly_eq_choose_add_sub ℚ (d : ℕ) (Nat.le_add_left _ _),
        Nat.add_sub_cancel]
    rw [hmat, Matrix.det_transpose, Matrix.det_permute, Equiv.Perm.sign_symm]
  have hrhs : (∏ d : Fin n, (p d).coeff d) =
      (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) * ∏ i : Fin n, (β i : ℚ) ^ (σ i : ℕ) := by
    have hcoeff : ∀ d : Fin n, (p d).coeff d =
        ((d : ℕ).factorial : ℚ)⁻¹ * (β (σ.symm d) : ℚ) ^ (d : ℕ) := fun d => by
      rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_preHilbertPoly_self, mul_comm]
    rw [Finset.prod_congr rfl fun d _ => hcoeff d, Finset.prod_mul_distrib]
    congr 1
    rw [← Equiv.prod_comp σ.symm fun i => (β i : ℚ) ^ (σ i : ℕ)]
    simp
  rw [hlhs, hrhs] at hfactor
  have hsign2 : ((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) = 1 := by
    exact_mod_cast Int.units_coe_mul_self σ.sign
  linear_combination ((Equiv.Perm.sign σ : ℤ) : ℚ) * hfactor -
    (binomMat α β fun i => (σ i : ℕ)).det * hsign2

private lemma det_X_add_one_pow_coeff_eq {n : ℕ} (α β : Fin n → ℕ) (M : ℕ)
    (hM : ∀ i j, α j * β i ≤ M) (m : ℕ) :
    (shiftPowMat α β).det.coeff m =
      ∑ r ∈ (Fintype.piFinset (fun _ : Fin n => Finset.range (M + 1))).filter
        (fun r => ∑ i, r i = m), (binomMat α β r).det := by
  have hmat : shiftPowMat α β = Matrix.of fun i j =>
      ∑ r ∈ Finset.range (M + 1), C (((α j * β i).choose r : ℕ) : ℚ) * X ^ r := by
    refine Matrix.ext fun i j => ?_
    have hdeg : ((X + 1 : ℚ[X]) ^ (α j * β i)).natDegree < M + 1 :=
      (natDegree_pow_le.trans (by simp)).trans_lt (Nat.lt_succ_of_le (hM i j))
    dsimp only [shiftPowMat]
    rw [Matrix.of_apply, Matrix.of_apply,
      ((X + 1 : ℚ[X]) ^ (α j * β i)).as_sum_range_C_mul_X_pow' hdeg]
    simp_rw [Polynomial.coeff_X_add_one_pow]
  have hf_expand : (shiftPowMat α β).det =
      ∑ r ∈ Fintype.piFinset (fun _ : Fin n => Finset.range (M + 1)),
        C ((binomMat α β r).det) * X ^ (∑ i, r i) := by
    rw [hmat, Matrix.det_of_sum_rows]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcol : (Matrix.of fun i j => C (((α j * β i).choose (r i) : ℕ) : ℚ) * X ^ r i) =
        Matrix.of fun i j => (X ^ r i : ℚ[X]) *
          ((C : ℚ →+* ℚ[X]).mapMatrix (binomMat α β r)) i j := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, binomMat]
      rw [mul_comm]
    rw [hcol, Matrix.det_mul_column, Finset.prod_pow_eq_pow_sum]
    rw [mul_comm, ← RingHom.map_det]
  rw [hf_expand, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun r _ => by simp [eq_comm]

private lemma sum_det_choose_eq_perm_sum {n : ℕ} (α β : Fin n → ℕ) (M : ℕ)
    (hn_le : n ≤ M + 1) :
    ∑ r ∈ (Fintype.piFinset (fun _ : Fin n => Finset.range (M + 1))).filter
      (fun r => ∑ i, r i = n * (n - 1) / 2), (binomMat α β r).det =
    ∑ σ : Equiv.Perm (Fin n), (binomMat α β fun i => (σ i : ℕ)).det := by
  set K := n * (n - 1) / 2
  have hterm : ∀ r ∈ (Fintype.piFinset (fun _ : Fin n => Finset.range (M + 1))).filter
      (fun r => ∑ i, r i = K),
      (¬ ∃ σ : Equiv.Perm (Fin n), (fun i => (σ i : ℕ)) = r) →
        (binomMat α β r).det = 0 :=
    fun r hr hnot => det_choose_eq_zero_of_sum_le α β r (Finset.mem_filter.1 hr).2.le hnot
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
    · rw [Equiv.sum_comp σ fun k : Fin n => (k : ℕ), Fin.sum_val_eq_choose_two,
        Nat.choose_two_right]

private lemma sum_det_choose_perm_eq_vandermonde {n : ℕ} (α β : Fin n → ℕ) :
    ∑ σ : Equiv.Perm (Fin n), (binomMat α β fun i => (σ i : ℕ)).det =
      (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) *
        (Matrix.vandermonde fun i => (β i : ℚ)).det *
          (Matrix.vandermonde fun j => (α j : ℚ)).det := by
  simp_rw [det_choose_perm]
  rw [← Finset.sum_mul]
  simp_rw [mul_assoc]
  have hvanβ : (Matrix.vandermonde fun i => (β i : ℚ)).det =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℚ) *
        ∏ i : Fin n, (β i : ℚ) ^ (σ i : ℕ) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply]
  have hsum_comm : (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℚ) *
      ((∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) * ∏ i : Fin n, (β i : ℚ) ^ (σ i : ℕ))) =
      (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) *
        (Matrix.vandermonde fun i => (β i : ℚ)).det := by
    rw [hvanβ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hsum_comm]
  ring

private lemma det_X_add_one_pow_coeff {n : ℕ} (α β : Fin n → ℕ) :
    (∀ m < n * (n - 1) / 2, (shiftPowMat α β).det.coeff m = 0) ∧
      (shiftPowMat α β).det.coeff (n * (n - 1) / 2) =
        (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) *
          (Matrix.vandermonde fun i => (β i : ℚ)).det *
            (Matrix.vandermonde fun j => (α j : ℚ)).det := by
  set K := n * (n - 1) / 2
  set M := max K (Finset.univ.sup fun p : Fin n × Fin n => α p.2 * β p.1)
  have hM : ∀ i j, α j * β i ≤ M := fun i j =>
    (Finset.le_sup (f := fun p : Fin n × Fin n => α p.2 * β p.1)
      (Finset.mem_univ (i, j))).trans (le_max_right _ _)
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [det_X_add_one_pow_coeff_eq α β M hM m]
    refine Finset.sum_eq_zero fun r hr => ?_
    refine det_choose_eq_zero_of_sum_le α β r ((Finset.mem_filter.1 hr).2.le.trans hm.le) ?_
    rintro ⟨σ, rfl⟩
    rw [← (Finset.mem_filter.1 hr).2, Equiv.sum_comp σ fun k : Fin n => (k : ℕ),
      Fin.sum_val_eq_choose_two, Nat.choose_two_right] at hm
    exact hm.false
  · have hnk : n ≤ K + 1 := by
      cases n with
      | zero => omega
      | succ k => dsimp only [K]; rw [Nat.triangle_succ]; omega
    have hn_le : n ≤ M + 1 := hnk.trans (Nat.succ_le_succ (le_max_left _ _))
    rw [det_X_add_one_pow_coeff_eq α β M hM K, sum_det_choose_eq_perm_sum α β M hn_le,
      sum_det_choose_perm_eq_vandermonde]

private lemma map_det_comp_X_add_one {n : ℕ} (α β : Fin n → ℕ) :
    ((Matrix.of fun i j => (X : ℤ[X]) ^ (α j * β i)).det.comp (X + 1)).map
        (Int.castRingHom ℚ) = (shiftPowMat α β).det := by
  rw [← algebraMap_int_eq, ← Polynomial.aeval_X_left_eq_map (S := ℚ), Polynomial.aeval_comp]
  simp only [map_add, aeval_X, map_one, AlgHom.map_det]
  congr 1; refine Matrix.ext fun i j => ?_
  simp [AlgHom.mapMatrix_apply, shiftPowMat]

private lemma dvd_vandermonde_of_det_pow_mul_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    [CharZero K] {p n : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) (α β : Fin n → ℕ)
    (hzero : aeval ζ (Matrix.of fun i j => (X : ℤ[X]) ^ (α j * β i)).det = 0) :
    (p : ℤ) ∣ (Matrix.vandermonde fun i => (β i : ℤ)).det *
      (Matrix.vandermonde fun j => (α j : ℤ)).det := by
  let f : ℤ[X] := (Matrix.of fun i j => (X : ℤ[X]) ^ (α j * β i)).det
  let f₁ : ℤ[X] := f.comp (X + 1)
  set K := n * (n - 1) / 2
  have hcoeff : ∀ m : ℕ, (f₁.coeff m : ℚ) = (shiftPowMat α β).det.coeff m := fun m => by
    rw [← map_det_comp_X_add_one α β, Polynomial.coeff_map, eq_intCast]
  have hf₁_van : ∀ m < K, f₁.coeff m = 0 := fun m hm =>
    Int.cast_eq_zero.1 ((hcoeff m).trans ((det_X_add_one_pow_coeff α β).1 m hm))
  have hp_dvd_f₁ : (p : ℤ) ∣ f₁.coeff K :=
    f.dvd_coeff_comp_X_add_one_of_aeval_eq_zero hp hζ K hf₁_van hzero
  have hprod_eq : (f₁.coeff K : ℚ) * (∏ d : Fin n, ((d : ℕ).factorial : ℚ)) =
      (Matrix.vandermonde fun i => (β i : ℚ)).det *
        (Matrix.vandermonde fun j => (α j : ℚ)).det := by
    have hne : (∏ d : Fin n, ((d : ℕ).factorial : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun d _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [hcoeff K, (det_X_add_one_pow_coeff α β).2, Finset.prod_inv_distrib]
    field_simp [hne]
  have hprod_int : f₁.coeff K * (∏ d : Fin n, ((d : ℕ).factorial : ℤ)) =
      (Matrix.vandermonde fun i => (β i : ℤ)).det *
        (Matrix.vandermonde fun j => (α j : ℤ)).det := by
    apply Int.cast_injective (α := ℚ)
    simpa only [Int.cast_mul, Int.cast_prod, Int.cast_natCast, Matrix.det_vandermonde,
      Int.cast_sub] using hprod_eq
  rw [← hprod_int]
  exact dvd_mul_of_dvd_left hp_dvd_f₁ _

/-- **Chebotarev's theorem on roots of unity.** Let `p` be a prime, let `ζ` be a primitive
`p`-th root of unity in a characteristic-zero integral domain `K`, and let `a, b : ι → ZMod p`
be injective maps from a finite index type `ι`. Then the minor `(ζ ^ (a i * b j).val)` has
nonzero determinant. Proved via P. E. Frenkel's one-variable polynomial method
(`arXiv:math/0312398`). -/
theorem IsPrimitiveRoot.det_pow_mul_ne_zero {K ι : Type*} [CommRing K] [IsDomain K] [CharZero K]
    [Fintype ι] [DecidableEq ι] {p : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {a b : ι → ZMod p} (ha : Function.Injective a) (hb : Function.Injective b) :
    (Matrix.of fun i j => ζ ^ (a i * b j).val).det ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let e := Fintype.equivFin ι
  rw [← Matrix.det_reindex_self e]
  let a' : Fin (Fintype.card ι) → ZMod p := a ∘ e.symm
  let b' : Fin (Fintype.card ι) → ZMod p := b ∘ e.symm
  have hreidx : Matrix.reindex e e (Matrix.of fun i j => ζ ^ (a i * b j).val) =
      Matrix.of fun i j => ζ ^ (a' i * b' j).val := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, a', b']
  rw [hreidx]
  let α : Fin (Fintype.card ι) → ℕ := fun j => (b' j).val
  let β : Fin (Fintype.card ι) → ℕ := fun i => (a' i).val
  have hf_eval : aeval ζ (Matrix.of fun i j => (X : ℤ[X]) ^ (α j * β i)).det =
      (Matrix.of fun i j => ζ ^ (a' i * b' j).val).det := by
    rw [AlgHom.map_det]
    congr 1; ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_pow, aeval_X]
    rw [← pow_mod_orderOf ζ (α j * β i), ← hζ.eq_orderOf, mul_comm (α j) (β i), ← ZMod.val_mul]
  intro hzero
  rw [← hf_eval] at hzero
  have hp_dvd := dvd_vandermonde_of_det_pow_mul_eq_zero hp hζ α β hzero
  have hndvd : ∀ {γ : Fin (Fintype.card ι) → ZMod p}, Function.Injective γ →
      ¬ (p : ℤ) ∣ (Matrix.vandermonde fun i => ((γ i).val : ℤ)).det := by
    intro γ hγ hdvd
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.det_vandermonde, Int.cast_prod,
      Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] at hdvd
    rw [← Matrix.det_vandermonde] at hdvd
    exact Matrix.det_vandermonde_ne_zero_iff.2 hγ hdvd
  rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd hp_dvd with h1 | h2
  · exact hndvd (ha.comp e.symm.injective) h1
  · exact hndvd (hb.comp e.symm.injective) h2
