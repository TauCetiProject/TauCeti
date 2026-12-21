/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Symmetrizer
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Hall–Littlewood polynomials in finitely many variables

For a decreasing weight `λ = (λ₀ ≥ ⋯ ≥ λ_{N-1} ≥ 0)`, in which the value `b` occurs `m_b` times,
the Hall–Littlewood polynomial `P_λ(x; t)` is given by the rational expression

`P_λ(x; t) = v_λ(t)⁻¹ ∑_{w ∈ S_N} w(x^λ ∏_{i < j} (xᵢ - t xⱼ) / (xᵢ - xⱼ))`,
`v_λ(t) = ∏_b [m_b]_t!`,

where `[m]_t! = ∏_{k = 1}^m (1 + t + ⋯ + t^{k-1})`. The poles along `xᵢ = xⱼ` cancel because
`∑_w w(p / ∏_{i < j} (xᵢ - xⱼ))` is a polynomial for every polynomial `p`, the symmetrization
`TauCeti.symmetrizer` of `p`. This file shows that the division by `v_λ(t)` can be carried out as
well: `P_λ(x; t)` is the symmetrization of

`x^λ ∏_{i < j, λᵢ = λⱼ} xᵢ ∏_{i < j, λᵢ ≠ λⱼ} (xᵢ - t xⱼ)`.

This formula is the definition `TauCeti.hallLittlewood`. It makes sense for `t` in any commutative
ring, commutes with every change of the coefficient ring, and for `t` the variable of `ℤ[t]` shows
that `P_λ(x; t)` has coefficients in `ℤ[t]`. In particular `P_λ(x; t)` is defined at the roots of
unity `t` where `v_λ(t) = 0`.

## Main definitions

* `TauCeti.hallLittlewood t λ`: the Hall–Littlewood polynomial `P_λ(x; t)`.

## Main results

* `TauCeti.hallLittlewood_isSymmetric`, `TauCeti.hallLittlewood_isHomogeneous`: `P_λ(x; t)` is
  symmetric, and homogeneous of degree `∑ᵢ λᵢ`.
* `TauCeti.prod_qFactorial_smul_hallLittlewood`: for decreasing `λ`, `v_λ(t) P_λ(x; t)` is the
  symmetrization of `x^λ ∏_{i < j} (xᵢ - t xⱼ)`, over every commutative ring.
* `TauCeti.algebraMap_hallLittlewood`: the rational expression for `P_λ(x; t)` when `v_λ(t) ≠ 0`.
* `TauCeti.symmetrizer_prod_X_sub_C_mul_X`: the symmetrization of `∏_{i < j} (xᵢ - t xⱼ)` is the
  constant `[N]_t!`.
* `TauCeti.hallLittlewood_add_const`: adding `c` to every entry of `λ` multiplies `P_λ` by
  `(x₀ ⋯ x_{N-1})^c`, the relation through which `P_λ` extends to weights with negative entries.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter III, §1 for the symmetrization of `∏_{i < j} (xᵢ - t xⱼ)` and the integrality of
  `P_λ(x; t)`, and §2, (2.1) for the rational expression.
-/

public section

open Finset Equiv MvPolynomial

namespace TauCeti

variable {σ β R : Type*} [CommRing R] [Fintype σ] [LinearOrder σ]

/-! ### Symmetrizing within the fibers of a map

Macdonald's product runs over all pairs `i < j`, and the definition of `P_λ` replaces the factor
`xᵢ - t xⱼ` by `xᵢ` when `λᵢ = λⱼ`. The lemmas of this section compare the two under
antisymmetrization, removing the largest index first. -/

omit [Fintype σ] in
/-- Multiplying by a power of `X w`, for `w ∉ s`, preserves invariance under the transpositions
of `s`. -/
private theorem rename_swap_mul_X_pow {s : Finset σ} {w : σ} (hw : w ∉ s) (q : ℕ)
    {F : MvPolynomial σ R} (hF : ∀ i ∈ s, ∀ j ∈ s, rename (swap i j) F = F) :
    ∀ i ∈ s, ∀ j ∈ s, rename (swap i j) (F * X w ^ q) = F * X w ^ q := fun i hi j hj ↦ by
  rw [map_mul, map_pow, hF i hi j hj, rename_X, swap_apply_of_ne_of_ne
    (ne_of_mem_of_not_mem hi hw).symm (ne_of_mem_of_not_mem hj hw).symm]

omit [Fintype σ] in
/-- A transposition of two variables outside `s`, other than `X y`, fixes
`∏_{i ∈ s} X_i^q (X_i - t X_y) · ∏_{i < j} X_i`, the second product over pairs in `s`. -/
private theorem rename_swap_prod_X_pow_mul_sub (t : R) {s : Finset σ} {i j y : σ} (hi : i ∉ s)
    (hj : j ∉ s) (hyi : y ≠ i) (hyj : y ≠ j) (q : ℕ) :
    rename (swap i j) ((∏ k ∈ s, X k ^ q * (X k - C t * X y)) *
        ∏ k ∈ s, ∏ l ∈ s with k < l, X k : MvPolynomial σ R) =
      (∏ k ∈ s, X k ^ q * (X k - C t * X y)) * ∏ k ∈ s, ∏ l ∈ s with k < l, X k := by
  have hX : ∀ k ∈ s, rename (swap i j) (X k : MvPolynomial σ R) = X k := fun k hk ↦ by
    rw [rename_X, swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hk hi) (ne_of_mem_of_not_mem hk hj)]
  have hy : rename (swap i j) (X y : MvPolynomial σ R) = X y := by
    rw [rename_X, swap_apply_of_ne_of_ne hyi hyj]
  simp only [map_mul, map_prod, map_pow, map_sub, rename_C, hy]
  congr 1 <;> refine prod_congr rfl fun k hk ↦ ?_ <;> simp only [hX k hk]

/-- Let `F` be fixed by the transpositions of `s ∪ {w}`. In
`F X_w^q ∏_{i ∈ s} X_i^q (X_i - t X_y) ∏_{i < j} X_i`, the last product over pairs in `s`, only the
summand `X_i` of each factor `X_i - t X_y` survives antisymmetrization. -/
private theorem antisymmetrization_mul_prod_X_pow_mul_sub_of_X_pow (t : R) {s : Finset σ}
    {y w : σ} (hy : y ∉ s) (hw : w ∉ s) (hyw : y ≠ w) (q : ℕ) {F : MvPolynomial σ R}
    (hF : ∀ i ∈ insert w s, ∀ j ∈ insert w s, rename (swap i j) F = F) :
    antisymmetrization σ R (F * X w ^ q *
        ((∏ i ∈ s, X i ^ q * (X i - C t * X y)) * ∏ i ∈ s, ∏ j ∈ s with i < j, X i)) =
      antisymmetrization σ R (F * X w ^ q *
        ((∏ i ∈ s, X i ^ (q + 1)) * ∏ i ∈ s, ∏ j ∈ s with i < j, X i)) := by
  induction s using Finset.induction_on_max generalizing w q F with
  | empty => simp
  | insert z s hz ih =>
    have hzs : z ∉ s := fun h ↦ (hz z h).false
    simp only [mem_insert, not_or] at hy hw
    set P : MvPolynomial σ R := (∏ i ∈ s, X i ^ (q + 1) * (X i - C t * X y)) *
      ∏ i ∈ s, ∏ j ∈ s with i < j, X i with hP
    -- The summand `- t X_y` contributes an expression symmetric in `X_w` and `X_z`.
    have h0 : antisymmetrization σ R (F * X w ^ q * (X z ^ q * X y * P)) = 0 := by
      refine antisymmetrization_eq_zero_of_rename_swap hw.1 ?_
      simp only [map_mul _ (F * X w ^ q), map_mul _ F, map_mul _ (X z ^ q * X y),
        map_mul _ (X z ^ q), map_pow, hP, rename_swap_prod_X_pow_mul_sub t hw.2 hzs hyw hy.1,
        hF w (by simp) z (by simp), rename_X, swap_apply_of_ne_of_ne hyw hy.1, swap_apply_left,
        swap_apply_right]
      ring
    have h1 := ih (F := F * X w ^ q) hy.2 hzs hy.1 (q + 1) <|
      rename_swap_mul_X_pow (by simp [hw]) q fun i hi j hj ↦
        hF i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    rw [prod_prod_filter_lt_insert_of_forall_lt hz, prod_insert hzs, prod_insert hzs]
    calc _ = antisymmetrization σ R (F * X w ^ q * X z ^ (q + 1) * P) -
            t • antisymmetrization σ R (F * X w ^ q * (X z ^ q * X y * P)) := by
          rw [← map_smul, ← map_sub, smul_eq_C_mul, hP]
          simp only [pow_succ, prod_mul_distrib]
          congr 1
          ring
      _ = _ := by
          rw [h0, smul_zero, sub_zero, h1]
          simp only [pow_succ, prod_mul_distrib]
          congr 1
          ring

/-- Let `F` be fixed by the transpositions of `s ∪ {y}`. Under antisymmetrization, the factors
`X_i - t X_y` of `F X_y^p ∏_{i ∈ s} X_i^p (X_i - t X_y) ∏_{i < j} X_i`, the last product over pairs
in `s`, contribute the variables `X_i` and the scalar `1 + t + ⋯ + t^#s`. -/
private theorem antisymmetrization_mul_prod_X_pow_mul_sub (t : R) {s : Finset σ} {y : σ}
    (hy : y ∉ s) (p : ℕ) {F : MvPolynomial σ R}
    (hF : ∀ i ∈ insert y s, ∀ j ∈ insert y s, rename (swap i j) F = F) :
    antisymmetrization σ R (F * X y ^ p *
        ((∏ i ∈ s, X i ^ p * (X i - C t * X y)) * ∏ i ∈ s, ∏ j ∈ s with i < j, X i)) =
      (∑ k ∈ range (#s + 1), t ^ k) • antisymmetrization σ R (F * X y ^ p *
        ((∏ i ∈ s, X i ^ (p + 1)) * ∏ i ∈ s, ∏ j ∈ s with i < j, X i)) := by
  induction s using Finset.induction_on_max generalizing p F with
  | empty => simp
  | insert z s hz ih =>
    have hzs : z ∉ s := fun h ↦ (hz z h).false
    simp only [mem_insert, not_or] at hy
    rw [prod_prod_filter_lt_insert_of_forall_lt hz, prod_insert hzs, prod_insert hzs]
    set P : MvPolynomial σ R := (∏ i ∈ s, X i ^ (p + 1 + 1)) * ∏ i ∈ s, ∏ j ∈ s with i < j, X i
      with hP
    have h1 := antisymmetrization_mul_prod_X_pow_mul_sub_of_X_pow t (F := F * X y ^ p) hy.2 hzs
      hy.1 (p + 1) <| rename_swap_mul_X_pow (by simp [hy]) p fun i hi j hj ↦
        hF i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have h2 := ih (F := F * X z ^ p) hy.2 (p + 1) <|
      rename_swap_mul_X_pow (by simp [hzs, Ne.symm hy.1]) p fun i hi j hj ↦
        hF i (by grind) j (by grind)
    -- Exchanging `X_y` and `X_z` changes the sign.
    have h3 : antisymmetrization σ R (F * X z ^ p * X y ^ (p + 1) * P) =
        -antisymmetrization σ R (F * X y ^ p * X z ^ (p + 1) * P) := by
      have := antisymmetrization_rename (F * X y ^ p * X z ^ (p + 1) * P) (swap y z)
      rw [Perm.sign_swap hy.1, Units.neg_smul, one_smul] at this
      rw [← this]
      have hX : ∀ k ∈ s, rename (swap y z) (X k : MvPolynomial σ R) = X k := fun k hk ↦ by
        rw [rename_X, swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hk hy.2)
          (ne_of_mem_of_not_mem hk hzs)]
      have hPs : rename (swap y z) P = P := by
        simp only [hP, map_mul, map_prod, map_pow]
        congr 1 <;> refine prod_congr rfl fun k hk ↦ ?_ <;> simp only [hX k hk]
      simp only [map_mul, map_pow, hPs, hF y (by simp) z (by simp), rename_X, swap_apply_left,
        swap_apply_right]
    calc _ = antisymmetrization σ R (F * X y ^ p * X z ^ (p + 1) *
              ((∏ i ∈ s, X i ^ (p + 1) * (X i - C t * X y)) *
                ∏ i ∈ s, ∏ j ∈ s with i < j, X i)) -
            t • antisymmetrization σ R (F * X z ^ p * X y ^ (p + 1) *
              ((∏ i ∈ s, X i ^ (p + 1) * (X i - C t * X y)) *
                ∏ i ∈ s, ∏ j ∈ s with i < j, X i)) := by
          rw [← map_smul, ← map_sub, smul_eq_C_mul]
          simp only [pow_succ, prod_mul_distrib]
          congr 1
          ring
      _ = (∑ k ∈ range (#s + 1 + 1), t ^ k) •
            antisymmetrization σ R (F * X y ^ p * X z ^ (p + 1) * P) := by
          rw [h1, h2, h3, geom_sum_succ (n := #s + 1)]
          module
      _ = _ := by
          rw [card_insert_of_notMem hzs, hP]
          simp only [pow_succ, prod_mul_distrib]
          congr 2
          ring

/-- **Symmetrizing within the fibers.** Let `F` be fixed by the transpositions within the fibers of
`a` over a finite set `s`, and let `T` contain the values of `a` on `s`. Under antisymmetrization,
the product of the `X i - t X j` over the pairs `i < j` of `s` in the same fiber may be replaced in
`F ∏ (X i - t X j)` by the product of the `X i`, at the cost of the `t`-factorials of the sizes of
the fibers. -/
private theorem antisymmetrization_mul_prod_sub_eq_smul [DecidableEq β] (t : R) (a : σ → β)
    {T : Finset β} {s : Finset σ} (hT : ∀ i ∈ s, a i ∈ T) {F : MvPolynomial σ R}
    (hF : ∀ i ∈ s, ∀ j ∈ s, a i = a j → rename (swap i j) F = F) :
    antisymmetrization σ R (F * ∏ i ∈ s, ∏ j ∈ s with i < j,
        if a i = a j then X i - C t * X j else 1) =
      (∏ b ∈ T, qFactorial t #{i ∈ s | a i = b}) • antisymmetrization σ R
        (F * ∏ i ∈ s, ∏ j ∈ s with i < j, if a i = a j then X i else 1) := by
  induction s using Finset.induction_on_max generalizing F with
  | empty => simp
  | insert y s hy ih =>
    have hys : y ∉ s := fun h ↦ (hy y h).false
    set B : Finset σ := {i ∈ s | a i = a y}
    have hF₁ : ∀ i ∈ s, ∀ j ∈ s, a i = a j →
        rename (swap i j) (F * ∏ k ∈ B, (X k - C t * X y)) = F * ∏ k ∈ B, (X k - C t * X y) := by
      intro i hi j hj hij
      rw [map_mul, hF i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij, map_prod]
      congr 1
      refine prod_equiv (swap i j) (fun k ↦ by grind) fun k _ ↦ ?_
      rw [map_sub, map_mul, rename_C, rename_X, rename_X,
        swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hi hys).symm
          (ne_of_mem_of_not_mem hj hys).symm]
    -- The pairs with first entry outside the fiber `B` of `y` split off as `Q`.
    set Q : MvPolynomial σ R :=
      ∏ i ∈ s with a i ≠ a y, ∏ j ∈ s with i < j, if a i = a j then X i else 1 with hQ
    have hE : ∏ i ∈ s, ∏ j ∈ s with i < j, (if a i = a j then X i else 1 : MvPolynomial σ R) =
        Q * ∏ i ∈ B, ∏ j ∈ B with i < j, X i := by
      rw [← prod_filter_not_mul_prod_filter s (a · = a y)]
      congr 1
      refine prod_congr rfl fun i hi ↦ ?_
      rw [← prod_filter]
      exact prod_congr (by grind) fun _ _ ↦ rfl
    have hF₂ : ∀ i ∈ insert y B, ∀ j ∈ insert y B, rename (swap i j) (F * Q) = F * Q := by
      intro i hi j hj
      rw [map_mul, hF i (by grind) j (by grind) (by grind), hQ, map_prod]
      congr 1
      refine prod_congr rfl fun k hk ↦ ?_
      simp only [map_prod, apply_ite (rename (swap i j)), map_one, rename_X,
        swap_apply_of_ne_of_ne (by grind : k ≠ i) (by grind : k ≠ j)]
    have key := antisymmetrization_mul_prod_X_pow_mul_sub t (by grind : y ∉ B) 0 hF₂
    simp only [pow_zero, mul_one, one_mul, zero_add, pow_one] at key
    have hv : ∏ b ∈ T, qFactorial t #{i ∈ insert y s | a i = b} =
        (∏ b ∈ T, qFactorial t #{i ∈ s | a i = b}) * ∑ k ∈ range (#B + 1), t ^ k := by
      rw [← prod_qFactorial_add_ite t (hT y (mem_insert_self y s))]
      refine prod_congr rfl fun b _ ↦ ?_
      rw [filter_insert]
      split_ifs
      · rw [card_insert_of_notMem (by simp [hys])]
      · rfl
    rw [prod_prod_filter_lt_insert_of_forall_lt hy, prod_prod_filter_lt_insert_of_forall_lt hy,
      ← prod_filter, ← prod_filter, ← mul_assoc, ih (fun i hi ↦ hT i (mem_insert_of_mem hi)) hF₁,
      hE, hv, mul_smul, mul_mul_mul_comm, key, mul_mul_mul_comm, ← mul_assoc F]

/-! ### Hall–Littlewood polynomials -/

variable {N : ℕ}

/-- The **Hall–Littlewood polynomial** `P_λ(x; t)` of a weight `λ : Fin N → ℕ`, over any commutative
ring: the symmetrization `∑_w w(p / ∏_{i < j} (xᵢ - xⱼ))` of the polynomial
`p = x^λ ∏_{i < j, λᵢ = λⱼ} xᵢ ∏_{i < j, λᵢ ≠ λⱼ} (xᵢ - t xⱼ)`. For decreasing `λ` this is
Macdonald's `P_λ(x; t)`, by `TauCeti.prod_qFactorial_smul_hallLittlewood`; no denominators in `t`
occur in this form. -/
noncomputable def hallLittlewood (t : R) (lam : Fin N → ℕ) : MvPolynomial (Fin N) R :=
  symmetrizer N R ((∏ i, X i ^ lam i) *
    ∏ i, ∏ j ∈ Ioi i, if lam i = lam j then X i else X i - C t * X j)

/-- The defining formula of the Hall–Littlewood polynomials. -/
theorem hallLittlewood_def (t : R) (lam : Fin N → ℕ) :
    hallLittlewood t lam = symmetrizer N R ((∏ i, X i ^ lam i) *
      ∏ i, ∏ j ∈ Ioi i, if lam i = lam j then X i else X i - C t * X j) :=
  (rfl)

/-- Hall–Littlewood polynomials are symmetric. -/
theorem hallLittlewood_isSymmetric (t : R) (lam : Fin N → ℕ) :
    (hallLittlewood t lam).IsSymmetric := by
  rw [hallLittlewood_def]
  exact isSymmetric_symmetrizer _

/-- The Hall–Littlewood polynomial of `λ` is homogeneous of degree `∑ᵢ λᵢ`. -/
theorem hallLittlewood_isHomogeneous (t : R) (lam : Fin N → ℕ) :
    (hallLittlewood t lam).IsHomogeneous (∑ i, lam i) := by
  rw [hallLittlewood_def]
  refine IsHomogeneous.symmetrizer ?_
  have hpairs : ∑ i : Fin N, ∑ _j ∈ Ioi i, 1 = N.choose 2 := by
    rw [← sum_finset_product' {p : Fin N × Fin N | p.1 < p.2} univ Ioi (by simp),
      ← card_eq_sum_ones, Fintype.card_product_filter_lt, Fintype.card_fin]
  rw [add_comm, ← hpairs]
  refine (IsHomogeneous.prod _ _ _ fun i _ ↦ isHomogeneous_X_pow i _).mul
    (IsHomogeneous.prod _ _ _ fun i _ ↦ IsHomogeneous.prod _ _ _ fun j _ ↦ ?_)
  split_ifs
  · exact isHomogeneous_X R i
  · exact (isHomogeneous_X R i).sub ((isHomogeneous_X R j).C_mul t)

/-- Hall–Littlewood polynomials specialize along homomorphisms of the coefficient ring: `P_λ(x; t)`
is sent to `P_λ(x; f t)`. -/
@[simp]
theorem map_hallLittlewood {S : Type*} [CommRing S] (f : R →+* S) (t : R) (lam : Fin N → ℕ) :
    map f (hallLittlewood t lam) = hallLittlewood (f t) lam := by
  simp only [hallLittlewood_def, map_symmetrizer, map_mul, map_prod, map_pow, map_X, apply_ite,
    map_sub, map_C]

/-- Adding a constant `c` to every entry of `λ` multiplies `P_λ` by `(x₀ ⋯ x_{N-1}) ^ c`. -/
theorem hallLittlewood_add_const (t : R) (lam : Fin N → ℕ) (c : ℕ) :
    hallLittlewood t (fun i ↦ lam i + c) = (∏ i, X i) ^ c * hallLittlewood t lam := by
  have hsymm : ((∏ i, X i : MvPolynomial (Fin N) R) ^ c).IsSymmetric :=
    (symmetricSubalgebra (Fin N) R).pow_mem (isSymmetric_prod_X (Fin N) R) c
  simp only [hallLittlewood_def, ← symmetrizer_mul_of_isSymmetric hsymm, Nat.add_right_cancel_iff,
    pow_add, prod_mul_distrib, prod_pow]
  congr 1
  ring

/-- The Hall–Littlewood polynomial of the zero weight is one, for every `t`. -/
@[simp]
theorem hallLittlewood_zero (t : R) : hallLittlewood t (0 : Fin N → ℕ) = 1 := by
  rw [hallLittlewood_def, ← symmetrizer_staircase (R := R) (n := N)]
  simp [Nat.sub_sub, add_comm]

/-- The Hall–Littlewood polynomial of a constant weight `c` is `(x₀ ⋯ x_{N-1}) ^ c`. -/
@[simp]
theorem hallLittlewood_const (t : R) (c : ℕ) :
    hallLittlewood t (fun _ : Fin N ↦ c) = (∏ i, X i) ^ c := by
  simpa using hallLittlewood_add_const t (0 : Fin N → ℕ) c

/-- **The Hall–Littlewood polynomials in Macdonald's normalization.** For a decreasing weight `λ`,
whose value `b` is taken `m_b` times, `∏_b [m_b]_t! · P_λ(x; t)` is the symmetrization
`∑_w w(x^λ ∏_{i < j} (xᵢ - t xⱼ) / (xᵢ - xⱼ))`, over every commutative ring. In particular the
polynomial on the right is divisible by `v_λ(t) = ∏_b [m_b]_t!`. -/
theorem prod_qFactorial_smul_hallLittlewood (t : R) {lam : Fin N → ℕ} (hlam : Antitone lam) :
    (∏ b ∈ univ.image lam, qFactorial t #{i | lam i = b}) • hallLittlewood t lam =
      symmetrizer N R ((∏ i, X i ^ lam i) * ∏ i, ∏ j ∈ Ioi i, (X i - C t * X j)) := by
  -- `F` collects the factors that are symmetric within each block of equal weights.
  set F : MvPolynomial (Fin N) R :=
    (∏ i, X i ^ lam i) * ∏ i, ∏ j, if lam j < lam i then X i - C t * X j else 1 with hFdef
  have hF : ∀ i ∈ univ, ∀ j ∈ univ, lam i = lam j → rename (swap i j) F = F := by
    intro i _ j _ hij
    have hw := Equiv.apply_swap_eq_self hij
    have h₁ : rename (swap i j) (∏ k, X k ^ lam k : MvPolynomial (Fin N) R) = ∏ k, X k ^ lam k := by
      rw [map_prod, ← Equiv.prod_comp (swap i j)]
      simp [hw]
    rw [hFdef, map_mul, h₁, map_prod]
    congr 1
    refine prod_equiv (swap i j) (by simp) fun k _ ↦ ?_
    rw [map_prod]
    refine prod_equiv (swap i j) (by simp) fun l _ ↦ ?_
    rw [hw, hw]
    split_ifs <;> simp
  have hsplit (f : Fin N → Fin N → MvPolynomial (Fin N) R) :
      (∏ i, X i ^ lam i) * ∏ i, ∏ j ∈ Ioi i, (if lam i = lam j then f i j else X i - C t * X j) =
        F * ∏ i, ∏ j with i < j, if lam i = lam j then f i j else 1 := by
    rw [hFdef, mul_assoc]
    congr 1
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [prod_filter, ← prod_mul_distrib, ← filter_lt_eq_Ioi, prod_filter]
    refine prod_congr rfl fun j _ ↦ ?_
    have hle : i ≤ j → lam j ≤ lam i := fun h ↦ hlam h
    have hge : j ≤ i → lam i ≤ lam j := fun h ↦ hlam h
    split_ifs <;> grind
  have hfull := hsplit fun i j ↦ X i - C t * X j
  simp only [ite_self] at hfull
  rw [eq_comm, symmetrizer_eq_iff, mul_smul_comm, hallLittlewood_def, alternant_mul_symmetrizer,
    hsplit fun i _ ↦ X i, hfull]
  exact (antisymmetrization_mul_prod_sub_eq_smul t lam
    (fun i _ ↦ mem_image_of_mem lam (mem_univ i)) hF).symm

/-- **The symmetrization of `∏_{i < j} (xᵢ - t xⱼ)`** is the constant
`∑_w w(∏_{i < j} (xᵢ - t xⱼ) / (xᵢ - xⱼ)) = [N]_t!`. -/
@[simp]
theorem symmetrizer_prod_X_sub_C_mul_X (t : R) :
    symmetrizer N R (∏ i, ∏ j ∈ Ioi i, (X i - C t * X j)) = C (qFactorial t N) := by
  have hv : ∏ b ∈ univ.image (0 : Fin N → ℕ), qFactorial t #{i | (0 : Fin N → ℕ) i = b} =
      qFactorial t N := by
    cases N <;> simp [image_const, Pi.zero_def]
  have h := prod_qFactorial_smul_hallLittlewood t (lam := (0 : Fin N → ℕ)) antitone_const
  rw [hv, hallLittlewood_zero, smul_eq_C_mul, mul_one] at h
  simp [h]

/-- **The Hall–Littlewood polynomials as rational functions**: for a decreasing weight `λ`, whose
value `b` is taken `m_b` times, and `v_λ(t) = ∏_b [m_b]_t!`, if `v_λ(t) ≠ 0` then
`P_λ(x; t) = v_λ(t)⁻¹ ∑_w w(x^λ ∏_{i < j} (xᵢ - t xⱼ) / (xᵢ - xⱼ))`
in every field `K` containing the polynomial ring. -/
theorem algebraMap_hallLittlewood {K : Type*} [Field K] [Algebra (MvPolynomial (Fin N) R) K]
    [FaithfulSMul (MvPolynomial (Fin N) R) K] {t : R} {lam : Fin N → ℕ} (hlam : Antitone lam)
    (ht : ∏ b ∈ univ.image lam, qFactorial t #{i | lam i = b} ≠ 0) :
    algebraMap _ K (hallLittlewood t lam) =
      (algebraMap (MvPolynomial (Fin N) R) K
        (C (∏ b ∈ univ.image lam, qFactorial t #{i | lam i = b})))⁻¹ *
      ∑ w : Perm (Fin N), (∏ i, algebraMap (MvPolynomial (Fin N) R) K (X (w i)) ^ lam i) *
        ∏ i, ∏ j ∈ Ioi i,
          (algebraMap (MvPolynomial (Fin N) R) K (X (w i)) -
            algebraMap (MvPolynomial (Fin N) R) K (C t) *
              algebraMap (MvPolynomial (Fin N) R) K (X (w j))) /
          (algebraMap (MvPolynomial (Fin N) R) K (X (w i)) -
            algebraMap (MvPolynomial (Fin N) R) K (X (w j))) := by
  have hne : algebraMap (MvPolynomial (Fin N) R) K
      (C (∏ b ∈ univ.image lam, qFactorial t #{i | lam i = b})) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 ((map_ne_zero_iff _
      (C_injective _ _)).2 ht)
  rw [eq_inv_mul_iff_mul_eq₀ hne, ← map_mul, ← smul_eq_C_mul,
    prod_qFactorial_smul_hallLittlewood t hlam, algebraMap_symmetrizer]
  refine sum_congr rfl fun w _ ↦ ?_
  simp only [map_mul, map_prod, map_pow, map_sub, rename_X, rename_C, prod_div_distrib,
    mul_div_assoc]

end TauCeti
