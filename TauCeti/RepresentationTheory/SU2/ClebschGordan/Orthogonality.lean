/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.RingTheory.FiniteType
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Nat.Choose.Sum
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Recursion

/-!
# Orthogonality of the Clebsch–Gordan coefficients

The Clebsch–Gordan coefficients `(j₁ m₁ j₂ m₂ | j₁ j₂ j m)` (`TauCeti.SU2.clebschGordan`) are the
entries of the real change of basis between the product basis `e_{m₁} ⊗ e_{m₂}` of the tensor
product of the representations of spins `j₁` and `j₂` of `SU(2)` and its coupled basis `w_{jm}`.
Both bases are orthonormal, so this matrix is orthogonal. This file proves the two resulting
orthogonality relations for the coefficients given by Racah's formula, in the conventions of
Edmonds [Edmonds]:

* `TauCeti.SU2.sum_clebschGordan_mul_clebschGordan`: orthogonality in the coupled indices
  [Edmonds, (3.5.4)],
  `Σ_{m₁ m₂} (j₁ m₁ j₂ m₂ | j m) (j₁ m₁ j₂ m₂ | j' m') = δ_{j j'} δ_{m m'}` for an admissible
  triple `(j₁, j₂, j)`; it says that the coupled vectors are orthonormal.
* `TauCeti.SU2.sum_clebschGordan_mul_clebschGordan_right`: orthogonality in the product indices
  [Edmonds, (3.5.3)], `Σ_{j m} (j₁ m₁ j₂ m₂ | j m) (j₁ m₁' j₂ m₂' | j m) = δ_{m₁ m₁'} δ_{m₂ m₂'}`.

Spins and magnetic quantum numbers are encoded by natural numbers as in
`TauCeti.RepresentationTheory.SU2.ClebschGordan.Basic`: `j = d / 2` and `m = i - d / 2`.

## Implementation notes

The orthogonality in the coupled indices is proved from the recursions of
`TauCeti.RepresentationTheory.SU2.ClebschGordan.Recursion`, without the representation theory of
`SU(2)`. Read the coefficients of spin `j` and weight `m` as a vector `c_{jm}` indexed by
`(m₁, m₂)`. The lowering recursion says that the lowering operator `J₋` of the tensor product maps
`c_{j, m+1}` to `√((j + m + 1)(j - m)) c_{jm}`, and the raising recursion, together with its
boundary cases at the lowest weights `m₁ = -j₁` and `m₂ = -j₂`, says that the transpose of `J₋`,
the raising operator, maps `c_{jm}` back to `√((j + m + 1)(j - m)) c_{j, m+1}`. Comparing
`⟪c_{jm}, J₋ c_{j', m'+1}⟫` with `⟪J₊ c_{jm}, c_{j', m'+1}⟫` shows that the inner products of
equal weight `m = m'` are multiplied by the different eigenvalues `j (j + 1) - m (m + 1)` and
`j' (j' + 1) - m (m + 1)` of `J₋ J₊`, so they vanish for `j ≠ j'`, and that the norm of `c_{jm}`
does not depend on `m`. At the top weight `m = j` a single term contributes to Racah's sum
[Edmonds, (3.6.5)], and the squared norm is `1` by the upper-index Vandermonde convolution
`Nat.sum_antidiagonal_choose_add_mul_choose_add`.

The orthogonality in the product indices follows because the matrix of coefficients is square,
by the dimension count `TauCeti.SU2.sum_isTriad_succ`, so its orthonormal rows make orthonormal
columns.

## References

* [Edmonds] A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press,
  1957, §§3.5–3.6. Equation numbers and pages refer to the 1957 printing.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §8.1.2, (10)–(11).

The statements follow the prior formalization lean-SFVK of B. J. Braams
(<https://github.com/bjbraams/lean-SFVK>, Apache-2.0), file `SFVK/ClebschGordan/Coefficients.lean`,
where they are stated without proof.
-/

public section

namespace TauCeti.SU2

open Finset

/-! ### The ladder operators on the coefficients -/

/-- Summation by parts on the box `[0, d₁] × [0, d₂]`: the lowering operator
`e ↦ a₁ p e (p + 1) q + a₂ q e p (q + 1)` is adjoint to the raising operator, and a family `c`
that the raising operator maps to `A c'` (with the boundary cases at `p = 0` and `q = 0`) satisfies
`⟪c, J₋ e⟫ = A ⟪c', e⟫`. -/
private theorem sum_mul_ladder {d₁ d₂ : ℕ} {a₁ a₂ : ℕ → ℝ} (ha₁ : a₁ d₁ = 0) (ha₂ : a₂ d₂ = 0)
    {A : ℝ} {c c' e : ℕ → ℕ → ℝ} (h₀₀ : A * c' 0 0 = 0)
    (h₀ : ∀ q, A * c' 0 (q + 1) = a₂ q * c 0 q) (h₁ : ∀ p, A * c' (p + 1) 0 = a₁ p * c p 0)
    (h : ∀ p q, A * c' (p + 1) (q + 1) = a₁ p * c p (q + 1) + a₂ q * c (p + 1) q) :
    ∑ p ∈ range (d₁ + 1), ∑ q ∈ range (d₂ + 1),
        c p q * (a₁ p * e (p + 1) q + a₂ q * e p (q + 1)) =
      A * ∑ p ∈ range (d₁ + 1), ∑ q ∈ range (d₂ + 1), c' p q * e p q := by
  -- Both sides are rewritten as the same four sums over the shifted box.
  have hR : A * ∑ p ∈ range (d₁ + 1), ∑ q ∈ range (d₂ + 1), c' p q * e p q =
      ∑ p ∈ range d₁, ∑ q ∈ range d₂, a₁ p * c p (q + 1) * e (p + 1) (q + 1) +
        ∑ p ∈ range d₁, a₁ p * c p 0 * e (p + 1) 0 +
        (∑ p ∈ range d₁, ∑ q ∈ range d₂, a₂ q * c (p + 1) q * e (p + 1) (q + 1) +
          ∑ q ∈ range d₂, a₂ q * c 0 q * e 0 (q + 1)) := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_range_succ']
    simp only [sum_range_succ' (fun q ↦ A * c' _ q * e _ q), h, h₀, h₁, h₀₀, add_mul,
      sum_add_distrib, zero_mul, add_zero]
    ring
  have hL₁ : ∑ p ∈ range (d₁ + 1), ∑ q ∈ range (d₂ + 1), c p q * (a₁ p * e (p + 1) q) =
      ∑ p ∈ range d₁, ∑ q ∈ range d₂, a₁ p * c p (q + 1) * e (p + 1) (q + 1) +
        ∑ p ∈ range d₁, a₁ p * c p 0 * e (p + 1) 0 := by
    rw [sum_range_succ, ha₁]
    simp only [zero_mul, mul_zero, sum_const_zero, add_zero, sum_range_succ' _ d₂,
      ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    congr 1
    · exact sum_congr rfl fun q _ ↦ by ring
    · ring
  have hL₂ : ∑ p ∈ range (d₁ + 1), ∑ q ∈ range (d₂ + 1), c p q * (a₂ q * e p (q + 1)) =
      ∑ p ∈ range d₁, ∑ q ∈ range d₂, a₂ q * c (p + 1) q * e (p + 1) (q + 1) +
        ∑ q ∈ range d₂, a₂ q * c 0 q * e 0 (q + 1) := by
    simp only [sum_range_succ _ d₂, ha₂, zero_mul, mul_zero, add_zero]
    rw [sum_range_succ']
    congr 1
    · exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ by ring
    · exact sum_congr rfl fun q _ ↦ by ring
  rw [hR, ← hL₁, ← hL₂, ← sum_add_distrib]
  exact sum_congr rfl fun p _ ↦ by rw [← sum_add_distrib]; simp only [mul_add]

/-- The ladder step: `√((j' + m' + 1)(j' - m')) ⟪c_{jm}, c_{j'm'}⟫` equals
`√((j + m + 1)(j - m)) ⟪c_{j,m+1}, c_{j',m'+1}⟫`, for all indices. -/
private theorem sqrt_mul_sum_clebschGordan_mul (d₁ d₂ d d' i i' : ℕ) :
    Real.sqrt (((i' + 1) * (d' - i') : ℕ) : ℝ) *
        ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
          clebschGordan d₁ d₂ d i₁ i₂ i * clebschGordan d₁ d₂ d' i₁ i₂ i' =
      Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) *
        ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
          clebschGordan d₁ d₂ d i₁ i₂ (i + 1) * clebschGordan d₁ d₂ d' i₁ i₂ (i' + 1) := by
  have h₀₀ : Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) * clebschGordan d₁ d₂ d 0 0 (i + 1) = 0 := by
    by_cases h : IsTriad d₁ d₂ d
    · rw [clebschGordan_eq_zero_of_ne (by have := h.le_add; omega), mul_zero]
    · rw [clebschGordan_eq_zero_of_not_isTriad h, mul_zero]
  have key := sum_mul_ladder (d₁ := d₁) (d₂ := d₂)
    (a₁ := fun p ↦ Real.sqrt (((p + 1) * (d₁ - p) : ℕ) : ℝ))
    (a₂ := fun q ↦ Real.sqrt (((q + 1) * (d₂ - q) : ℕ) : ℝ))
    (A := Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ)) (c := fun p q ↦ clebschGordan d₁ d₂ d p q i)
    (c' := fun p q ↦ clebschGordan d₁ d₂ d p q (i + 1))
    (e := fun p q ↦ clebschGordan d₁ d₂ d' p q (i' + 1)) (by simp) (by simp) h₀₀
    (fun q ↦ clebschGordan_raising_zero_left d₁ d₂ d q i)
    (fun p ↦ clebschGordan_raising_zero_right d₁ d₂ d p i)
    (fun p q ↦ clebschGordan_raising d₁ d₂ d p q i)
  rw [← key, mul_sum]
  exact sum_congr rfl fun p _ ↦ by
    rw [mul_sum]
    exact sum_congr rfl fun q _ ↦ by rw [mul_left_comm, clebschGordan_lowering]

/-- The ladder step applied in both orders: the inner product `⟪c_{jm}, c_{j'm'}⟫` is annihilated
by the difference of the eigenvalues `(j' + m' + 1)(j' - m')` and `(j + m + 1)(j - m)` of
`J₋ J₊`. -/
private theorem sub_mul_sum_clebschGordan_mul (d₁ d₂ d d' i i' : ℕ) :
    ((((i' + 1) * (d' - i') : ℕ) : ℝ) - (((i + 1) * (d - i) : ℕ) : ℝ)) *
        ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
          clebschGordan d₁ d₂ d i₁ i₂ i * clebschGordan d₁ d₂ d' i₁ i₂ i' = 0 := by
  have h₁ := sqrt_mul_sum_clebschGordan_mul d₁ d₂ d d' i i'
  have h₂ := sqrt_mul_sum_clebschGordan_mul d₁ d₂ d' d i' i
  simp only [mul_comm (clebschGordan d₁ d₂ d' _ _ _)] at h₂
  have hA := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) ((i + 1) * (d - i)))
  have hA' := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) ((i' + 1) * (d' - i')))
  linear_combination Real.sqrt (((i' + 1) * (d' - i') : ℕ) : ℝ) * h₁ -
    Real.sqrt (((i + 1) * (d - i) : ℕ) : ℝ) * h₂ -
    (∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
      clebschGordan d₁ d₂ d i₁ i₂ i * clebschGordan d₁ d₂ d' i₁ i₂ i') * hA' +
    (∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
      clebschGordan d₁ d₂ d i₁ i₂ i * clebschGordan d₁ d₂ d' i₁ i₂ i') * hA

/-! ### Orthogonality in the coupled indices -/

/-- Coefficients of different weights `m = i - d / 2` and `m' = i' - d' / 2` are orthogonal. -/
private theorem sum_clebschGordan_mul_clebschGordan_of_ne {d₁ d₂ d d' i i' : ℕ}
    (hm : 2 * i + d' ≠ 2 * i' + d) :
    ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
      clebschGordan d₁ d₂ d i₁ i₂ i * clebschGordan d₁ d₂ d' i₁ i₂ i' = 0 :=
  sum_eq_zero fun i₁ _ ↦ sum_eq_zero fun i₂ _ ↦ by
    by_cases hm₁ : 2 * i + d₁ + d₂ = 2 * i₁ + 2 * i₂ + d
    · rw [clebschGordan_eq_zero_of_ne (i := i') (by omega), mul_zero]
    · rw [clebschGordan_eq_zero_of_ne hm₁, zero_mul]

/-- Coefficients of different spins `j ≠ j'` are orthogonal. -/
private theorem sum_clebschGordan_mul_clebschGordan_of_ne_left {d₁ d₂ d d' i i' : ℕ}
    (hd : d ≠ d') (hi : i ≤ d) (hi' : i' ≤ d') :
    ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
      clebschGordan d₁ d₂ d i₁ i₂ i * clebschGordan d₁ d₂ d' i₁ i₂ i' = 0 := by
  by_cases hm : 2 * i + d' = 2 * i' + d
  · -- At equal weights the two eigenvalues `j (j + 1) - m (m + 1)` differ.
    refine (mul_eq_zero.1 (sub_mul_sum_clebschGordan_mul d₁ d₂ d d' i i')).resolve_left
      (sub_ne_zero.2 fun heq ↦ hd ?_)
    rw [Nat.cast_inj] at heq
    zify [hi, hi'] at heq hm
    have h0 : ((i' : ℤ) - i) * (d + 1 + i' - i) = 0 := by linear_combination heq - (i' + 1) * hm
    rcases mul_eq_zero.1 h0 with h0 | h0 <;> omega
  · exact sum_clebschGordan_mul_clebschGordan_of_ne hm

/-- At the top weight of the admissible triple `(a + L, b + L, a + b)`, the coefficient at the
indices `(a + i, b + j)` with `i + j = L` is a single term of Racah's sum [Edmonds, (3.6.5)]; its
square is `(a + b + 1)! L! / (a + b + 1 + L)!` times `C(a + i, a) C(b + j, b)`. -/
private theorem mul_self_clebschGordan_top {a b L i j : ℕ} (hij : i + j = L) :
    clebschGordan (a + L) (b + L) (a + b) (a + i) (b + j) (a + b) *
        clebschGordan (a + L) (b + L) (a + b) (a + i) (b + j) (a + b) =
      ((a + b + 1).factorial * L.factorial / (a + b + 1 + L).factorial : ℝ) *
        (((a + i).choose a * (b + j).choose b : ℕ) : ℝ) := by
  have hT : IsTriad (a + L) (b + L) (a + b) :=
    isTriad_iff.2 ⟨by omega, by omega, by omega, ⟨a + b + L, by ring⟩⟩
  rw [clebschGordan_eq_sqrt_mul_clebschGordanTerm hT (by omega) (by omega) le_rfl (by omega)
      (z₀ := j) (by omega) fun z _ _ ↦ clebschGordanTerm_eq_zero (by omega),
    clebschGordanTerm_eq (a := i) (b := 0) (c := b) (e := a) (f := 0) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega),
    mul_mul_mul_comm, Real.mul_self_sqrt (clebschGordanPrefactor_pos _ _ _ _ _ _).le,
    div_mul_div_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    clebschGordanPrefactor_eq (a := L) (b := a) (c := b) (s := a + b + L) (by omega) (by omega)
      (by omega) (by omega),
    show a + L - (a + i) = j by omega, show b + L - (b + j) = i by omega, Nat.sub_self,
    Nat.cast_mul ((a + i).choose a), Nat.cast_add_choose, Nat.cast_add_choose,
    Nat.factorial_succ (a + b), show a + b + 1 + L = a + b + L + 1 by omega]
  push_cast [Nat.factorial_zero]
  field_simp

/-- At the top weight, the coefficients of the admissible triple `(a + L, b + L, a + b)` have
squared norm `1`. -/
private theorem sum_mul_self_clebschGordan_top (a b L : ℕ) :
    ∑ i₁ ∈ range (a + L + 1), ∑ i₂ ∈ range (b + L + 1),
      clebschGordan (a + L) (b + L) (a + b) i₁ i₂ (a + b) *
        clebschGordan (a + L) (b + L) (a + b) i₁ i₂ (a + b) = 1 := by
  -- The nonzero coefficients sit at `(a + i, b + j)` with `i + j = L`.
  calc _ = ∑ ij ∈ antidiagonal L,
        clebschGordan (a + L) (b + L) (a + b) (a + ij.1) (b + ij.2) (a + b) *
          clebschGordan (a + L) (b + L) (a + b) (a + ij.1) (b + ij.2) (a + b) := by
        rw [← sum_product' (range (a + L + 1)) (range (b + L + 1)) fun i₁ i₂ ↦
          clebschGordan (a + L) (b + L) (a + b) i₁ i₂ (a + b) *
            clebschGordan (a + L) (b + L) (a + b) i₁ i₂ (a + b)]
        refine (sum_of_injOn (fun ij : ℕ × ℕ ↦ (a + ij.1, b + ij.2)) ?_ ?_ ?_
          fun _ _ ↦ rfl).symm
        · intro x _ y _ hxy
          simp only [Prod.mk.injEq] at hxy
          exact Prod.ext (by omega) (by omega)
        · intro x hx
          simp only [mem_coe, mem_antidiagonal] at hx
          simp only [mem_coe, mem_product, mem_range]
          omega
        · intro x hx hnot
          rw [mem_product, mem_range, mem_range] at hx
          rw [clebschGordan_eq_zero_of_ne fun hm ↦ hnot ⟨(x.1 - a, x.2 - b), ?_, ?_⟩, zero_mul]
          · rw [mem_coe, mem_antidiagonal]; omega
          · exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    _ = ((a + b + 1).factorial * L.factorial / (a + b + 1 + L).factorial : ℝ) *
          ((a + b + 1 + L).choose (a + b + 1) : ℕ) := by
        rw [sum_congr rfl fun ij hij ↦ mul_self_clebschGordan_top (mem_antidiagonal.1 hij),
          ← mul_sum, ← Nat.cast_sum,
          Nat.sum_antidiagonal_choose_add_mul_choose_add, add_right_comm a b 1]
    _ = 1 := by
        rw [Nat.cast_add_choose]
        field_simp

/-- The squared norm of the coefficients of spin `j` and weight `m` does not depend on `m`: it is
the squared norm at the top weight `m = j`. -/
private theorem sum_mul_self_clebschGordan_eq_top {d₁ d₂ d : ℕ} (k : ℕ) {i : ℕ}
    (hk : i + k = d) :
    ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
        clebschGordan d₁ d₂ d i₁ i₂ i * clebschGordan d₁ d₂ d i₁ i₂ i =
      ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
        clebschGordan d₁ d₂ d i₁ i₂ d * clebschGordan d₁ d₂ d i₁ i₂ d := by
  induction k generalizing i with
  | zero => rw [← hk, add_zero]
  | succ k ih =>
    rw [← ih (i := i + 1) (by omega)]
    exact mul_left_cancel₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.mul_pos i.succ_pos
      (Nat.sub_pos_of_lt (by omega))))).ne' (sqrt_mul_sum_clebschGordan_mul d₁ d₂ d d i i)

/-- **Orthogonality in the coupled indices** [Edmonds, (3.5.4)]: for an admissible triple
`(j₁, j₂, j)` and `|m| ≤ j`,
`Σ_{m₁ m₂} (j₁ m₁ j₂ m₂ | j₁ j₂ j m) (j₁ m₁ j₂ m₂ | j₁ j₂ j' m') = δ_{j j'} δ_{m m'}`. -/
theorem sum_clebschGordan_mul_clebschGordan {d₁ d₂ d d' i i' : ℕ} (h : IsTriad d₁ d₂ d)
    (hi : i ≤ d) :
    ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1),
        clebschGordan d₁ d₂ d i₁ i₂ i * clebschGordan d₁ d₂ d' i₁ i₂ i' =
      if d = d' ∧ i = i' then 1 else 0 := by
  split_ifs with hdi
  · obtain ⟨rfl, rfl⟩ := hdi
    rw [sum_mul_self_clebschGordan_eq_top (d - i) (Nat.add_sub_cancel' hi)]
    obtain ⟨hle, h₁, h₂, r, hr⟩ := isTriad_iff.1 h
    obtain ⟨L, a, b, rfl, rfl, rfl⟩ : ∃ L a b, d₁ = a + L ∧ d₂ = b + L ∧ d = a + b :=
      ⟨(d₁ + d₂ - d) / 2, d₁ - (d₁ + d₂ - d) / 2, d₂ - (d₁ + d₂ - d) / 2, by omega, by omega,
        by omega⟩
    exact sum_mul_self_clebschGordan_top a b L
  · by_cases hi' : i' ≤ d'
    · by_cases hd : d = d'
      · exact sum_clebschGordan_mul_clebschGordan_of_ne fun hm ↦ hdi ⟨hd, by omega⟩
      · exact sum_clebschGordan_mul_clebschGordan_of_ne_left hd hi hi'
    · exact sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by
        rw [clebschGordan_eq_zero_of_lt (not_le.1 hi'), mul_zero]

/-! ### Orthogonality in the product indices -/

/-- **Orthogonality in the product indices** [Edmonds, (3.5.3)]: for `|m₁| ≤ j₁` and `|m₂| ≤ j₂`,
`Σ_{j m} (j₁ m₁ j₂ m₂ | j₁ j₂ j m) (j₁ m₁' j₂ m₂' | j₁ j₂ j m) = δ_{m₁ m₁'} δ_{m₂ m₂'}`, the sum
over all `j ≤ j₁ + j₂` and `|m| ≤ j`. -/
theorem sum_clebschGordan_mul_clebschGordan_right {d₁ d₂ i₁ i₂ i₁' i₂' : ℕ} (h₁ : i₁ ≤ d₁)
    (h₂ : i₂ ≤ d₂) :
    ∑ d ∈ range (d₁ + d₂ + 1), ∑ i ∈ range (d + 1),
        clebschGordan d₁ d₂ d i₁ i₂ i * clebschGordan d₁ d₂ d i₁' i₂' i =
      if i₁ = i₁' ∧ i₂ = i₂' then 1 else 0 := by
  by_cases h' : i₁' ≤ d₁ ∧ i₂' ≤ d₂
  swap
  · -- Out of range, both sides vanish.
    rw [ite_eq_right (by omega)]
    refine sum_eq_zero fun d _ ↦ sum_eq_zero fun i _ ↦ ?_
    rcases not_and_or.1 h' with h' | h'
    · rw [clebschGordan_eq_zero_of_lt_left (not_le.1 h'), mul_zero]
    · rw [clebschGordan_eq_zero_of_lt_right (not_le.1 h'), mul_zero]
  -- The matrix with rows the admissible `(j, m)` and columns the `(m₁, m₂)` is square, and its
  -- rows are orthonormal, so its columns are orthonormal.
  let S : Finset (Σ _ : ℕ, ℕ) :=
    ((range (d₁ + d₂ + 1)).filter (IsTriad d₁ d₂)).sigma fun d ↦ range (d + 1)
  let B : Finset (ℕ × ℕ) := range (d₁ + 1) ×ˢ range (d₂ + 1)
  let M : Matrix S B ℝ := Matrix.of fun x y ↦
    clebschGordan d₁ d₂ x.val.fst y.val.1 y.val.2 x.val.snd
  have hcard : Fintype.card S = Fintype.card B := by
    rw [Fintype.card_coe, Fintype.card_coe, card_sigma, card_product]
    simp only [card_range]
    exact sum_isTriad_succ d₁ d₂
  have hM : M * M.transpose = 1 := by
    ext ⟨⟨d, i⟩, hx⟩ ⟨⟨d', i'⟩, hy⟩
    simp only [S, mem_sigma, mem_filter, mem_range] at hx hy
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, M, Matrix.of_apply]
    rw [sum_coe_sort B (fun z ↦ clebschGordan d₁ d₂ d z.1 z.2 i *
      clebschGordan d₁ d₂ d' z.1 z.2 i'), sum_product,
      sum_clebschGordan_mul_clebschGordan hx.1.2 (by omega)]
    simp
  have hM' := congrFun (congrFun ((Matrix.mul_eq_one_comm_of_card_eq _ _ _ hcard).1 hM)
    ⟨(i₁, i₂), by simp only [B, mem_product, mem_range]; omega⟩)
    ⟨(i₁', i₂'), by simp only [B, mem_product, mem_range]; omega⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at hM'
  simp only [Matrix.transpose_apply, M, Matrix.of_apply] at hM'
  rw [sum_coe_sort S (fun x ↦ clebschGordan d₁ d₂ x.1 i₁ i₂ x.2 *
    clebschGordan d₁ d₂ x.1 i₁' i₂' x.2), sum_sigma, sum_filter] at hM'
  rw [← sum_congr rfl fun d _ ↦ ?_]
  · convert hM' using 1
    simp [Prod.ext_iff]
  · split_ifs with hd
    · rfl
    · exact (sum_eq_zero fun i _ ↦ by
        rw [clebschGordan_eq_zero_of_not_isTriad hd, zero_mul]).symm

end TauCeti.SU2
