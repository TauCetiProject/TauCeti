/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Adams
public import TauCeti.RingTheory.LambdaRing.Gamma.Basic
import TauCeti.Data.Nat.Choose.Sum
import TauCeti.RingTheory.LambdaRing.Binomial

/-!
# The λ- and Adams operations on the first γ-graded quotient

Let `Λ` be a pre-λ structure on a commutative ring `R` and `I` an ideal of `R`, with γ-filtration
`Fⁿ` (`TauCeti.PreLambdaStructure.gammaFiltration`). Modulo `F²`, the λ- and Adams operations act
on the elements of `I` by integers:

```text
λᵏ x ≡ (-1)^(k-1) x  (k ≥ 1),        ψᵏ x ≡ k x        (mod F²),
```

written with the sign `(-1)^(k+1)` to avoid truncated subtraction. Neither congruence needs `Λ`
to be special or `I` to be a λ-ideal.

If moreover `1` is a line element, the λ-operations of a translate `x + n` by an integer `n ≥ 1`
follow: `λᵏ (x + n) ≡ (n choose k) + (n - 1 choose k - 1) x`. For `k = n` this is `1 + x`.

When `I` is the kernel of an augmentation, `F¹ = I`
(`TauCeti.PreLambdaStructure.gammaFiltration_one`), so the congruences describe the operations on
the first γ-graded quotient `F¹/F²`. For `K₀` of a commutative ring with its rank augmentation,
that quotient is the Picard group, on which `λᵏ` therefore acts by `(-1)^(k-1)` and `ψᵏ` by `k`.

## Main results

* `TauCeti.PreLambdaStructure.lambda_sub_neg_one_pow_mul_mem_gammaFiltration_two`:
  `λᵏ x - (-1)^(k+1) x ∈ F²` for `x ∈ I` and `k ≥ 1`.
* `TauCeti.PreLambdaStructure.lambda_add_natCast_sub_mem_gammaFiltration_two`:
  `λᵏ (x + n) - ((n choose k) + (n - 1 choose k - 1) x) ∈ F²` for `x ∈ I` and `k, n ≥ 1`, when
  `1` is a line element.
* `TauCeti.PreLambdaStructure.adams_sub_natCast_mul_mem_gammaFiltration_two`:
  `ψᵏ x - k x ∈ F²` for `x ∈ I`.
* `TauCeti.PreLambdaStructure.lambda_mem_gammaFiltration_one`,
  `TauCeti.PreLambdaStructure.adams_mem_gammaFiltration_one`: `λᵏ x` (for `k ≥ 1`) and `ψᵏ x` lie
  in `F¹` for `x ∈ I`.

## References

* C. A. Weibel, *The K-book*, §II.4, the γ-filtration and its first graded quotient.
-/

public section

open Finset

namespace TauCeti

namespace PreLambdaStructure

variable {R : Type*} [CommRing R] (Λ : PreLambdaStructure R) {I : Ideal R} {x : R}

/-- An element congruent modulo `F²` to a multiple of an element of `I` lies in `F¹`. -/
private theorem mem_gammaFiltration_one_of_sub_mul_mem {y c : R} (hx : x ∈ I)
    (h : y - c * x ∈ Λ.gammaFiltration I 2) : y ∈ Λ.gammaFiltration I 1 := by
  rw [← sub_add_cancel y (c * x)]
  exact Ideal.add_mem _ (gammaFiltration_antitone one_le_two h)
    (Ideal.mul_mem_left _ _ (le_gammaFiltration_one hx))

/-- **The λ-operations on the first γ-graded quotient**: `λᵏ x ≡ (-1)^(k-1) x` modulo `F²` for
`x ∈ I` and `k ≥ 1`. -/
theorem lambda_sub_neg_one_pow_mul_mem_gammaFiltration_two (hx : x ∈ I) {k : ℕ} (hk : k ≠ 0) :
    Λ.lambda k x - (-1) ^ (k + 1) * x ∈ Λ.gammaFiltration I 2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  -- `γⁿ⁺¹ x = ∑ j ≤ n, (n choose j) λʲ⁺¹ x` lies in `Fⁿ⁺¹ ⊆ F²`. By induction its terms with
  -- `j < n` are congruent to `(n choose j) (-1)ʲ x`, and these sum to `-(-1)ⁿ x` because the
  -- alternating sum of the `(n choose j)` over `j ≤ n` vanishes.
  have hγ : ∑ j ∈ range (n + 1), (n.choose j : R) * Λ.lambda (j + 1) x ∈
      Λ.gammaFiltration I 2 := by
    rw [← gamma_lambda_succ]
    exact gammaFiltration_antitone (by omega) (gamma_lambda_mem_gammaFiltration hx (n + 1))
  have hsum : ∑ j ∈ range n, (n.choose j : R) * (Λ.lambda (j + 1) x - (-1) ^ (j + 1 + 1) * x) ∈
      Λ.gammaFiltration I 2 :=
    Ideal.sum_mem _ fun j hj ↦
      Ideal.mul_mem_left _ _ (ih (j + 1) (by rw [mem_range] at hj; omega) j.succ_ne_zero)
  have hexp : ∑ j ∈ range n, (n.choose j : R) * (Λ.lambda (j + 1) x - (-1) ^ (j + 1 + 1) * x) =
      ∑ j ∈ range n, (n.choose j : R) * Λ.lambda (j + 1) x -
        (∑ j ∈ range n, (-1 : R) ^ j * n.choose j) * x := by
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  -- `∑ j ≤ n, (-1)ʲ (n choose j) = 0` in `R`; then split off the terms `j = n` of this sum and
  -- of `hγ`, where `n choose n = 1`.
  have halt := congrArg (Int.cast : ℤ → R) (Int.alternating_sum_range_choose_of_ne hn)
  push_cast [sum_range_succ, Nat.choose_self] at halt hγ
  convert Ideal.sub_mem _ hγ hsum using 1
  rw [hexp]
  linear_combination (-x) * halt

/-- `λᵏ x ∈ F¹` for `x ∈ I` and `k ≥ 1`. -/
theorem lambda_mem_gammaFiltration_one (hx : x ∈ I) {k : ℕ} (hk : k ≠ 0) :
    Λ.lambda k x ∈ Λ.gammaFiltration I 1 :=
  Λ.mem_gammaFiltration_one_of_sub_mul_mem hx
    (Λ.lambda_sub_neg_one_pow_mul_mem_gammaFiltration_two hx hk)

/-- **The λ-operations on translates of `I`, modulo `F²`**: if `1` is a line element, then
`λᵏ (x + n) ≡ (n choose k) + (n - 1 choose k - 1) x` for `x ∈ I` and natural numbers
`k, n ≥ 1`. -/
theorem lambda_add_natCast_sub_mem_gammaFiltration_two (h : Λ.IsLine 1) (hx : x ∈ I) {k n : ℕ}
    (hk : k ≠ 0) (hn : n ≠ 0) :
    Λ.lambda k (x + n) - (n.choose k + (n - 1).choose (k - 1) * x) ∈ Λ.gammaFiltration I 2 := by
  have hsum := Ideal.sum_mem _ fun i (_ : i ∈ range k) ↦ Ideal.mul_mem_left _
    (n.choose (k - (i + 1)) : R)
    (Λ.lambda_sub_neg_one_pow_mul_mem_gammaFiltration_two hx i.succ_ne_zero)
  have hZ := congrArg (Int.cast : ℤ → R) (Int.sum_range_neg_one_pow_mul_choose_sub hn hk)
  push_cast at hZ
  convert hsum using 1
  rw [lambda_add_natCast_of_isLine_one h, ← hZ, sum_mul, add_sub_add_left_eq_sub,
    ← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by rw [Nat.succ_eq_add_one]; ring

/-- **The Adams operations on the first γ-graded quotient**: `ψᵏ x ≡ k x` modulo `F²` for
`x ∈ I`. -/
theorem adams_sub_natCast_mul_mem_gammaFiltration_two (hx : x ∈ I) (k : ℕ) :
    Λ.adams k x - k * x ∈ Λ.gammaFiltration I 2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  -- In Newton's recurrence `ψᵏ x = ∑_{0 < i < k} (-1)^(i+1) λⁱ x ψᵏ⁻ⁱ x + (-1)^(k+1) k λᵏ x`, the
  -- products lie in `F¹ F¹ ⊆ F²` (by induction `ψᵏ⁻ⁱ x ∈ F¹`), and the last term is congruent
  -- to `k x`.
  have hsum : ∑ i ∈ Ico 1 k, (-1) ^ (i + 1) * Λ.lambda i x * Λ.adams (k - i) x ∈
      Λ.gammaFiltration I 2 :=
    Ideal.sum_mem _ fun i hi ↦ by
      rw [mem_Ico] at hi
      exact gammaFiltration_mul_le 1 1 (Ideal.mul_mem_mul
        (Ideal.mul_mem_left _ _ (Λ.lambda_mem_gammaFiltration_one hx (by omega)))
        (Λ.mem_gammaFiltration_one_of_sub_mul_mem hx (ih (k - i) (by omega))))
  have hlast := Ideal.mul_mem_left _ ((-1 : R) ^ (k + 1) * k)
    (Λ.lambda_sub_neg_one_pow_mul_mem_gammaFiltration_two hx hk)
  have hsq : (-1 : R) ^ (k + 1) * (-1) ^ (k + 1) = 1 :=
    (pow_add _ _ _).symm.trans (Even.neg_one_pow ⟨k + 1, rfl⟩)
  rw [adams_eq_sum]
  convert Ideal.add_mem _ hsum hlast using 1
  linear_combination ((k : R) * x) * hsq

/-- `ψᵏ x ∈ F¹` for `x ∈ I`. -/
theorem adams_mem_gammaFiltration_one (hx : x ∈ I) (k : ℕ) :
    Λ.adams k x ∈ Λ.gammaFiltration I 1 :=
  Λ.mem_gammaFiltration_one_of_sub_mul_mem hx (Λ.adams_sub_natCast_mul_mem_gammaFiltration_two hx k)

end PreLambdaStructure

end TauCeti
