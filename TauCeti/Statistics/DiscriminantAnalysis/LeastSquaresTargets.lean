/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.FiniteMean

/-!
# Coded targets for Fisher's least-squares discriminant

A sample `x : κ → E` of `n` points is split into two groups by labels `g : κ → Bool`, with `n₁`
points labelled `true`, `n₀` labelled `false`, and group means `m₁`, `m₀` (the
`TauCeti.finiteMean` of each group, `0` for an empty group). Least squares recovers Fisher's
linear discriminant when the targets are coded as `tᵢ = n / n₁` for the label `true` and
`tᵢ = -n / n₀` for `false`. This file records the two facts about these targets that enter the
centred normal equations of that fit:

* `sum_cond_div_card_smul`: `∑ᵢ tᵢ • xᵢ = n • (m₁ - m₀)`, with no hypothesis;
* `sum_cond_div_card`: `∑ᵢ tᵢ = 0` when both groups are nonempty, so the targets have mean `0`
  (`finiteMean_cond_div_card`) and the centred sum `∑ᵢ tᵢ • (xᵢ - m)` about the overall mean `m`
  is again `n • (m₁ - m₀)` (`sum_cond_div_card_smul_sub_finiteMean`).

The other three need both groups nonempty. If the sample is nonempty and every point is labelled
`true`, the targets are all `n / n = 1`, whose sum is `n`, not `0`.

## References

* C. M. Bishop, *Pattern Recognition and Machine Learning* (2006), §4.1.5, pp. 189–190.
-/

public section

open Finset

namespace TauCeti.Statistics.DiscriminantAnalysis

variable {R E κ : Type*} [Field R] [AddCommGroup E] [Module R E] [Fintype κ]

variable (R) in
/-- **Coded targets against the points.** For the targets `n / n₁` on the group labelled `true`
and `-n / n₀` on the group labelled `false`, the target-weighted sum of the points is `n` times
the difference of the group means. No group needs to be nonempty: an empty group has mean `0`,
and its target `n / 0 = 0` contributes nothing. -/
theorem sum_cond_div_card_smul (g : κ → Bool) (x : κ → E) :
    ∑ i, cond (g i) ((Fintype.card κ : R) / Fintype.card {i // g i = true})
        (-(Fintype.card κ : R) / Fintype.card {i // g i = false}) • x i =
      (Fintype.card κ : R) • (finiteMean R (fun i : {i // g i = true} ↦ x i) -
        finiteMean R (fun i : {i // g i = false} ↦ x i)) := by
  have hg (b : Bool) (i : {i // g i = b}) : g i = b := i.property
  rw [← Fintype.sum_fiberwise g, Fintype.sum_bool]
  simp only [hg, Bool.cond_true, Bool.cond_false, ← smul_sum, finiteMean_eq_inv_smul_sum]
  match_scalars <;> ring

variable [CharZero R]

variable (R) in
/-- **The coded targets sum to zero.** When both groups are nonempty, the targets `n / n₁` on
the group labelled `true` and `-n / n₀` on the group labelled `false` sum to `0`. -/
theorem sum_cond_div_card (g : κ → Bool) [Nonempty {i // g i = true}]
    [Nonempty {i // g i = false}] :
    ∑ i, cond (g i) ((Fintype.card κ : R) / Fintype.card {i // g i = true})
        (-(Fintype.card κ : R) / Fintype.card {i // g i = false}) = 0 := by
  have hg (b : Bool) (i : {i // g i = b}) : g i = b := i.property
  have h₁ : (Fintype.card {i // g i = true} : R) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h₀ : (Fintype.card {i // g i = false} : R) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← Fintype.sum_fiberwise g, Fintype.sum_bool]
  simp only [hg, Bool.cond_true, Bool.cond_false, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

variable (R) in
/-- When both groups are nonempty, the coded targets `n / n₁` and `-n / n₀` have mean `0`. -/
theorem finiteMean_cond_div_card (g : κ → Bool) [Nonempty {i // g i = true}]
    [Nonempty {i // g i = false}] :
    finiteMean R (fun i ↦ cond (g i) ((Fintype.card κ : R) / Fintype.card {i // g i = true})
        (-(Fintype.card κ : R) / Fintype.card {i // g i = false})) = 0 := by
  rw [finiteMean_eq_inv_smul_sum, sum_cond_div_card, smul_zero]

variable (R) in
/-- **Coded targets against the centred points.** When both groups are nonempty, the
target-weighted sum of the deviations `xᵢ - m` from the overall mean `m` is `n` times the
difference of the group means. This is the right-hand side of the centred normal equation of
Fisher's least-squares discriminant. -/
theorem sum_cond_div_card_smul_sub_finiteMean (g : κ → Bool) [Nonempty {i // g i = true}]
    [Nonempty {i // g i = false}] (x : κ → E) :
    ∑ i, cond (g i) ((Fintype.card κ : R) / Fintype.card {i // g i = true})
        (-(Fintype.card κ : R) / Fintype.card {i // g i = false}) • (x i - finiteMean R x) =
      (Fintype.card κ : R) • (finiteMean R (fun i : {i // g i = true} ↦ x i) -
        finiteMean R (fun i : {i // g i = false} ↦ x i)) := by
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, sum_cond_div_card, zero_smul, sub_zero,
    sum_cond_div_card_smul]

end TauCeti.Statistics.DiscriminantAnalysis
