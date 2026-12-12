/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Online.Perceptron.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# The perceptron hinge-loss bound

The perceptron can be compared with any vector `u`, even when the examples are not separable.
Let `M` count its updates and let `L` sum the hinge losses `max 0 (1 - y t * ⟪u, x t⟫)` on those
update rounds. If the labels have absolute value at most one and the instances have norm at
most `R`, then `M ≤ L + R * ‖u‖ * √L + R ^ 2 * ‖u‖ ^ 2`.

`card_perceptronUpdates_le_hinge_of_forall_mem` needs only a bound on the norms of the update
vectors `y t • x t`, and only at update rounds. `card_perceptronUpdates_le_hinge` gives the
usual version with bounds on labels and instances in every round. Neither result assumes
`R ≥ 0`: if there are no update rounds, the bound holds for every real `R`.

The progress estimate `card_perceptronUpdates_sub_hinge_le_inner` compares the number of
updates minus their hinge losses with the inner product of `u` and the final weight.
Together with the norm estimate for the perceptron weights, it yields the loss bound without
any dimension or completeness assumption on the real inner product space.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014), §21.4, Theorem 21.16.
-/

public section

open Finset
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {x : ℕ → E} {y : ℕ → ℝ}

/-- The number of perceptron updates minus the hinge losses of `u` on those rounds is at most
its inner product with the final weight. This holds for arbitrary real labels. -/
theorem card_perceptronUpdates_sub_hinge_le_inner (u : E) (T : ℕ) :
    (#(perceptronUpdates x y T) : ℝ) -
        ∑ t ∈ perceptronUpdates x y T, max 0 (1 - y t * ⟪u, x t⟫) ≤
      ⟪u, perceptronWeight x y T⟫ := by
  rw [perceptronWeight_eq_sum, inner_sum]
  have hsum := sum_le_sum (s := perceptronUpdates x y T)
    (f := fun t ↦ 1 - max 0 (1 - y t * ⟪u, x t⟫))
    (g := fun t ↦ ⟪u, y t • x t⟫) fun t _ ↦ by
      rw [real_inner_smul_right]
      linarith [le_max_right 0 (1 - y t * ⟪u, x t⟫)]
  simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] using hsum

/-- The perceptron hinge-loss bound, with hypotheses only on the update vectors at update
rounds. Here `L` is the sum of the hinge losses of `u` on those rounds; labels may be arbitrary
reals, provided the update vectors have norm at most `R`. -/
theorem card_perceptronUpdates_le_hinge_of_forall_mem {T : ℕ} {R : ℝ} (u : E)
    (hR : ∀ t ∈ perceptronUpdates x y T, ‖y t • x t‖ ≤ R) :
    let L := ∑ t ∈ perceptronUpdates x y T, max 0 (1 - y t * ⟪u, x t⟫)
    (#(perceptronUpdates x y T) : ℝ) ≤ L + R * ‖u‖ * Real.sqrt L + R ^ 2 * ‖u‖ ^ 2 := by
  classical
  dsimp only
  set S := perceptronUpdates x y T
  set L := ∑ t ∈ S, max 0 (1 - y t * ⟪u, x t⟫)
  by_cases hS : S = ∅
  · simp only [L, hS, card_empty, Nat.cast_zero, sum_empty, Real.sqrt_zero, mul_zero, zero_add]
    positivity
  obtain ⟨t, ht⟩ := ne_empty_iff_nonempty.mp hS
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans (hR t ht)
  have hL : 0 ≤ L := sum_nonneg fun t _ ↦ le_max_left _ _
  have hM : 0 ≤ (#S : ℝ) := Nat.cast_nonneg _
  have hw : ‖perceptronWeight x y T‖ ≤ R * Real.sqrt (#S : ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR₀ (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hM]
    exact norm_perceptronWeight_sq_le hR
  set b := R * ‖u‖
  have hb : 0 ≤ b := mul_nonneg hR₀ (norm_nonneg _)
  have hprogress := card_perceptronUpdates_sub_hinge_le_inner (x := x) (y := y) u T
  have h : (#S : ℝ) ≤ L + b * Real.sqrt (#S : ℝ) := by
    nlinarith [real_inner_le_norm u (perceptronWeight x y T),
      mul_le_mul_of_nonneg_left hw (norm_nonneg u)]
  -- Solve the quadratic inequality for the square root of the update count.
  have hs : Real.sqrt (#S : ℝ) ≤ b + Real.sqrt L := by
    by_contra hs
    have hpos : 0 < Real.sqrt (#S : ℝ) - b - Real.sqrt L := by linarith
    have hsum : 0 < Real.sqrt (#S : ℝ) + Real.sqrt L := by
      linarith [Real.sqrt_nonneg L]
    nlinarith [Real.sq_sqrt hM, Real.sq_sqrt hL, mul_pos hpos hsum,
      mul_nonneg hb (Real.sqrt_nonneg L)]
  calc (#S : ℝ) ≤ L + b * Real.sqrt (#S : ℝ) := h
    _ ≤ L + b * (b + Real.sqrt L) := by gcongr
    _ = L + R * ‖u‖ * Real.sqrt L + R ^ 2 * ‖u‖ ^ 2 := by dsimp [b]; ring

/-- **The perceptron hinge-loss bound.** If labels have absolute value at most one (in
particular, if they are `±1`) and instances have norm at most `R`, the number of updates is at
most `L + R * ‖u‖ * √L + R ^ 2 * ‖u‖ ^ 2` for any comparison vector `u`, where `L` sums its
hinge losses on the update rounds. No separability assumption is needed. -/
theorem card_perceptronUpdates_le_hinge {T : ℕ} {R : ℝ} (u : E)
    (hy : ∀ t < T, |y t| ≤ 1) (hR : ∀ t < T, ‖x t‖ ≤ R) :
    let L := ∑ t ∈ perceptronUpdates x y T, max 0 (1 - y t * ⟪u, x t⟫)
    (#(perceptronUpdates x y T) : ℝ) ≤ L + R * ‖u‖ * Real.sqrt L + R ^ 2 * ‖u‖ ^ 2 := by
  refine card_perceptronUpdates_le_hinge_of_forall_mem u fun t ht ↦ ?_
  have ht := (mem_perceptronUpdates.mp ht).1
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hy t ht)).trans (hR t ht)

-- The zero comparison vector has hinge loss one at each update round.
example (T : ℕ) :
    (∑ t ∈ perceptronUpdates x y T, max 0 (1 - y t * ⟪(0 : E), x t⟫)) =
      (#(perceptronUpdates x y T) : ℝ) := by
  simp

-- Alternating labels on a repeated instance give four updates, although no separator exists.
example : perceptronUpdates (fun _ ↦ (1 : ℝ)) (fun t ↦ (-1 : ℝ) ^ t) 4 = range 4 := by
  ext t
  simp only [mem_perceptronUpdates, mem_range]
  constructor
  · exact And.left
  · intro ht
    have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> norm_num [perceptronWeight_succ]

-- Against the comparison vector one, the losses on these rounds are zero, two, zero, two.
example : (∑ t ∈ perceptronUpdates (fun _ ↦ (1 : ℝ)) (fun t ↦ (-1 : ℝ) ^ t) 4,
    max 0 (1 - (-1 : ℝ) ^ t * ⟪(1 : ℝ), (1 : ℝ)⟫)) = 4 := by
  norm_num [perceptronWeight_succ]

end TauCeti
