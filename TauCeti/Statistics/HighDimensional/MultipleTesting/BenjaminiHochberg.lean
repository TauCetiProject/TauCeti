/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.HighDimensional.MultipleTesting.StepUp

/-!
# The Benjamini–Hochberg count

For p-values `p : Fin m → ℝ` and a level `α`, the Benjamini–Hochberg count is the largest
`k ≤ m` such that at least `k` of the p-values are at most `k α / m` (Dickhaus, Def 5.6). The
Benjamini–Hochberg procedure rejects the hypotheses whose p-values are at most `k α / m` for this
`k`. It is the step-up count `TauCeti.stepUpCount` for `β(k) = k`, and its basic properties are
read off from the step-up procedure.

## Main definitions

* `TauCeti.benjaminiHochbergCount p α`: the Benjamini–Hochberg count.

## Main results

* `TauCeti.benjaminiHochbergCount_le`: the count is at most `m`.
* `TauCeti.benjaminiHochbergCount_comp_perm`: the count does not depend on the order of the
  p-values.
* `TauCeti.le_benjaminiHochbergCount`, `TauCeti.benjaminiHochbergCount_le_iff`: lower bounds
  from a qualifying `k`, and upper bounds from the failure of every larger `j`.
* `TauCeti.benjaminiHochbergCount_right_monotone`: the count is monotone in `α`.
* `TauCeti.benjaminiHochbergCount_left_antitone`: the count is antitone in the p-values.
* `TauCeti.card_filter_eq_benjaminiHochbergCount`: for `0 ≤ α`, exactly `k` p-values are at
  most `k α / m`, where `k` is the count, so the procedure rejects exactly `k` hypotheses. For
  negative `α` there can be more.
* `TauCeti.stepUpCount_natCast`, `TauCeti.stepUpRejections_natCast`: for `β(k) = k` the step-up
  count is the Benjamini–Hochberg count and, for `α ≥ 0`, the rejection set is
  `{i | p i ≤ k α / m}`, with `k` the count.

## References

* T. Dickhaus, *Simultaneous Statistical Inference*, Springer, 2014, Def 5.6 (p. 80).

The definition is adapted from the lean-CKSD project (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Nonparametric/Basic.lean`, and is now stated as the case `β(k) = k` of
`TauCeti.stepUpCount`; the proofs are new.
-/

public section

open Finset

namespace TauCeti

variable {m : ℕ}

/-- The Benjamini–Hochberg count of the p-values `p` at level `α`: the largest `k ≤ m` such that
at least `k` of the p-values are at most `k α / m`. It is `0` when no `k ≥ 1` qualifies. -/
noncomputable def benjaminiHochbergCount (p : Fin m → ℝ) (α : ℝ) : ℕ :=
  stepUpCount (fun k ↦ (k : ℝ)) α p

/-- For `β(k) = k` the step-up count is the Benjamini–Hochberg count. -/
theorem stepUpCount_natCast (α : ℝ) (p : Fin m → ℝ) :
    stepUpCount (fun k ↦ (k : ℝ)) α p = benjaminiHochbergCount p α :=
  (rfl)

/-- The Benjamini–Hochberg count is the largest qualifying `k ≤ m`. -/
theorem benjaminiHochbergCount_def (p : Fin m → ℝ) (α : ℝ) :
    benjaminiHochbergCount p α = Nat.findGreatest (fun k ↦ k ≤ #{i | p i ≤ k * α / m}) m := by
  simp only [← stepUpCount_natCast, stepUpCount_def, mul_comm α]

/-- Every `k` such that at least `k` p-values are at most `k α / m` is at most the
Benjamini–Hochberg count. -/
theorem le_benjaminiHochbergCount (p : Fin m → ℝ) (α : ℝ) {k : ℕ}
    (h : k ≤ #{i | p i ≤ k * α / m}) : k ≤ benjaminiHochbergCount p α :=
  le_stepUpCount _ α p (by simpa only [mul_comm α] using h)

/-- The Benjamini–Hochberg count is at most the number of p-values. -/
@[grind! .]
theorem benjaminiHochbergCount_le (p : Fin m → ℝ) (α : ℝ) : benjaminiHochbergCount p α ≤ m :=
  stepUpCount_le _ α p

/-- The Benjamini–Hochberg count of no p-values is `0`. -/
@[simp]
theorem benjaminiHochbergCount_fin_zero (p : Fin 0 → ℝ) (α : ℝ) : benjaminiHochbergCount p α = 0 :=
  Nat.le_zero.1 (benjaminiHochbergCount_le p α)

/-- The Benjamini–Hochberg count does not depend on the order of the p-values. -/
theorem benjaminiHochbergCount_comp_perm (p : Fin m → ℝ) (α : ℝ) (σ : Equiv.Perm (Fin m)) :
    benjaminiHochbergCount (p ∘ σ) α = benjaminiHochbergCount p α := by
  rw [benjaminiHochbergCount_def, benjaminiHochbergCount_def]
  congr 1
  funext k
  rw [card_equiv σ (t := {i | p i ≤ k * α / m}) fun i ↦ by simp]

/-- At least `k` p-values are at most `k α / m`, where `k` is the Benjamini–Hochberg count. -/
@[grind! .]
theorem benjaminiHochbergCount_le_card_filter (p : Fin m → ℝ) (α : ℝ) :
    benjaminiHochbergCount p α ≤ #{i | p i ≤ benjaminiHochbergCount p α * α / m} := by
  rw [← stepUpCount_natCast]
  simpa only [mul_comm α] using stepUpCount_le_card_filter _ α p

/-- The Benjamini–Hochberg count is at most `k` iff every `j > k` fails to qualify: fewer than
`j` p-values are at most `j α / m`. -/
theorem benjaminiHochbergCount_le_iff (p : Fin m → ℝ) (α : ℝ) {k : ℕ} :
    benjaminiHochbergCount p α ≤ k ↔ ∀ j, k < j → #{i | p i ≤ j * α / m} < j := by
  rw [← stepUpCount_natCast]
  simpa only [mul_comm α] using stepUpCount_le_iff _ α p

/-- The Benjamini–Hochberg count is monotone in the level `α`. -/
theorem benjaminiHochbergCount_right_monotone (p : Fin m → ℝ) :
    Monotone (benjaminiHochbergCount p) := by
  intro α α' hαα'
  rw [benjaminiHochbergCount_def, benjaminiHochbergCount_def]
  refine Nat.findGreatest_mono_left (fun k hk ↦
    hk.trans (card_le_card (monotone_filter_right _ fun i _ hi ↦ hi.trans ?_))) m
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hαα' (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

/-- The Benjamini–Hochberg count is antitone in the p-values. -/
theorem benjaminiHochbergCount_left_antitone (α : ℝ) :
    Antitone fun p : Fin m → ℝ ↦ benjaminiHochbergCount p α :=
  stepUpCount_antitone _ α

/-- For a nonnegative level `α`, exactly `k` p-values are at most `k α / m`, where `k` is the
Benjamini–Hochberg count: the Benjamini–Hochberg procedure rejects exactly `k` hypotheses. -/
theorem card_filter_eq_benjaminiHochbergCount (p : Fin m → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    #{i | p i ≤ benjaminiHochbergCount p α * α / m} = benjaminiHochbergCount p α := by
  rw [← stepUpCount_natCast]
  simpa only [mul_comm α] using
    card_filter_eq_stepUpCount Nat.mono_cast hα p

/-- For `β(k) = k` and `α ≥ 0`, the step-up procedure is the Benjamini–Hochberg procedure: it
rejects the hypotheses whose p-values are at most `K α / m`, where `K` is the Benjamini–Hochberg
count. -/
theorem stepUpRejections_natCast {α : ℝ} (hα : 0 ≤ α) (p : Fin m → ℝ) :
    stepUpRejections (fun k ↦ (k : ℝ)) α p =
      ({i | p i ≤ benjaminiHochbergCount p α * α / m} : Finset (Fin m)) := by
  rw [stepUpRejections_def, stepUpCount_natCast]
  split_ifs with h0
  · -- A p-value at most `0` would make `k = 1` qualify.
    refine (eq_empty_of_forall_notMem fun i hi ↦ ?_).symm
    rw [mem_filter, h0, Nat.cast_zero, zero_mul, zero_div] at hi
    have h1 : 1 ≤ #{j | p j ≤ (1 : ℕ) * α / m} :=
      card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, hi.2.trans
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hα) (Nat.cast_nonneg _))⟩⟩
    exact absurd (le_benjaminiHochbergCount p α h1) (by omega)
  · simp only [mul_comm α]

end TauCeti
