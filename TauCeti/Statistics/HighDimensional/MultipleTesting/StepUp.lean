/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import TauCeti.Data.Fintype.Card.FilterOrder
import TauCeti.MeasureTheory.MeasurableSpace.Finset

/-!
# Step-up procedures

We test `m` hypotheses with p-values `x : Fin m → ℝ`. For thresholds `α β(k) / m`, the step-up
count `K` is the largest `k ≤ m` such that at least `k` p-values are at most `α β(k) / m`
(`TauCeti.stepUpCount`), and the step-up procedure rejects the hypotheses whose p-values are at
most `α β(K) / m` when `K ≥ 1` (`TauCeti.stepUpRejections`). For `β(k) = k` this is the
Benjamini–Hochberg procedure (`TauCeti.benjaminiHochbergCount`).

## Main definitions

* `TauCeti.stepUpCount β α x`: the step-up count.
* `TauCeti.stepUpRejections β α x`: the rejection set of the step-up procedure.

## Main results

* `TauCeti.le_stepUpCount`, `TauCeti.stepUpCount_le_iff`: lower bounds from a qualifying `k`, and
  upper bounds from the failure of every larger `j`.
* `TauCeti.stepUpCount_antitone`: the count is antitone in the p-values.
* `TauCeti.card_filter_eq_stepUpCount`, `TauCeti.card_stepUpRejections`: for nondecreasing `β` and
  `α ≥ 0`, exactly `K` p-values are at most `α β(K) / m`, so the procedure rejects exactly `K`
  hypotheses.
* `TauCeti.mem_stepUpRejections`, `TauCeti.stepUpRejections_eq_empty_iff`: membership in the
  rejection set, and when it is empty.

## Implementation notes

The step-up count and its basic lemmas generalize the Benjamini–Hochberg count of
`TauCeti/Statistics/HighDimensional/MultipleTesting/BenjaminiHochberg.lean`, which is now defined
as the case `β(k) = k`. That definition is adapted from the lean-CKSD project
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Nonparametric/Basic.lean`.

## References

* T. Dickhaus, *Simultaneous Statistical Inference*, Springer, 2014, Def 5.6 (p. 80).
* C. Giraud, *Introduction to High-Dimensional Statistics*, 2nd ed., CRC Press, 2021, §10.2
  ((10.9), pp. 208–209).
-/

public section

open Finset

namespace TauCeti

variable {m : ℕ}

/-- The step-up count with thresholds `α β(k) / m`: the largest `k ≤ m` such that at least `k` of
the p-values `x` are at most `α β(k) / m`, and `0` when no `k ≥ 1` qualifies. -/
noncomputable def stepUpCount (β : ℕ → ℝ) (α : ℝ) (x : Fin m → ℝ) : ℕ :=
  Nat.findGreatest (fun k ↦ k ≤ #{i | x i ≤ α * β k / m}) m

/-- The step-up count is the largest qualifying `k ≤ m`. -/
theorem stepUpCount_def (β : ℕ → ℝ) (α : ℝ) (x : Fin m → ℝ) :
    stepUpCount β α x = Nat.findGreatest (fun k ↦ k ≤ #{i | x i ≤ α * β k / m}) m :=
  (rfl)

/-- The rejection set of the step-up procedure with thresholds `α β(k) / m`: the hypotheses whose
p-values are at most `α β(K) / m` for the step-up count `K`, and none when `K = 0`. -/
noncomputable def stepUpRejections (β : ℕ → ℝ) (α : ℝ) (x : Fin m → ℝ) : Finset (Fin m) :=
  if stepUpCount β α x = 0 then ∅
  else ({i | x i ≤ α * β (stepUpCount β α x) / m} : Finset (Fin m))

/-- The rejection set of the step-up procedure, unfolded. -/
theorem stepUpRejections_def (β : ℕ → ℝ) (α : ℝ) (x : Fin m → ℝ) :
    stepUpRejections β α x = if stepUpCount β α x = 0 then ∅
      else ({i | x i ≤ α * β (stepUpCount β α x) / m} : Finset (Fin m)) :=
  (rfl)

/-- A hypothesis is rejected by the step-up procedure iff the step-up count `K` is positive and
its p-value is at most `α β(K) / m`. -/
@[simp]
theorem mem_stepUpRejections {β : ℕ → ℝ} {α : ℝ} {x : Fin m → ℝ} {i : Fin m} :
    i ∈ stepUpRejections β α x ↔
      stepUpCount β α x ≠ 0 ∧ x i ≤ α * β (stepUpCount β α x) / m := by
  rw [stepUpRejections_def]
  split_ifs with h <;> simp [h]

/-- The step-up count is measurable in the p-values. -/
@[fun_prop]
theorem measurable_stepUpCount (β : ℕ → ℝ) (α : ℝ) :
    Measurable (stepUpCount (m := m) β α) := by
  unfold stepUpCount
  refine measurable_findGreatest fun k _ ↦ measurableSet_le measurable_const ?_
  exact univ.measurable_card_filter fun i _ ↦
    measurableSet_le (measurable_pi_apply i) measurable_const

/-- The step-up rejection set is measurable in the p-values. -/
@[fun_prop]
theorem measurable_stepUpRejections (β : ℕ → ℝ) (α : ℝ) :
    Measurable (stepUpRejections (m := m) β α) := by
  refine measurable_finset_iff.2 fun i ↦ ?_
  simp only [mem_stepUpRejections]
  have hK := measurable_stepUpCount (m := m) β α
  exact Measurable.and (hK.eq_const 0).not (Measurable.le' (measurable_pi_apply i)
      ((measurable_const.mul ((Measurable.of_discrete (f := β)).comp hK)).div_const _))

/-- The step-up count is at most the number of p-values. -/
@[grind! .]
theorem stepUpCount_le (β : ℕ → ℝ) (α : ℝ) (x : Fin m → ℝ) : stepUpCount β α x ≤ m :=
  Nat.findGreatest_le m

/-- The step-up count of no p-values is zero. -/
@[simp]
theorem stepUpCount_fin_zero (β : ℕ → ℝ) (α : ℝ) (x : Fin 0 → ℝ) : stepUpCount β α x = 0 :=
  Nat.le_zero.1 (stepUpCount_le β α x)

/-- Permuting the p-values preserves the step-up count. -/
theorem stepUpCount_comp_perm (β : ℕ → ℝ) (α : ℝ) (x : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    stepUpCount β α (x ∘ σ) = stepUpCount β α x := by
  rw [stepUpCount_def, stepUpCount_def]
  congr 1
  funext k
  rw [card_equiv σ (t := {i | x i ≤ α * β k / m}) fun i ↦ by simp]

/-- Every `k` such that at least `k` p-values are at most `α β(k) / m` is at most the step-up
count. -/
theorem le_stepUpCount (β : ℕ → ℝ) (α : ℝ) (x : Fin m → ℝ) {k : ℕ}
    (h : k ≤ #{i | x i ≤ α * β k / m}) : k ≤ stepUpCount β α x :=
  Nat.le_findGreatest (h.trans ((card_le_univ _).trans_eq (Fintype.card_fin m))) h

/-- At least `K` p-values are at most `α β(K) / m`, where `K` is the step-up count. -/
@[grind! .]
theorem stepUpCount_le_card_filter (β : ℕ → ℝ) (α : ℝ) (x : Fin m → ℝ) :
    stepUpCount β α x ≤ #{i | x i ≤ α * β (stepUpCount β α x) / m} :=
  Nat.findGreatest_spec (P := fun k ↦ k ≤ #{i | x i ≤ α * β k / m}) (Nat.zero_le m)
    (Nat.zero_le _)

/-- The step-up count is at most `k` iff every `j > k` fails to qualify: fewer than `j` p-values
are at most `α β(j) / m`. -/
theorem stepUpCount_le_iff (β : ℕ → ℝ) (α : ℝ) (x : Fin m → ℝ) {k : ℕ} :
    stepUpCount β α x ≤ k ↔ ∀ j, k < j → #{i | x i ≤ α * β j / m} < j := by
  refine ⟨fun h j hj ↦ lt_of_not_ge fun hq ↦ ?_, fun h ↦ le_of_not_gt fun hk ↦ ?_⟩
  · exact absurd ((le_stepUpCount β α x hq).trans h) (not_le.2 hj)
  · exact absurd (stepUpCount_le_card_filter β α x) (not_le.2 (h _ hk))

/-- A p-value at most the first threshold makes the step-up count positive. -/
theorem one_le_stepUpCount_of_le {β : ℕ → ℝ} {α : ℝ} {x : Fin m → ℝ} {i : Fin m}
    (hx : x i ≤ α * β 1 / m) : 1 ≤ stepUpCount β α x :=
  le_stepUpCount β α x (card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hx⟩⟩)

/-- For nondecreasing `β` and `0 ≤ α`, if both the old and new values of coordinate `i` are
at most `α * β k / m`, then updating that coordinate preserves the event that the step-up
count equals `k`. -/
theorem stepUpCount_update_eq_iff {β : ℕ → ℝ} (hβ : Monotone β) {α : ℝ} (hα : 0 ≤ α)
    {x : Fin m → ℝ} {i : Fin m} {y : ℝ} {k : ℕ} (hx : x i ≤ α * β k / m)
    (hy : y ≤ α * β k / m) :
    stepUpCount β α (Function.update x i y) = k ↔ stepUpCount β α x = k := by
  -- For `j ≥ k` the numbers of p-values at most `α β(j) / m` agree.
  have hcard {j : ℕ} (hj : k ≤ j) : #{l | Function.update x i y l ≤ α * β j / m} =
      #{l | x l ≤ α * β j / m} := by
    congr 1
    refine filter_congr fun l _ ↦ ?_
    rcases eq_or_ne l i with rfl | hl
    · have h : α * β k / m ≤ α * β j / m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hβ hj) hα) (Nat.cast_nonneg _)
      simp only [Function.update_self, hx.trans h, hy.trans h]
    · rw [Function.update_of_ne hl]
  have hle : stepUpCount β α (Function.update x i y) ≤ k ↔
      stepUpCount β α x ≤ k := by
    simp only [stepUpCount_le_iff]
    exact forall₂_congr fun j hj ↦ by rw [hcard hj.le]
  constructor <;> intro h
  · refine (hle.1 h.le).antisymm (le_stepUpCount _ α x ?_)
    have h1 := stepUpCount_le_card_filter β α (Function.update x i y)
    rwa [h, hcard le_rfl] at h1
  · refine (hle.2 h.le).antisymm (le_stepUpCount _ α _ ?_)
    have h1 := stepUpCount_le_card_filter β α x
    rwa [h, ← hcard le_rfl] at h1

/-- The step-up count is antitone in the p-values. -/
theorem stepUpCount_antitone (β : ℕ → ℝ) (α : ℝ) :
    Antitone (stepUpCount (m := m) β α) := fun _ _ hxy ↦
  Nat.findGreatest_mono_left (fun k hk ↦
    hk.trans (card_filter_le_card_filter_of_le hxy (p := (· ≤ α * β k / m)) antitone_le)) m

/-- For nonnegative `β`, the step-up count is monotone in the level. -/
theorem stepUpCount_monotone_level {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k) (x : Fin m → ℝ) :
    Monotone fun α ↦ stepUpCount β α x := by
  intro α α' hα
  refine Nat.findGreatest_mono_left (fun k hk ↦
    hk.trans (card_le_card (monotone_filter_right _ fun i _ hi ↦ hi.trans ?_))) m
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hα (hβ _)) (Nat.cast_nonneg _)

/-- For nondecreasing `β` and `α ≥ 0`, exactly `K` p-values are at most `α β(K) / m`, where `K` is
the step-up count. -/
theorem card_filter_eq_stepUpCount {β : ℕ → ℝ} (hβ : Monotone β) {α : ℝ} (hα : 0 ≤ α)
    (x : Fin m → ℝ) : #{i | x i ≤ α * β (stepUpCount β α x) / m} = stepUpCount β α x := by
  set k := stepUpCount β α x
  have hk : k ≤ #{i | x i ≤ α * β k / m} := stepUpCount_le_card_filter β α x
  refine le_antisymm ?_ hk
  -- The number `c` of p-values at most `α β(k) / m` qualifies itself, since `β k ≤ β c`.
  refine le_stepUpCount β α x (card_le_card (monotone_filter_right _ fun i _ hi ↦ hi.trans ?_))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hβ hk) hα) (Nat.cast_nonneg _)

/-- For nondecreasing `β` and nonnegative level, the threshold selects exactly the rejected
hypotheses, even when the step-up count is zero. -/
theorem stepUpRejections_eq_filter {β : ℕ → ℝ} (hβ : Monotone β) {α : ℝ} (hα : 0 ≤ α)
    (x : Fin m → ℝ) : stepUpRejections β α x =
      ({i | x i ≤ α * β (stepUpCount β α x) / m} : Finset (Fin m)) := by
  rw [stepUpRejections_def]
  split_ifs with h0
  · exact (card_eq_zero.1 ((card_filter_eq_stepUpCount hβ hα x).trans h0)).symm
  · rfl

/-- For nondecreasing `β` and `α ≥ 0`, the step-up procedure rejects exactly `K` hypotheses,
where `K` is the step-up count. -/
theorem card_stepUpRejections {β : ℕ → ℝ} (hβ : Monotone β) {α : ℝ} (hα : 0 ≤ α)
    (x : Fin m → ℝ) : #(stepUpRejections β α x) = stepUpCount β α x := by
  rw [stepUpRejections_eq_filter hβ hα, card_filter_eq_stepUpCount hβ hα]

/-- The step-up procedure rejects nothing iff the step-up count is `0`. -/
@[simp]
theorem stepUpRejections_eq_empty_iff (β : ℕ → ℝ) (α : ℝ) (x : Fin m → ℝ) :
    stepUpRejections β α x = ∅ ↔ stepUpCount β α x = 0 := by
  refine ⟨fun h ↦ by_contra fun h0 ↦ ?_, fun h ↦ by rw [stepUpRejections_def, ite_eq_left h]⟩
  -- A positive count `K` has at least `K` p-values at most `α β(K) / m`, all rejected.
  have hK := stepUpCount_le_card_filter β α x
  rw [stepUpRejections_def, ite_eq_right h0] at h
  rw [h, card_empty] at hK
  exact h0 (Nat.le_zero.1 hK)

end TauCeti
