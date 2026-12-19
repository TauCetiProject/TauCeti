/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Statistics.Samples.EmpiricalCdf

/-!
# Nelson–Aalen and Kaplan–Meier estimators

For a finite sample with failure times `T` and right censoring times `C`, a failure is
observed if `T i ≤ C i`. Subjects censored at a failure time still belong to its risk set.
Each distinct observed failure time contributes one hazard increment, even when several
subjects fail together. The cumulative hazard estimate sums these increments and the
survival estimate multiplies their complements.

Without censoring, the Kaplan–Meier estimate is the empirical survival function, including
for samples with ties. With censoring it is bounded above by the exponential of the
negative Nelson–Aalen estimate.

## References

* O. O. Aalen, Ø. Borgan and H. K. Gjessing, *Survival and Event History Analysis* (2008),
  equations (3.13) and (3.32), pp. 84 and 94, and the uncensored case on p. 91.
-/

public section

noncomputable section

open Finset

namespace TauCeti

variable {ι α : Type*} [Fintype ι] [LinearOrder α] (T C : ι → α)

/-- Number of subjects still at risk just before time `s`. -/
def atRiskCount (s : α) : ℕ := #{i | s ≤ min (T i) (C i)}

theorem atRiskCount_def (s : α) :
    atRiskCount T C s = #{i | s ≤ min (T i) (C i)} := (rfl)

/-- Number of observed failures at exactly `s`. -/
def failureCount (s : α) : ℕ := #{i | T i ≤ C i ∧ T i = s}

theorem failureCount_def (s : α) :
    failureCount T C s = #{i | T i ≤ C i ∧ T i = s} := (rfl)

/-- Distinct observed failure times up to and including `t`. -/
def failureTimes (t : α) : Finset α :=
  (univ.filter fun i ↦ T i ≤ C i ∧ T i ≤ t).image T

theorem failureTimes_def (t : α) :
    failureTimes T C t = (univ.filter fun i ↦ T i ≤ C i ∧ T i ≤ t).image T := (rfl)

@[simp]
theorem mem_failureTimes {s t : α} :
    s ∈ failureTimes T C t ↔ s ≤ t ∧ ∃ i, T i ≤ C i ∧ T i = s := by
  simp only [failureTimes_def, mem_image, mem_filter, mem_univ, true_and]
  grind

theorem monotone_failureTimes : Monotone (failureTimes T C) := by
  intro t u h s hs
  rw [mem_failureTimes] at hs ⊢
  exact ⟨hs.1.trans h, hs.2⟩

theorem failureCount_le_atRiskCount (s : α) : failureCount T C s ≤ atRiskCount T C s := by
  apply card_le_card
  intro i hi
  simp only [mem_filter, le_min_iff] at hi ⊢
  grind

theorem failureCount_pos_iff {s : α} :
    0 < failureCount T C s ↔ ∃ i, T i ≤ C i ∧ T i = s := by
  simp [failureCount_def, card_pos, Finset.Nonempty]

theorem atRiskCount_pos_of_failure {s : α} (h : ∃ i, T i ≤ C i ∧ T i = s) :
    0 < atRiskCount T C s :=
  lt_of_lt_of_le ((failureCount_pos_iff T C).2 h) (failureCount_le_atRiskCount T C s)

theorem atRiskCount_pos_of_mem_failureTimes {s t : α} (hs : s ∈ failureTimes T C t) :
    0 < atRiskCount T C s :=
  atRiskCount_pos_of_failure T C ((mem_failureTimes T C).1 hs).2

/-- The empirical hazard increment at `s`. It vanishes when nobody is at risk. -/
def hazardIncrement (s : α) : ℝ := (failureCount T C s : ℝ) / atRiskCount T C s

theorem hazardIncrement_def (s : α) :
    hazardIncrement T C s = (failureCount T C s : ℝ) / atRiskCount T C s := (rfl)

theorem hazardIncrement_nonneg (s : α) : 0 ≤ hazardIncrement T C s := by
  rw [hazardIncrement_def]
  positivity

theorem hazardIncrement_le_one (s : α) : hazardIncrement T C s ≤ 1 := by
  rw [hazardIncrement_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (failureCount_le_atRiskCount T C s))
    (Nat.cast_nonneg _)

theorem one_sub_hazardIncrement_nonneg (s : α) : 0 ≤ 1 - hazardIncrement T C s :=
  sub_nonneg.mpr (hazardIncrement_le_one T C s)

theorem one_sub_hazardIncrement_le_one (s : α) : 1 - hazardIncrement T C s ≤ 1 :=
  sub_le_self _ (hazardIncrement_nonneg T C s)

/-- The Nelson–Aalen estimate of cumulative hazard through time `t`. -/
def nelsonAalen (t : α) : ℝ := ∑ s ∈ failureTimes T C t, hazardIncrement T C s

theorem nelsonAalen_def (t : α) :
    nelsonAalen T C t = ∑ s ∈ failureTimes T C t, hazardIncrement T C s := (rfl)

/-- The Kaplan–Meier estimate of the probability of surviving beyond time `t`. -/
def kaplanMeier (t : α) : ℝ := ∏ s ∈ failureTimes T C t, (1 - hazardIncrement T C s)

theorem kaplanMeier_def (t : α) :
    kaplanMeier T C t = ∏ s ∈ failureTimes T C t, (1 - hazardIncrement T C s) := (rfl)

theorem nelsonAalen_nonneg (t : α) : 0 ≤ nelsonAalen T C t :=
  sum_nonneg fun s _ ↦ hazardIncrement_nonneg T C s

theorem monotone_nelsonAalen : Monotone (nelsonAalen T C) :=
  fun _ _ h ↦ sum_le_sum_of_subset_of_nonneg (monotone_failureTimes T C h)
    fun s _ _ ↦ hazardIncrement_nonneg T C s

theorem kaplanMeier_nonneg (t : α) : 0 ≤ kaplanMeier T C t :=
  prod_nonneg fun s _ ↦ one_sub_hazardIncrement_nonneg T C s

theorem kaplanMeier_le_one (t : α) : kaplanMeier T C t ≤ 1 :=
  prod_le_one₀ (fun s _ ↦ one_sub_hazardIncrement_nonneg T C s)
    fun s _ ↦ one_sub_hazardIncrement_le_one T C s

theorem antitone_kaplanMeier : Antitone (kaplanMeier T C) :=
  (prod_anti_set_of_le_one₀ (f := fun s ↦ 1 - hazardIncrement T C s)
    (one_sub_hazardIncrement_nonneg T C)
    (one_sub_hazardIncrement_le_one T C)).comp_monotone
      (monotone_failureTimes T C)

/-- The product estimate of survival is bounded by the exponential estimate. -/
theorem kaplanMeier_le_exp_neg_nelsonAalen (t : α) :
    kaplanMeier T C t ≤ Real.exp (-nelsonAalen T C t) := by
  rw [kaplanMeier_def, nelsonAalen_def, ← sum_neg_distrib, Real.exp_sum]
  exact prod_le_prod₀ (fun s _ ↦ one_sub_hazardIncrement_nonneg T C s)
    fun _ _ ↦ Real.one_sub_le_exp_neg _

section Distinct

variable {T C} {t : α}

/-- In the absence of ties through `t`, each observed failure through `t` contributes
one reciprocal risk count. -/
theorem hazardIncrement_eq_one_div_of_injOn
    (h : Set.InjOn T {i | T i ≤ C i ∧ T i ≤ t}) {i : ι} (hi : T i ≤ C i ∧ T i ≤ t) :
    hazardIncrement T C (T i) = 1 / (atRiskCount T C (T i) : ℝ) := by
  have hone : failureCount T C (T i) = 1 := by
    rw [failureCount_def, card_eq_one_iff_existsUnique]
    refine ⟨i, by simp [hi.1], ?_⟩
    intro j hj
    obtain ⟨hjC, heq⟩ := (mem_filter.mp hj).2
    exact h ⟨hjC, heq.le.trans hi.2⟩ hi heq
  rw [hazardIncrement_def, hone, Nat.cast_one]

/-- With distinct observed failure times the cumulative hazard is a sum over subjects. -/
theorem nelsonAalen_eq_sum_of_injOn (h : Set.InjOn T {i | T i ≤ C i ∧ T i ≤ t}) :
    nelsonAalen T C t =
      ∑ i ∈ univ.filter (fun i ↦ T i ≤ C i ∧ T i ≤ t), 1 / (atRiskCount T C (T i) : ℝ) := by
  rw [nelsonAalen_def, failureTimes_def, sum_image (by simpa using h)]
  exact sum_congr rfl fun _ hi ↦ hazardIncrement_eq_one_div_of_injOn h (mem_filter.mp hi).2

/-- With distinct observed failure times the survival product has one factor per failure. -/
theorem kaplanMeier_eq_prod_of_injOn (h : Set.InjOn T {i | T i ≤ C i ∧ T i ≤ t}) :
    kaplanMeier T C t =
      ∏ i ∈ univ.filter (fun i ↦ T i ≤ C i ∧ T i ≤ t),
        (1 - 1 / (atRiskCount T C (T i) : ℝ)) := by
  rw [kaplanMeier_def, failureTimes_def, prod_image (by simpa using h)]
  exact prod_congr rfl fun _ hi ↦ congrArg (1 - ·)
    (hazardIncrement_eq_one_div_of_injOn h (mem_filter.mp hi).2)

end Distinct

section Uncensored

variable {T C}

/-- Without censoring, the risk set at `s` splits into those who fail at `s` and
those who survive beyond it. -/
theorem atRiskCount_eq_failureCount_add_card_filter (h : ∀ i, T i ≤ C i) (s : α) :
    atRiskCount T C s = failureCount T C s + #{i | s < T i} := by
  simp only [atRiskCount_def, failureCount_def, min_eq_left (h _), h, true_and]
  rw [← card_filter_add_card_filter_not (s := univ.filter fun i ↦ s ≤ T i)
    (fun i ↦ T i = s)]
  simp only [filter_filter]
  congr 2 <;> ext <;> simp <;> grind

-- Telescoping invariant for an initial segment of the observed failure times.
private theorem prod_survival_mul_card (h : ∀ i, T i ≤ C i) (A : Finset α)
    (hA : ∀ s ∈ A, ∃ i, T i = s)
    (hlower : ∀ s ∈ A, ∀ i, T i < s → T i ∈ A) :
    (∏ s ∈ A, (1 - hazardIncrement T C s)) * Fintype.card ι =
      (#{i | T i ∉ A} : ℝ) := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert s A hmax ih =>
    have hs : s ∉ A := fun hs ↦ lt_irrefl _ (hmax _ hs)
    have hprev : ∀ i, T i ∈ A ↔ T i < s := by
      intro i
      refine ⟨fun hi ↦ hmax _ hi, fun hi ↦ ?_⟩
      exact (mem_insert.mp (hlower s (mem_insert_self ..) i hi)).resolve_left hi.ne
    have ih' := ih (fun a ha ↦ hA a (mem_insert_of_mem ha))
      (fun a ha i hi ↦ (hprev i).2 (hi.trans (hmax a ha)))
    have hrisk : #{i | T i ∉ A} = atRiskCount T C s := by
      simp [atRiskCount_def, hprev, min_eq_left (h _)]
    have hsurv : #{i | T i ∉ insert s A} = #{i | s < T i} := by
      congr 1
      ext i
      simp only [mem_filter, mem_univ, mem_insert, hprev]
      grind
    obtain ⟨i, hi⟩ := hA s (mem_insert_self ..)
    have hy : (atRiskCount T C s : ℝ) ≠ 0 := by
      have hp := atRiskCount_pos_of_failure T C ⟨i, h i, hi⟩
      positivity
    rw [prod_insert hs, mul_assoc, ih', hrisk, hsurv, hazardIncrement_def]
    field_simp
    rw [atRiskCount_eq_failureCount_add_card_filter h, Nat.cast_add]
    ring

/-- Without censoring, the survival estimate times the sample size counts the subjects
whose failure time is strictly later than `t`, even when failure times coincide. -/
theorem kaplanMeier_mul_card_eq_card_lt (h : ∀ i, T i ≤ C i) (t : α) :
    kaplanMeier T C t * Fintype.card ι = (#{i | t < T i} : ℝ) := by
  have hmem : ∀ i, T i ∈ failureTimes T C t ↔ T i ≤ t := fun i ↦ by
    rw [mem_failureTimes]
    exact ⟨And.left, fun hi ↦ ⟨hi, i, h i, rfl⟩⟩
  have hprod := prod_survival_mul_card h (failureTimes T C t)
    (fun s hs ↦ by
      obtain ⟨i, _, hi⟩ := ((mem_failureTimes T C).1 hs).2
      exact ⟨i, hi⟩)
    (fun s hs i hi ↦ (hmem i).2 (hi.le.trans ((mem_failureTimes T C).1 hs).1))
  simpa only [kaplanMeier_def, hmem, not_le] using hprod

/-- Without censoring the Kaplan–Meier estimator is the empirical survival function.
Ties are allowed, and for an empty sample the product is one. -/
theorem kaplanMeier_eq_one_sub_empiricalCdf {T C : ι → ℝ} (h : ∀ i, T i ≤ C i) (t : ℝ) :
    kaplanMeier T C t = 1 - empiricalCdf T t := by
  rcases isEmpty_or_nonempty ι with hempty | hne
  · simp [kaplanMeier_def, failureTimes_def]
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hsplit := card_filter_add_card_filter_not (s := univ) (fun i ↦ T i ≤ t)
  simp only [not_le, card_univ] at hsplit
  have hcard := congrArg (Nat.cast : ℕ → ℝ) hsplit
  push_cast at hcard
  rw [empiricalCdf_eq_card_filter_div]
  field_simp
  linarith [kaplanMeier_mul_card_eq_card_lt h t]

end Uncensored

end TauCeti
