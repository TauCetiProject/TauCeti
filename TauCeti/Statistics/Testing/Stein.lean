/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Experiments.Tests

/-!
# Least type II error of simple hypothesis tests

For null law `P` and alternative law `Q`, the least type II error is the infimum of
the type II errors of all randomized tests of type I error at most `ε`.

This is the quantity used in Stein's lemma: for independent identically distributed
observations and a fixed level in `(0, 1)`, the exponential decay rate of the least
type II error is governed by the Kullback–Leibler divergence from the null law to the
alternative law. The asymptotic lemma itself is not proved here.

## Main definitions and results

* `MeasureTheory.Measure.steinBeta`: least type II error.
* `MeasureTheory.Measure.steinBeta_le_of_test`, `MeasureTheory.Measure.le_steinBeta`: upper and
  lower bounds by admissible tests.
* `MeasureTheory.Measure.steinBeta_mem_Icc`: the least error lies in `[0, 1]` for an alternative
  probability law or the zero measure, including at negative levels.
* `MeasureTheory.Measure.steinBeta_of_neg`: the empty-class value at negative levels is zero.
* `MeasureTheory.Measure.antitoneOn_steinBeta`: increasing a nonnegative level cannot increase
  the least error.
* `MeasureTheory.Measure.steinBeta_self`: for identical probability laws, the least error is
  `1 - ε` on `[0, 1]`.
* `MeasureTheory.Measure.steinBeta_of_one_le`: the least error is zero at levels at least one
  for a probability or zero null law.

-/

public section

noncomputable section

open MeasureTheory Set TauCeti

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- Least type II error over randomized tests whose type I error is at most `ε`.
The null law is `P`, the alternative law is `Q`. -/
def steinBeta (P Q : Measure X) (ε : ℝ) : ℝ :=
  sInf {b | ∃ φ : X → ℝ, IsStatisticalTest φ ∧ (∫ x, φ x ∂P) ≤ ε ∧
    b = ∫ x, (1 - φ x) ∂Q}

/-- The least type II error is the infimum of errors of admissible tests. -/
theorem steinBeta_def (P Q : Measure X) (ε : ℝ) :
    P.steinBeta Q ε =
      sInf {b | ∃ φ : X → ℝ, IsStatisticalTest φ ∧ (∫ x, φ x ∂P) ≤ ε ∧
        b = ∫ x, (1 - φ x) ∂Q} := by
  unfold steinBeta
  rfl

variable {P Q : Measure X} {ε : ℝ}

private theorem steinBeta_bddBelow :
    BddBelow {b | ∃ φ : X → ℝ, IsStatisticalTest φ ∧ (∫ x, φ x ∂P) ≤ ε ∧
      b = ∫ x, (1 - φ x) ∂Q} := by
  refine ⟨0, ?_⟩
  rintro b ⟨φ, hφ, _, rfl⟩
  exact integral_nonneg hφ.one_sub.nonneg

private theorem steinBeta_nonempty (hε : 0 ≤ ε) :
    {b | ∃ φ : X → ℝ, IsStatisticalTest φ ∧ (∫ x, φ x ∂P) ≤ ε ∧
      b = ∫ x, (1 - φ x) ∂Q}.Nonempty := by
  refine ⟨∫ _ : X, (1 : ℝ) ∂Q, fun _ ↦ 0, IsStatisticalTest.const (by simp), ?_, ?_⟩
  · simpa using hε
  · simp

/-- Every admissible test supplies an upper bound on the least type II error. -/
theorem steinBeta_le_of_test {φ : X → ℝ}
    (hφ : IsStatisticalTest φ) (hlevel : (∫ x, φ x ∂P) ≤ ε) :
    P.steinBeta Q ε ≤ ∫ x, (1 - φ x) ∂Q := by
  rw [steinBeta_def]
  exact csInf_le steinBeta_bddBelow ⟨φ, hφ, hlevel, rfl⟩

/-- A uniform lower bound on the type II errors of admissible tests is a lower bound on the
least type II error, provided the level is nonnegative. -/
theorem le_steinBeta {c : ℝ} (hε : 0 ≤ ε)
    (hc : ∀ φ : X → ℝ, IsStatisticalTest φ → (∫ x, φ x ∂P) ≤ ε →
      c ≤ ∫ x, (1 - φ x) ∂Q) :
    c ≤ P.steinBeta Q ε := by
  rw [steinBeta_def]
  apply le_csInf (steinBeta_nonempty hε)
  rintro b ⟨φ, hφ, hlevel, rfl⟩
  exact hc φ hφ hlevel

/-- The least type II error is nonnegative for all levels and all measures. -/
theorem steinBeta_nonneg : 0 ≤ P.steinBeta Q ε := by
  rw [steinBeta_def]
  apply Real.sInf_nonneg
  rintro b ⟨φ, hφ, _, rfl⟩
  exact integral_nonneg hφ.one_sub.nonneg

/-- At a negative level the least type II error is zero by the real empty-set infimum
convention: no test is admissible. -/
@[simp]
theorem steinBeta_of_neg (hε : ε < 0) :
    P.steinBeta Q ε = 0 := by
  rw [steinBeta_def]
  have hempty : {b | ∃ φ : X → ℝ, IsStatisticalTest φ ∧ (∫ x, φ x ∂P) ≤ ε ∧
      b = ∫ x, (1 - φ x) ∂Q} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro b ⟨φ, hφ, hl, _⟩
    exact (not_lt_of_ge ((integral_nonneg hφ.nonneg).trans hl)) hε
  rw [hempty, Real.sInf_empty]

/-- The least type II error lies in `[0, 1]` when the alternative law is zero or a probability
measure. -/
theorem steinBeta_mem_Icc [IsZeroOrProbabilityMeasure Q] :
    P.steinBeta Q ε ∈ Icc (0 : ℝ) 1 := by
  refine ⟨steinBeta_nonneg, ?_⟩
  rcases le_or_gt 0 ε with hε | hε
  · -- At a nonnegative level, the zero test is feasible.
    have ht : IsStatisticalTest (fun _ : X ↦ (0 : ℝ)) := IsStatisticalTest.const (by simp)
    have hl : (∫ _ : X, (0 : ℝ) ∂P) ≤ ε := by simpa using hε
    exact (steinBeta_le_of_test (Q := Q) ht hl).trans (ht.one_sub.integral_mem_Icc Q).2
  · rw [steinBeta_of_neg hε]
    exact zero_le_one

/-- The least type II error cannot increase when a nonnegative level is relaxed. -/
theorem antitoneOn_steinBeta : AntitoneOn (P.steinBeta Q) (Ici 0) := by
  intro a ha b _ hab
  apply le_steinBeta ha
  intro φ hφ haφ
  exact steinBeta_le_of_test hφ (haφ.trans hab)

/-- For identical probability laws, the least type II error is `1 - ε` for `ε ∈ [0, 1]`. -/
@[simp]
theorem steinBeta_self [IsProbabilityMeasure P] (hε : ε ∈ Icc (0 : ℝ) 1) :
    P.steinBeta P ε = 1 - ε := by
  apply le_antisymm
  · -- The constant test at level ε realizes the upper bound.
    have ht : IsStatisticalTest (fun _ : X ↦ ε) := IsStatisticalTest.const hε
    have hl : (∫ _ : X, ε ∂P) ≤ ε := by simp
    simpa using steinBeta_le_of_test (Q := P) ht hl
  · apply le_steinBeta hε.1
    intro φ hφ hl
    rw [hφ.integral_one_sub P]
    exact sub_le_sub_left hl 1

/-- At levels at least one, the least type II error is zero for a zero or probability null law. -/
@[simp]
theorem steinBeta_of_one_le [IsZeroOrProbabilityMeasure P] (hε : 1 ≤ ε) :
    P.steinBeta Q ε = 0 := by
  apply le_antisymm _ steinBeta_nonneg
  -- The always-reject test is feasible and has zero error.
  have ht : IsStatisticalTest (fun _ : X ↦ (1 : ℝ)) := IsStatisticalTest.const (by simp)
  have hl : (∫ _ : X, (1 : ℝ) ∂P) ≤ ε := (ht.integral_mem_Icc P).2.trans hε
  simpa using steinBeta_le_of_test (Q := Q) ht hl

end MeasureTheory.Measure
