/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Matrix
public import TauCeti.RepresentationTheory.Species.DimensionSequence
import Mathlib.Tactic.IntervalCases

/-!
# Alternating dimension sequences

A bimodule that is isomorphic to its second dual has only two dimensions `a` and `b`, and they
alternate along its dual orbit. The branch recurrence for the coefficients `a, b, a, b, …` is that
of the Cartan matrix with off-diagonal entries `-a` and `-b`. It terminates exactly for
`a * b ≤ 3`, after as many steps as the Coxeter exponent `2`, `3`, `4` or `6` of the product
`a * b`. For `a * b ≥ 4` one coordinate of the branches stays positive, so there is no terminal
pair.

## References

* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
  representation type*, LNM 832 (1980), §2, pp. 235–236, for the recurrence.
-/

public section

namespace TauCeti.DimensionSequence

/-- For `4 ≤ a * b`, the second coordinate of the alternating recurrence stays positive. -/
private theorem not_valid_of_four_le_mul {l : List ℕ} {a b : ℕ} {p q : ℤ × ℤ}
    (hab : 4 ≤ a * b) (hl : ∀ i (hi : i < l.length), l[i] = if Even i then a else b)
    (hq : 0 < q.2) (hpq : 2 * p.2 ≤ a * q.2) : ¬ Valid p q l := by
  induction l generalizing a b p q with
  | nil =>
    rw [valid_nil_iff]
    rintro ⟨-, rfl⟩
    exact absurd hq (by decide)
  | cons c l ih =>
    have hc : c = a := (hl 0 (Nat.succ_pos _)).trans (ite_eq_left Even.zero)
    subst hc
    rw [valid_cons_iff]
    rintro ⟨-, hv⟩
    have hab' : (4 : ℤ) ≤ c * b := by exact_mod_cast hab
    have hc : (0 : ℤ) < c := by
      have : c ≠ 0 := by rintro rfl; simp at hab
      omega
    have hcq : 0 < c * q.2 := mul_pos hc hq
    refine ih (by rwa [mul_comm]) (fun i hi ↦ ?_) ?_ ?_ hv
    · have h := hl (i + 1) (Nat.succ_lt_succ hi)
      rw [List.getElem_cons_succ] at h
      by_cases he : Even i <;> simpa [he, Nat.even_add_one] using h
    · rw [step_snd]
      omega
    · rw [step_snd]
      have h₁ := mul_le_mul_of_nonneg_left hpq (Int.natCast_nonneg b)
      have h₂ := mul_le_mul_of_nonneg_right hab' hq.le
      linarith

/-- **Alternating dimension sequences.** The list `a, b, a, b, …` with `n` entries is a dimension
sequence exactly when `a * b ≤ 3`, both coefficients vanish if one does, and `n` is the Coxeter
exponent `2`, `3`, `4` or `6` of the product `a * b`. -/
theorem isDimensionSequence_map_range_ite_even_iff {a b n : ℕ} :
    IsDimensionSequence ((List.range n).map fun i ↦ if Even i then a else b) ↔
      a * b ≤ 3 ∧ (a = 0 ↔ b = 0) ∧ n = coxeterOrder (a * b : ℕ) := by
  have hmpr {n : ℕ} : a * b ≤ 3 ∧ (a = 0 ↔ b = 0) ∧ n = coxeterOrder (a * b : ℕ) →
      IsDimensionSequence ((List.range n).map fun i ↦ if Even i then a else b) := by
    rintro ⟨h, h₀, rfl⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · obtain rfl := h₀.mp rfl
      simpa using IsDimensionSequence.base
    have hb : 0 < b := Nat.pos_of_ne_zero fun hb ↦ ha.ne' (h₀.mpr hb)
    have ha₃ : a ≤ 3 := (Nat.le_mul_of_pos_right a hb).trans h
    have hb₃ : b ≤ 3 := (Nat.le_mul_of_pos_left b ha).trans h
    interval_cases a <;> interval_cases b <;> first
      | omega
      | simp only [mul_one, one_mul, Nat.cast_one, Nat.cast_ofNat, coxeterOrder_one,
          coxeterOrder_two, coxeterOrder_three]
        decide
  refine ⟨fun h ↦ ?_, hmpr⟩
  have hv := (isDimensionSequence_iff _).mp h
  have hab : a * b ≤ 3 := by
    by_contra hab
    exact not_valid_of_four_le_mul (a := a) (b := b) (by omega) (by simp)
      (by decide) (by simp) hv
  have h₀ : a = 0 ↔ b = 0 := by
    match n with
    | 0 | 1 => simp [Prod.ext_iff] at hv
    | 2 =>
      simp [List.range_succ, Prod.ext_iff] at hv
      omega
    | n + 3 =>
      rw [List.range_succ_eq_map, List.range_succ_eq_map, List.range_succ_eq_map] at hv
      simp [Prod.le_def] at hv
      constructor <;> rintro rfl <;> simp at hv
  refine ⟨hab, h₀, ?_⟩
  have hs := (isDimensionSequence_iff _).mp (hmpr ⟨hab, h₀, rfl⟩)
  have hpre {m n : ℕ} (hmn : m ≤ n) :
      ((List.range m).map fun i ↦ if Even i then a else b) <+:
        (List.range n).map fun i ↦ if Even i then a else b :=
    List.prefix_iff_getElem.mpr ⟨by simpa using hmn, by simp⟩
  rcases le_total n (coxeterOrder (a * b : ℕ)) with hn | hn
  · simpa using congrArg List.length (hv.eq_of_prefix hs (hpre hn))
  · simpa using (congrArg List.length (hs.eq_of_prefix hv (hpre hn))).symm

end TauCeti.DimensionSequence
