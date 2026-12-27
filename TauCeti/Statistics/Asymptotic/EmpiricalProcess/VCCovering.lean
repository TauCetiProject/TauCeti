/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Combinatorics.SetFamily.VCDimSet

import TauCeti.Analysis.SpecialFunctions.Choose
import TauCeti.Basic.Rel.Separated
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.Data.Finset.Basic
import TauCeti.MeasureTheory.Constructions.Pi.MissedSet

/-!
# Packing and covering bounds for families of finite VC dimension

Let `C` be a family of sets of VC dimension at most `d`, and `μ` a probability measure for which
the symmetric difference of any two members of `C` is measurable up to a null set. Measure the
distance of two sets `A` and `B` by `μ (A ∆ B)`; for null-measurable sets this is the `L¹(μ)`
distance of their indicators. For `0 < ε ≤ 6`, at most `(6 / ε) ^ (2 * d)` members of `C` have
pairwise distances at least `ε`, and as many members of `C` come within `ε` of every member. The
bound does not depend on `μ`.

## Main results

* `TauCeti.card_le_of_pairwise_le_measureReal_symmDiff`: the packing bound.
* `MeasureTheory.Measure.exists_finset_measureReal_symmDiff_lt_of_vcDimSet_le`: the covering bound.
* `TauCeti.exists_forall_ne_exists_mem_symmDiff`: finitely many sets at pairwise distance at least
  `ε > 0` are told apart by some sample of `n > 2 * log N / ε` points, where `N` is their number.

## Implementation notes

`N` sets at pairwise distance at least `ε` are told apart by a sample of `n` independent points
with positive probability, as soon as `N ^ 2 * exp (-(ε * n)) < 1`. They then have different
traces on the sample, so `N ≤ ∑ k ≤ d, n.choose k` by the Sauer–Shelah lemma
(`Set.card_le_sum_choose_of_vcDimSet_le`). With `n` of order `log N / ε` this is an inequality for
`N` alone, and `TauCeti.cast_le_div_pow_of_forall_le_sum_choose` solves it.

The exponent `2 * d` is not optimal. The factor `2` absorbs the logarithm of `N` that enters
through `n`. The optimal exponent is `d` (van der Vaart and Wellner, Theorem 2.6.4).

## References

* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Springer, 2023, §2.6.1.
* R. M. Dudley, *Central limit theorems for empirical measures*, Annals of Probability 6 (1978),
  899–929.
-/

public section

open MeasureTheory Set
open scoped symmDiff Finset

namespace TauCeti

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} {G : Finset (Set X)} {ε : ℝ}

/-- **A sample that tells sets apart.** Let `μ` be a probability measure and `G` a finite family of
sets whose pairwise symmetric differences are null-measurable, with `μ (A ∆ B) ≥ ε` for all
`A ≠ B` in `G`. If `2 * log #G < ε * n`, then there are `n` points such that every two different
members of `G` differ at one of them. -/
theorem exists_forall_ne_exists_mem_symmDiff [IsProbabilityMeasure μ]
    (hm : (G : Set (Set X)).Pairwise fun A B ↦ NullMeasurableSet (A ∆ B) μ)
    (hsep : (G : Set (Set X)).Pairwise fun A B ↦ ε ≤ μ.real (A ∆ B)) {n : ℕ}
    (hn : 2 * Real.log #G < ε * n) :
    ∃ x : Fin n → X, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → ∃ i, x i ∈ A ∆ B := by
  by_contra! hcon
  -- The samples that miss the symmetric difference of `A` and `B`.
  let bad (p : Set X × Set X) : Set (Fin n → X) := Set.univ.pi fun _ ↦ (p.1 ∆ p.2)ᶜ
  have hbad (p) (hp : p ∈ G.offDiag) :
      (Measure.pi fun _ : Fin n ↦ μ).real (bad p) ≤ Real.exp (-(ε * n)) := by
    obtain ⟨hA, hB, hAB⟩ := Finset.mem_offDiag.1 hp
    have h := measure_pi_univ_pi_compl_le_exp_neg (ι := Fin n) (hm hA hB hAB)
      (ENNReal.ofReal_le_of_le_toReal (hsep hA hB hAB))
    rw [Fintype.card_fin, mul_comm] at h
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h
  have huniv : (Set.univ : Set (Fin n → X)) ⊆ ⋃ p ∈ G.offDiag, bad p := fun x _ ↦ by
    obtain ⟨A, hA, B, hB, hAB, hx⟩ := hcon x
    exact Set.mem_biUnion (x := (A, B)) (Finset.mem_offDiag.2 ⟨hA, hB, hAB⟩) fun i _ ↦ hx i
  have h1 := ((measureReal_mono huniv (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)).trans (Finset.sum_le_card_nsmul _ _ _ hbad)
  rw [probReal_univ, nsmul_eq_mul] at h1
  have h2 : (#G.offDiag : ℝ) ≤ (#G : ℝ) ^ 2 := by exact_mod_cast Finset.card_offDiag_le_sq G
  have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  have hG : (0 : ℝ) < #G := by
    refine Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 ↦ ?_)
    norm_num [h0] at h3
  rw [← Real.exp_log hG, ← Real.exp_natCast_mul, ← Real.exp_add, Real.one_le_exp_iff] at h3
  push_cast at h3
  linarith

/-- **The packing bound for families of finite VC dimension.** Let `C` have VC dimension at most
`d`, let `μ` be a probability measure, and let `0 < ε ≤ 6`. A finite family of members of `C` whose
pairwise symmetric differences are null-measurable, with `μ (A ∆ B) ≥ ε` for `A ≠ B`, has at most
`(6 / ε) ^ (2 * d)` members. -/
theorem card_le_of_pairwise_le_measureReal_symmDiff [IsProbabilityMeasure μ] {C : Set (Set X)}
    {d : ℕ} (hd : C.vcDimSet ≤ d) (hGC : ↑G ⊆ C)
    (hm : (G : Set (Set X)).Pairwise fun A B ↦ NullMeasurableSet (A ∆ B) μ)
    (hε : 0 < ε) (hε6 : ε ≤ 6)
    (hsep : (G : Set (Set X)).Pairwise fun A B ↦ ε ≤ μ.real (A ∆ B)) :
    (#G : ℝ) ≤ (6 / ε) ^ (2 * d) := by
  rcases le_or_gt ε 1 with hε1 | hε1
  · refine cast_le_div_pow_of_forall_le_sum_choose hε hε1 fun n hn ↦ ?_
    obtain ⟨x, hx⟩ := exists_forall_ne_exists_mem_symmDiff hm hsep hn
    exact Set.card_le_sum_choose_of_vcDimSet_le hd hGC hx
  -- No distance exceeds `1`, so `G` has at most one member.
  have hG : #G ≤ 1 := Finset.card_le_one.2 fun A hA B hB ↦ by
    by_contra hAB
    exact (measureReal_le_one.trans_lt hε1).not_ge (hsep hA hB hAB)
  calc (#G : ℝ) ≤ 1 := by exact_mod_cast hG
    _ ≤ (6 / ε) ^ (2 * d) := one_le_pow₀ ((one_le_div₀ hε).2 hε6)

/-- **The covering bound for families of finite VC dimension.** Let `μ` be a probability measure,
`C` a family of sets of VC dimension at most `d` whose pairwise symmetric differences are
null-measurable, and `0 < ε ≤ 6`. Then `C` has at most `(6 / ε) ^ (2 * d)` members such that every
`A ∈ C` has distance `μ (A ∆ B) < ε` to one of them. -/
theorem _root_.MeasureTheory.Measure.exists_finset_measureReal_symmDiff_lt_of_vcDimSet_le
    (μ : Measure X) [IsProbabilityMeasure μ] {C : Set (Set X)} {d : ℕ} (hd : C.vcDimSet ≤ d)
    (hm : C.Pairwise fun A B ↦ NullMeasurableSet (A ∆ B) μ) (hε : 0 < ε) (hε6 : ε ≤ 6) :
    ∃ G : Finset (Set X), ↑G ⊆ C ∧ (#G : ℝ) ≤ (6 / ε) ^ (2 * d) ∧
      ∀ A ∈ C, ∃ B ∈ G, μ.real (A ∆ B) < ε := by
  let R : SetRel (Set X) (Set X) := {p | μ.real (p.1 ∆ p.2) < ε}
  obtain ⟨N, -, hN⟩ := (SetRel.IsSeparated.empty (R := R)).exists_le_maximal (empty_subset C)
  have hbound (G : Finset (Set X)) (hG : ↑G ⊆ N) : (#G : ℝ) ≤ (6 / ε) ^ (2 * d) :=
    card_le_of_pairwise_le_measureReal_symmDiff hd (hG.trans hN.prop.1)
      (hm.mono (hG.trans hN.prop.1)) hε hε6
      fun A hA B hB hAB ↦ not_lt.1 fun h ↦ hN.prop.2 (hG hA) (hG hB) hAB h
  have hfin : N.Finite := Set.finite_of_forall_finset_card_mul_le one_ne_zero
    (ENNReal.ofReal_ne_top (r := (6 / ε) ^ (2 * d))) fun G hG ↦ by
      simpa using ENNReal.ofReal_le_ofReal (hbound G hG)
  have : Std.Refl fun A B ↦ (A, B) ∈ R := ⟨fun A ↦ by simpa [R] using hε⟩
  have : Std.Symm fun A B ↦ (A, B) ∈ R := ⟨fun A B h ↦ by
    simpa only [R, mem_ofPred_eq, symmDiff_comm] using h⟩
  refine ⟨hfin.toFinset, by simpa using hN.prop.1, hbound _ (by simp), fun A hA ↦ ?_⟩
  obtain ⟨B, hB, hAB⟩ := SetRel.IsCover.of_maximal_isSeparated hN hA
  exact ⟨B, hfin.mem_toFinset.2 hB, hAB⟩

end TauCeti
