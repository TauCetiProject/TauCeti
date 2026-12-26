/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Combinatorics.SetFamily.VCDimSet

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Basic.Rel.Separated

/-!
# Packing and covering bounds for families of finite VC dimension

Let `C` be a family of sets of VC dimension at most `d`, and `μ` a probability measure for which
the members of `C` are measurable up to null sets. Measure the distance of two sets `A` and `B` by
`μ (A ∆ B)`, the `L¹(μ)` distance of their indicators. For `0 < ε ≤ 6`, at most `(6 / ε) ^ (2 * d)`
members of `C` have pairwise distances at least `ε`, and as many members of `C` come within `ε` of
every member. The bound does not depend on `μ`.

## Main results

* `TauCeti.card_le_of_pairwise_le_measureReal_symmDiff`: the packing bound.
* `MeasureTheory.Measure.exists_finset_measureReal_symmDiff_lt_of_vcDimSet_le`: the covering bound.
* `TauCeti.exists_forall_ne_exists_mem_symmDiff`: finitely many sets, measurable up to null sets
  and at pairwise distance at least `ε`, are told apart by some sample of `n > 2 * log N / ε`
  points, where `N` is their number.

## Implementation notes

`N` sets at pairwise distance at least `ε` are told apart by a sample of `n` independent points
with positive probability, as soon as `N ^ 2 * exp (-(ε * n)) < 1`. They then have different
traces on the sample, so `N ≤ ∑ k ≤ d, n.choose k` by the Sauer–Shelah lemma. With `n` of order
`log N / ε` this is an inequality for `N` alone, and solving it gives the bound.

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

/-- **A sample that tells sets apart.** If the sets in a finite family `G` have pairwise distances
`μ (A ∆ B) ≥ ε`, then for `n > 2 * log #G / ε` there are `n` points such that every two different
members of `G` differ at one of them. -/
theorem exists_forall_ne_exists_mem_symmDiff [IsProbabilityMeasure μ]
    (hm : ∀ A ∈ G, NullMeasurableSet A μ)
    (hsep : (G : Set (Set X)).Pairwise fun A B ↦ ε ≤ μ.real (A ∆ B)) {n : ℕ}
    (hn : 2 * Real.log #G < ε * n) :
    ∃ x : Fin n → X, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → ∃ i, x i ∈ A ∆ B := by
  by_contra! hcon
  -- The samples that miss the symmetric difference of `A` and `B`.
  let bad (p : Set X × Set X) : Set (Fin n → X) := Set.univ.pi fun _ ↦ (p.1 ∆ p.2)ᶜ
  have hbad (p) (hp : p ∈ G.offDiag) :
      (Measure.pi fun _ : Fin n ↦ μ).real (bad p) ≤ Real.exp (-(ε * n)) := by
    obtain ⟨hA, hB, hAB⟩ := Finset.mem_offDiag.1 hp
    have hmeas : NullMeasurableSet (p.1 ∆ p.2) μ := (hm _ hA).symmDiff (hm _ hB)
    calc (Measure.pi fun _ : Fin n ↦ μ).real (bad p) = ∏ _i : Fin n, μ.real (p.1 ∆ p.2)ᶜ := by
          simp only [measureReal_def, bad, Measure.pi_pi, ENNReal.toReal_prod]
      _ = (1 - μ.real (p.1 ∆ p.2)) ^ n := by
          simp only [probReal_compl_eq_one_sub₀ hmeas, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ (Real.exp (-ε)) ^ n := by
        refine pow_le_pow_left₀ (sub_nonneg.2 measureReal_le_one) ?_ n
        linarith [hsep hA hB hAB, Real.add_one_le_exp (-ε)]
      _ = Real.exp (-(ε * n)) := by rw [← Real.exp_natCast_mul]; ring_nf
  have huniv : (Set.univ : Set (Fin n → X)) ⊆ ⋃ p ∈ G.offDiag, bad p := fun x _ ↦ by
    obtain ⟨A, hA, B, hB, hAB, hx⟩ := hcon x
    exact Set.mem_biUnion (x := (A, B)) (Finset.mem_offDiag.2 ⟨hA, hB, hAB⟩) fun i _ ↦ hx i
  have h1 := ((measureReal_mono huniv (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)).trans (Finset.sum_le_card_nsmul _ _ _ hbad)
  rw [probReal_univ, nsmul_eq_mul] at h1
  have h2 : (#G.offDiag : ℝ) ≤ (#G : ℝ) ^ 2 := by
    rw [Finset.offDiag_card, sq]
    exact_mod_cast Nat.sub_le _ _
  have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  have hG : (0 : ℝ) < #G := by
    refine Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 ↦ ?_)
    norm_num [h0] at h3
  rw [← Real.exp_log hG, ← Real.exp_natCast_mul, ← Real.exp_add, Real.one_le_exp_iff] at h3
  push_cast at h3
  linarith

/-- If every two different members of `G ⊆ C` differ at one of `n` points, then `G` has at most
as many members as `C` can have traces on `n` points. -/
theorem card_le_sum_choose_of_vcDimSet_le {C : Set (Set X)} {d n : ℕ}
    (hd : C.vcDimSet ≤ d) (hGC : ↑G ⊆ C) {x : Fin n → X}
    (hx : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → ∃ i, x i ∈ A ∆ B) :
    #G ≤ ∑ k ∈ Finset.range (d + 1), n.choose k := by
  classical
  set s : Finset X := Finset.univ.image x
  have hs : #s ≤ n := Finset.card_image_le.trans_eq (Finset.card_fin n)
  calc #G ≤ #(C.traceFinset s) := by
        refine Finset.card_le_card_of_injOn (fun A ↦ s.filter (· ∈ A)) (fun A hA ↦ ?_)
          fun A hA B hB hAB ↦ ?_
        · exact Finset.mem_coe.2 (Set.mem_traceFinset.2 ⟨Finset.filter_subset _ _, A, hGC hA,
            fun y hy ↦ by simp [hy]⟩)
        · by_contra hne
          obtain ⟨i, hi⟩ := hx A hA B hB hne
          have hxs : x i ∈ s := Finset.mem_image_of_mem x (Finset.mem_univ i)
          have h := Finset.ext_iff.1 hAB (x i)
          simp only [Finset.mem_filter, hxs, true_and] at h
          rcases Set.mem_symmDiff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2 (h.1 h1)
          · exact h2 (h.2 h1)
    _ ≤ ∑ k ∈ Finset.range (d + 1), (#s).choose k := Set.card_traceFinset_le hd s
    _ ≤ ∑ k ∈ Finset.range (d + 1), n.choose k :=
        Finset.sum_le_sum fun k _ ↦ Nat.choose_le_choose k hs

/-- If `exp u ≤ exp 1 * ((2 * u + 1) / ε)`, then `exp (u / 2) ≤ 6 / ε`: the linear factor
`2 * u + 1` is at most `2 * exp (u / 2)`. -/
private theorem exp_half_le_six_div_of_exp_le {u : ℝ} (hε : 0 < ε)
    (hu : Real.exp u ≤ Real.exp 1 * ((2 * u + 1) / ε)) : Real.exp (u / 2) ≤ 6 / ε := by
  have hlin : 2 * u + 1 ≤ 2 * Real.exp (u / 2) := by
    have h1 : 2 ≤ Real.exp (3 / 4) := by
      rw [← Real.log_le_iff_le_exp two_pos]
      linarith [Real.log_two_lt_d9]
    have h2 : Real.exp (u / 2) = Real.exp (3 / 4) * Real.exp (u / 2 - 3 / 4) := by
      rw [← Real.exp_add]
      ring_nf
    nlinarith [Real.add_one_le_exp (u / 2 - 3 / 4), Real.exp_pos (u / 2 - 3 / 4)]
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (u / 2))
  calc Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by rw [← Real.exp_add, add_halves]
    _ ≤ Real.exp 1 * ((2 * u + 1) / ε) := hu
    _ ≤ Real.exp 1 * (2 * Real.exp (u / 2) / ε) := by gcongr
    _ ≤ 3 * (2 * Real.exp (u / 2) / ε) := by
      gcongr
      linarith [Real.exp_one_lt_d9]
    _ = 6 / ε * Real.exp (u / 2) := by ring

/-- One step in solving the Sauer–Shelah inequality. If `1 ≤ d ≤ n`, `n ≤ 2 * log N / ε + 1` and
`N ≤ ∑ k ≤ d, n.choose k`, then `u = log N / d` satisfies `exp u ≤ exp 1 * ((2 * u + 1) / ε)`. -/
private theorem exp_log_div_le_of_le_sum_choose {N d n : ℕ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN : 0 < N) (hd : 0 < d) (hdn : d ≤ n) (hn : (n : ℝ) ≤ 2 * Real.log N / ε + 1)
    (h : N ≤ ∑ k ∈ Finset.range (d + 1), n.choose k) :
    Real.exp (Real.log N / d) ≤ Real.exp 1 * ((2 * (Real.log N / d) + 1) / ε) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨u, hu⟩ : ∃ u, Real.log N = d * u := ⟨Real.log N / d, by field_simp⟩
  have hNu : (N : ℝ) = Real.exp u ^ d := by
    rw [← Real.exp_natCast_mul, ← hu, Real.exp_log (by exact_mod_cast hN)]
  have h1 : Real.exp u ≤ Real.exp 1 / d * n := by
    refine le_of_pow_le_pow_left₀ hd.ne' (by positivity) (hNu.symm.trans_le ?_)
    exact le_trans (by exact_mod_cast h) (Real.sum_choose_le_exp_pow hdn)
  have h2 : (n : ℝ) ≤ (2 * u + 1) / ε * d := calc
    (n : ℝ) ≤ 2 * (d * u) / ε + 1 := hu ▸ hn
    _ ≤ 2 * (d * u) / ε + d / ε := by
      gcongr
      exact (one_le_div₀ hε).2 (hε1.trans hd1)
    _ = (2 * u + 1) / ε * d := by ring
  rw [hu, mul_div_cancel_left₀ u (by positivity)]
  calc Real.exp u ≤ Real.exp 1 / d * ((2 * u + 1) / ε * d) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = Real.exp 1 * ((2 * u + 1) / ε) := by field_simp

/-- **Solving the Sauer–Shelah inequality.** Let `0 < ε ≤ 1`. If `N ≤ ∑ k ≤ d, n.choose k` for
every `n > 2 * log N / ε`, then `N ≤ (6 / ε) ^ (2 * d)`. -/
private theorem cast_le_div_pow_of_forall_le_sum_choose {N d : ℕ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : ∀ n : ℕ, 2 * Real.log N < ε * n → N ≤ ∑ k ∈ Finset.range (d + 1), n.choose k) :
    (N : ℝ) ≤ (6 / ε) ^ (2 * d) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]
    positivity
  -- The least admissible `n`.
  set n : ℕ := ⌊2 * Real.log N / ε⌋₊ + 1 with hn
  have hn1 : 2 * Real.log N < ε * n := by
    have := Nat.lt_floor_add_one (2 * Real.log N / ε)
    rw [div_lt_iff₀' hε] at this
    exact_mod_cast this
  have hn2 : (n : ℝ) ≤ 2 * Real.log N / ε + 1 := by
    push_cast [hn]
    gcongr
    exact Nat.floor_le (by positivity)
  have hNn := h n hn1
  rcases le_total n d with hnd | hdn
  · have hsum : ∑ k ∈ Finset.range (d + 1), n.choose k = 2 ^ n := by
      rw [← Nat.sum_range_choose n]
      exact (Finset.sum_subset (Finset.range_subset_range.2 (by omega))
        fun k _ hk ↦ Nat.choose_eq_zero_of_lt (by simpa using hk)).symm
    calc (N : ℝ) ≤ 2 ^ n := by exact_mod_cast hNn.trans_eq hsum
      _ ≤ 2 ^ (2 * d) := pow_le_pow_right₀ one_le_two (by omega)
      _ ≤ (6 / ε) ^ (2 * d) := by
        gcongr
        rw [le_div_iff₀ hε]
        linarith
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using hNn
  calc (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log (by exact_mod_cast hN)).symm
    _ = Real.exp (Real.log N / d / 2) ^ (2 * d) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        field_simp
    _ ≤ (6 / ε) ^ (2 * d) := by
        gcongr
        exact exp_half_le_six_div_of_exp_le hε
          (exp_log_div_le_of_le_sum_choose hε hε1 hN hd hdn hn2 hNn)

/-- **The packing bound for families of finite VC dimension.** Let `C` have VC dimension at most
`d`, and let `0 < ε ≤ 6`. A finite family of members of `C`, measurable up to null sets and with
pairwise distances `μ (A ∆ B) ≥ ε`, has at most `(6 / ε) ^ (2 * d)` members. -/
theorem card_le_of_pairwise_le_measureReal_symmDiff [IsProbabilityMeasure μ] {C : Set (Set X)}
    {d : ℕ} (hd : C.vcDimSet ≤ d) (hGC : ↑G ⊆ C) (hm : ∀ A ∈ G, NullMeasurableSet A μ)
    (hε : 0 < ε) (hε6 : ε ≤ 6)
    (hsep : (G : Set (Set X)).Pairwise fun A B ↦ ε ≤ μ.real (A ∆ B)) :
    (#G : ℝ) ≤ (6 / ε) ^ (2 * d) := by
  rcases le_or_gt ε 1 with hε1 | hε1
  · refine cast_le_div_pow_of_forall_le_sum_choose hε hε1 fun n hn ↦ ?_
    obtain ⟨x, hx⟩ := exists_forall_ne_exists_mem_symmDiff hm hsep hn
    exact card_le_sum_choose_of_vcDimSet_le hd hGC hx
  -- No distance exceeds `1`, so `G` has at most one member.
  have hG : #G ≤ 1 := Finset.card_le_one.2 fun A hA B hB ↦ by
    by_contra hAB
    exact (measureReal_le_one.trans_lt hε1).not_ge (hsep hA hB hAB)
  calc (#G : ℝ) ≤ 1 := by exact_mod_cast hG
    _ ≤ (6 / ε) ^ (2 * d) := one_le_pow₀ ((one_le_div₀ hε).2 hε6)

/-- **The covering bound for families of finite VC dimension.** Let `C` be a family of sets of VC
dimension at most `d`, measurable up to null sets, and let `0 < ε ≤ 6`. Then `C` has at most
`(6 / ε) ^ (2 * d)` members such that every `A ∈ C` has distance `μ (A ∆ B) < ε` to one of
them. -/
theorem _root_.MeasureTheory.Measure.exists_finset_measureReal_symmDiff_lt_of_vcDimSet_le
    (μ : Measure X) [IsProbabilityMeasure μ] {C : Set (Set X)} {d : ℕ} (hd : C.vcDimSet ≤ d)
    (hm : ∀ A ∈ C, NullMeasurableSet A μ) (hε : 0 < ε) (hε6 : ε ≤ 6) :
    ∃ G : Finset (Set X), ↑G ⊆ C ∧ (#G : ℝ) ≤ (6 / ε) ^ (2 * d) ∧
      ∀ A ∈ C, ∃ B ∈ G, μ.real (A ∆ B) < ε := by
  let R : SetRel (Set X) (Set X) := {p | μ.real (p.1 ∆ p.2) < ε}
  obtain ⟨N, -, hN⟩ := (SetRel.IsSeparated.empty (R := R)).exists_le_maximal (empty_subset C)
  have hbound (G : Finset (Set X)) (hG : ↑G ⊆ N) : (#G : ℝ) ≤ (6 / ε) ^ (2 * d) :=
    card_le_of_pairwise_le_measureReal_symmDiff hd (hG.trans hN.prop.1)
      (fun A hA ↦ hm A (hN.prop.1 (hG hA))) hε hε6
      fun A hA B hB hAB ↦ not_lt.1 fun h ↦ hN.prop.2 (hG hA) (hG hB) hAB h
  have hfin : N.Finite := by
    by_contra hinf
    obtain ⟨G, hG, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊(6 / ε) ^ (2 * d)⌋₊ + 1)
    have := hbound G hG
    rw [hcard] at this
    push_cast at this
    exact (Nat.lt_floor_add_one _).not_ge this
  have : Std.Refl fun A B ↦ (A, B) ∈ R := ⟨fun A ↦ by simpa [R] using hε⟩
  have : Std.Symm fun A B ↦ (A, B) ∈ R := ⟨fun A B h ↦ by
    simpa only [R, mem_ofPred_eq, symmDiff_comm] using h⟩
  refine ⟨hfin.toFinset, by simpa using hN.prop.1, hbound _ (by simp), fun A hA ↦ ?_⟩
  obtain ⟨B, hB, hAB⟩ := SetRel.IsCover.of_maximal_isSeparated hN hA
  exact ⟨B, hfin.mem_toFinset.2 hB, hAB⟩

end TauCeti
