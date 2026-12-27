/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.UniformOn
public import TauCeti.Statistics.Nonparametric.LinearRankStatistic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Probability.IdentDistrib
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.Perm
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Ranks
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Spearman's rank correlation and the Kruskal–Wallis statistic

This file formalizes the sample Pearson correlation (`sampleCorrelation`), Spearman's rank
correlation (`spearmanRho`), and the Kruskal–Wallis statistic (`kruskalWallis`), together with
their exact finite-sample null laws and moments under measures with null singletons.

* **Spearman's rank correlation**: `1 - 6 ∑ i, (R i - S i)² / (n (n² - 1))`. For `2 ≤ n` and
  injective coordinates, it equals `sampleCorrelation` of the rank vectors and lies in `[-1, 1]`.
  Under `Measure.pi fun _ : Fin n ↦ P₁.prod P₂`, its mean is `0` for `2 ≤ n` whenever `P₁`, `P₂` are
  σ-finite with null singletons (no topology required); for probability marginals with null
  singletons on second-countable order-closed spaces, it has the uniform-permutation law with
  variance `1 / (n - 1)` for `0 < n`.
* **Kruskal–Wallis statistic**: `12 / (N (N + 1)) ∑ j, R_j² / n_j - 3 (N + 1)`. For `0 < N`, it is
  nonnegative (even with ties), and for injective `x` equals
  `12 / (N (N + 1)) ∑ j, n_j (R_j / n_j - (N + 1) / 2)²`. Under an i.i.d. sample from a probability
  law with null singletons, it is distribution-free with mean `#(image g) - 1` for `0 < N` and
  `k - 1` when `g` is surjective.

## Main definitions

* `TauCeti.sampleCorrelation`, `TauCeti.spearmanRho`, `TauCeti.groupSize`, `TauCeti.groupRankSum`,
  `TauCeti.kruskalWallis`

## Main results

* `TauCeti.sampleCorrelation_mem_Icc`, `TauCeti.sampleCorrelation_self`
* `TauCeti.spearmanRho_eq_sampleCorrelation`, `TauCeti.spearmanRho_mem_Icc`
* `MeasureTheory.Measure.map_spearmanRho_pi`, `MeasureTheory.Measure.map_spearmanRho_pi_eq`,
  `MeasureTheory.Measure.integral_spearmanRho`, `MeasureTheory.Measure.variance_spearmanRho`
* `TauCeti.kruskalWallis_eq_sum_sq`, `TauCeti.kruskalWallis_nonneg`
* `MeasureTheory.Measure.map_kruskalWallis_pi`, `MeasureTheory.Measure.map_kruskalWallis_pi_eq`,
  `MeasureTheory.Measure.integral_kruskalWallis_of_pos`,
  `MeasureTheory.Measure.integral_kruskalWallis`

## References

* M. Hollander, D. A. Wolfe and E. Chicken, *Nonparametric Statistical Methods*, 3rd ed.,
  Wiley, 2014, Section 8.5, (8.64) and (8.71)–(8.72), pp. 428–429.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Examples 13.16
  and 13.22, pp. 180–181 and 184.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal

namespace TauCeti

/-! ### Elementary sums of one-based ranks -/

private theorem sum_range_add_one (n : ℕ) :
    ∑ k ∈ range n, ((k : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  rw [sum_add_distrib, sum_range_natCast, sum_const, card_range, nsmul_eq_mul]
  ring

private theorem sum_range_add_one_sub_avg_sq (n : ℕ) :
    ∑ k ∈ range n, (((k : ℝ) + 1) - ((n : ℝ) + 1) / 2) ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
  rw [sum_congr rfl fun (k : ℕ) _ ↦ show (((k : ℝ) + 1) - ((n : ℝ) + 1) / 2) ^ 2 =
      ((k : ℝ) + 1) ^ 2 - ((n : ℝ) + 1) * ((k : ℝ) + 1) + (((n : ℝ) + 1) / 2) ^ 2 by ring,
    sum_add_distrib, sum_sub_distrib, ← mul_sum,
    eq_div_of_mul_eq (by norm_num) (sum_range_natCast_add_one_sq_mul_six (R := ℝ) n),
    sum_range_add_one, sum_const, card_range, nsmul_eq_mul]; ring

private theorem sum_rank_of_injective {n : ℕ} {α M : Type*} [LinearOrder α] [AddCommMonoid M]
    {x : Fin n → α} (hx : Injective x) (f : ℕ → M) :
    ∑ i : Fin n, f (rank x i) = ∑ k ∈ range n, f (k + 1) := by
  simp_rw [fun i ↦ rank_eq_sort_symm_add_one x i fun _ h ↦ hx h]
  rw [Equiv.sum_comp (Tuple.sort x).symm fun k : Fin n ↦ f ((k : ℕ) + 1)]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ f (k + 1)) n

/-! ### Sample Pearson correlation -/

section SampleCorrelation
variable {ι : Type*} [Fintype ι]

/-- The **sample Pearson correlation** of two finite real vectors `u` and `v`. When either vector
is constant (or `ι` is empty), the denominator vanishes and the value is `0`. -/
def sampleCorrelation (u v : ι → ℝ) : ℝ :=
  let ubar : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i, u i
  let vbar : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i, v i
  (∑ i, (u i - ubar) * (v i - vbar)) /
    Real.sqrt ((∑ i, (u i - ubar) ^ 2) * ∑ i, (v i - vbar) ^ 2)

/-- The defining formula of the sample Pearson correlation. -/
theorem sampleCorrelation_def (u v : ι → ℝ) :
    sampleCorrelation u v =
      (∑ i, (u i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, u j) *
          (v i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, v j)) /
        Real.sqrt ((∑ i, (u i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, u j) ^ 2) *
          ∑ i, (v i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, v j) ^ 2) := (rfl)

/-- Sample correlation is symmetric in its two arguments. -/
theorem sampleCorrelation_comm (u v : ι → ℝ) : sampleCorrelation u v = sampleCorrelation v u := by
  simp only [sampleCorrelation_def]
  exact congrArg₂ (· / ·) (sum_congr rfl fun _ _ ↦ mul_comm _ _) (congrArg Real.sqrt (mul_comm _ _))

/-- A constant vector on the left has sample correlation `0` with every vector. -/
@[simp]
theorem sampleCorrelation_const_left (c : ℝ) (v : ι → ℝ) : sampleCorrelation (fun _ ↦ c) v = 0 := by
  simp only [sampleCorrelation_def, sum_const, card_univ, nsmul_eq_mul]
  rcases eq_or_ne (Fintype.card ι : ℝ) 0 with h0 | h0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (Nat.cast_eq_zero.1 h0); simp
  · simp [show (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * c) = c by field_simp]

/-- A constant vector on the right has sample correlation `0` with every vector. -/
@[simp]
theorem sampleCorrelation_const_right (u : ι → ℝ) (c : ℝ) : sampleCorrelation u (fun _ ↦ c) = 0 :=
  (sampleCorrelation_comm u _).trans (sampleCorrelation_const_left c u)

/-- Negating the second vector negates the sample correlation. -/
@[simp]
theorem sampleCorrelation_neg_right (u v : ι → ℝ) :
    sampleCorrelation u (-v) = -sampleCorrelation u v := by
  simp only [sampleCorrelation_def, Pi.neg_apply, sum_neg_distrib, mul_neg, sub_neg_eq_add,
    ← neg_div]
  refine congrArg₂ (· / ·) (by rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring) ?_
  congr 2; exact sum_congr rfl fun _ _ ↦ by ring

/-- Negating the first vector negates the sample correlation. -/
@[simp]
theorem sampleCorrelation_neg_left (u v : ι → ℝ) :
    sampleCorrelation (-u) v = -sampleCorrelation u v := by
  rw [sampleCorrelation_comm, sampleCorrelation_neg_right, sampleCorrelation_comm]

/-- The sample correlation of any two finite real vectors lies in `[-1, 1]`. -/
theorem sampleCorrelation_mem_Icc (u v : ι → ℝ) : sampleCorrelation u v ∈ Set.Icc (-1) 1 := by
  simp only [sampleCorrelation_def, Set.mem_Icc]
  set a : ι → ℝ := fun i ↦ u i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, u j
  set b : ι → ℝ := fun i ↦ v i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, v j
  by_cases hden : Real.sqrt ((∑ i, a i ^ 2) * ∑ i, b i ^ 2) = 0
  · rw [hden, div_zero]; norm_num
  · have hpos : 0 < Real.sqrt ((∑ i, a i ^ 2) * ∑ i, b i ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hden)
    rw [← abs_le, abs_div, abs_of_pos hpos, div_le_one hpos, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq univ a b)

/-- Every nonconstant vector has sample correlation `1` with itself. -/
theorem sampleCorrelation_self {u : ι → ℝ} (hu : ∃ i j, u i ≠ u j) : sampleCorrelation u u = 1 := by
  simp only [sampleCorrelation_def]
  set ubar : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ j, u j
  set S : ℝ := ∑ i, (u i - ubar) ^ 2
  have hS_ne : S ≠ 0 := fun h0 ↦ by
    have hall : ∀ i, u i = ubar := fun i ↦ sub_eq_zero.1 <| sq_eq_zero_iff.1 <|
      (sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (u k - ubar)).1 h0 i (mem_univ i)
    obtain ⟨i, j, hij⟩ := hu; exact hij ((hall i).trans (hall j).symm)
  rw [show ∑ i, (u i - ubar) * (u i - ubar) = S from sum_congr rfl fun _ _ ↦ (sq _).symm,
    Real.sqrt_mul_self (sum_nonneg fun _ _ ↦ sq_nonneg _), div_self hS_ne]

end SampleCorrelation

/-! ### Spearman's rank correlation -/

section SpearmanRho
variable {n : ℕ} {α β : Type*}

section Preorder
variable [Preorder α] [DecidableLE α] [Preorder β] [DecidableLE β]

/-- **Spearman's rank correlation** `1 - 6 ∑ i, (R i - S i)² / (n (n² - 1))` of a paired sample
`z : Fin n → α × β`, where `R` and `S` are the coordinatewise rank vectors (`TauCeti.rank`). -/
def spearmanRho (z : Fin n → α × β) : ℝ :=
  1 - 6 * (∑ i : Fin n, ((rank (Prod.fst ∘ z) i : ℝ) - (rank (Prod.snd ∘ z) i : ℝ)) ^ 2) /
    ((n : ℝ) * ((n : ℝ) ^ 2 - 1))

/-- The defining formula of Spearman's rank correlation. -/
theorem spearmanRho_def (z : Fin n → α × β) :
    spearmanRho z = 1 - 6 * (∑ i : Fin n,
      ((rank (Prod.fst ∘ z) i : ℝ) - (rank (Prod.snd ∘ z) i : ℝ)) ^ 2) /
        ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) := (rfl)

/-- When both coordinates have identical ranks, Spearman's rank correlation equals `1`. -/
theorem spearmanRho_eq_one_of_rank_eq {z : Fin n → α × β}
    (h : ∀ i, rank (Prod.fst ∘ z) i = rank (Prod.snd ∘ z) i) : spearmanRho z = 1 := by
  simp [spearmanRho_def, h]

/-- Spearman's rank correlation is a measurable function of the paired sample. -/
@[fun_prop]
theorem measurable_spearmanRho
    [TopologicalSpace α] [OrderClosedTopology α] [SecondCountableTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [OrderClosedTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [OpensMeasurableSpace β] :
    Measurable (spearmanRho (n := n) (α := α) (β := β)) := by
  have hcomp : spearmanRho (n := n) (α := α) (β := β) =
      (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦ 1 - 6 *
        (∑ i : Fin n, ((p.fst i : ℝ) - (p.snd i : ℝ)) ^ 2) / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))) ∘
      fun z : Fin n → α × β ↦ (rank (Prod.fst ∘ z), rank (Prod.snd ∘ z)) := rfl
  rw [hcomp]
  exact (measurable_of_countable _).comp
    ((measurable_ranks.comp (Measurable.of_eval fun i ↦ measurable_fst.comp
        (measurable_pi_apply i))).prodMk
      (measurable_ranks.comp (Measurable.of_eval fun i ↦ measurable_snd.comp
        (measurable_pi_apply i))))

end Preorder

section LinearOrder
variable [LinearOrder α] [LinearOrder β]

private theorem avg_rank_of_injective {x : Fin n → α} (hn : 0 < n) (hx : Injective x) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (rank x i : ℝ) = ((n : ℝ) + 1) / 2 := by
  rw [sum_rank_of_injective hx fun k ↦ (k : ℝ)]
  simpa only [Nat.cast_add, Nat.cast_one] using by
    rw [sum_range_add_one]; field_simp [Nat.cast_ne_zero.2 hn.ne']

/-- **Spearman's formula equals the sample correlation of ranks** (van der Vaart, Example 13.22):
for `2 ≤ n` and injective coordinate tuples (no ties in either coordinate), `spearmanRho z` is the
sample Pearson correlation of the two rank vectors. -/
theorem spearmanRho_eq_sampleCorrelation (hn : 2 ≤ n) {z : Fin n → α × β}
    (hfst : Injective (Prod.fst ∘ z)) (hsnd : Injective (Prod.snd ∘ z)) :
    spearmanRho z =
      sampleCorrelation (fun i ↦ (rank (Prod.fst ∘ z) i : ℝ))
        (fun i ↦ (rank (Prod.snd ∘ z) i : ℝ)) := by
  set R : Fin n → ℝ := fun i ↦ (rank (Prod.fst ∘ z) i : ℝ)
  set S : Fin n → ℝ := fun i ↦ (rank (Prod.snd ∘ z) i : ℝ)
  set m : ℝ := ((n : ℝ) + 1) / 2
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqR : ∑ i, (R i - m) ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 :=
    (sum_rank_of_injective hfst fun k ↦ ((k : ℝ) - m) ^ 2).trans
      (by simpa [m] using sum_range_add_one_sub_avg_sq n)
  have hsqS : ∑ i, (S i - m) ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 :=
    (sum_rank_of_injective hsnd fun k ↦ ((k : ℝ) - m) ^ 2).trans
      (by simpa [m] using sum_range_add_one_sub_avg_sq n)
  have hdiff : ∑ i : Fin n, ((rank (Prod.fst ∘ z) i : ℝ) - (rank (Prod.snd ∘ z) i : ℝ)) ^ 2 =
      ∑ i, (R i - m) ^ 2 - 2 * ∑ i, (R i - m) * (S i - m) + ∑ i, (S i - m) ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [sampleCorrelation_def, Fintype.card_fin, avg_rank_of_injective (by omega) hfst,
    avg_rank_of_injective (by omega) hsnd, spearmanRho_def, hdiff]
  simp only [show ((n : ℝ) + 1) / 2 = m from rfl, hsqR, hsqS,
    Real.sqrt_mul_self (by nlinarith : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12)]
  field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) ^ 2 - 1 ≠ 0 by nlinarith]; ring

/-- Without ties in either coordinate, Spearman's rank correlation lies in `[-1, 1]`. -/
theorem spearmanRho_mem_Icc {z : Fin n → α × β} (hfst : Injective (Prod.fst ∘ z))
    (hsnd : Injective (Prod.snd ∘ z)) : spearmanRho z ∈ Set.Icc (-1) 1 := by
  by_cases hn : 2 ≤ n
  · rw [spearmanRho_eq_sampleCorrelation hn hfst hsnd]; exact sampleCorrelation_mem_Icc _ _
  · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp [spearmanRho_def]

private theorem injective_fst_of_rank_add_eq {z : Fin n → α × β}
    (hrev : ∀ i, rank (Prod.fst ∘ z) i + rank (Prod.snd ∘ z) i = n + 1) :
    Injective (Prod.fst ∘ z) := by
  intro i j hij; by_contra hne
  set A := univ.filter fun k ↦ (Prod.fst ∘ z) k ≤ (Prod.fst ∘ z) i
  set B := univ.filter fun k ↦ (Prod.snd ∘ z) k ≤ (Prod.snd ∘ z) i
  have hAB : A ∪ B = univ := by
    ext k; simp only [A, B, mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases le_or_gt ((Prod.fst ∘ z) k) ((Prod.fst ∘ z) i) with h | h
    · exact Or.inl h
    · have := rank_lt_rank_iff.2 h; have := hrev i; have := hrev k
      exact Or.inr (rank_lt_rank_iff.1 (by omega)).le
  have hjB : j ∈ B := mem_filter.2 ⟨mem_univ _, (rank_eq_rank_iff.1 (by
    have := rank_eq_rank_iff.2 hij.symm; have := hrev i; have := hrev j; omega)).le⟩
  have h2 : 2 ≤ #(A ∩ B) := (card_pair hne).symm.trans_le <| card_le_card fun k hk ↦ by
    rcases mem_insert.1 hk with rfl | hk
    · simp [A, B]
    · rw [mem_singleton.1 hk]; exact mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, hij.symm.le⟩, hjB⟩
  have hcard := card_union_add_card_inter A B; rw [hAB, card_univ, Fintype.card_fin] at hcard
  have : #A + #B = n + 1 := by simpa [rank_def, A, B] using hrev i
  omega

/-- For `2 ≤ n` and reversed ranks `R i + S i = n + 1` (which forces both coordinates to be
tie-free), Spearman's rank correlation equals `-1`. -/
theorem spearmanRho_eq_neg_one_of_rank_add_eq (hn : 2 ≤ n) {z : Fin n → α × β}
    (hrev : ∀ i, rank (Prod.fst ∘ z) i + rank (Prod.snd ∘ z) i = n + 1) :
    spearmanRho z = -1 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdiff (i : Fin n) : ((rank (Prod.fst ∘ z) i : ℝ) - (rank (Prod.snd ∘ z) i : ℝ)) ^ 2 =
      4 * ((rank (Prod.fst ∘ z) i : ℝ) - ((n : ℝ) + 1) / 2) ^ 2 := by
    have hi : (rank (Prod.fst ∘ z) i : ℝ) + (rank (Prod.snd ∘ z) i : ℝ) = (n : ℝ) + 1 := by
      exact_mod_cast hrev i
    rw [show (rank (Prod.snd ∘ z) i : ℝ) = (n : ℝ) + 1 - (rank (Prod.fst ∘ z) i : ℝ) by linarith]
    ring
  rw [spearmanRho_def, sum_congr rfl fun i _ ↦ hdiff i, ← mul_sum,
    sum_rank_of_injective (injective_fst_of_rank_add_eq hrev)
      fun k ↦ ((k : ℝ) - ((n : ℝ) + 1) / 2) ^ 2]
  simp only [Nat.cast_add, Nat.cast_one, sum_range_add_one_sub_avg_sq]
  field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) ^ 2 - 1 ≠ 0 by nlinarith]; ring

end LinearOrder

end SpearmanRho

/-! ### The Kruskal–Wallis statistic -/

section KruskalWallis
variable {N k : ℕ} {α : Type*}

/-- The number of observations assigned to group `j` under `g : Fin N → Fin k`. -/
def groupSize (g : Fin N → Fin k) (j : Fin k) : ℕ := #{i : Fin N | g i = j}

section Preorder
variable [Preorder α] [DecidableLE α]

/-- The sum of pooled ranks of the observations in group `j`. -/
def groupRankSum (g : Fin N → Fin k) (x : Fin N → α) (j : Fin k) : ℝ :=
  ∑ i ∈ univ.filter (fun i ↦ g i = j), (rank x i : ℝ)

/-- The **Kruskal–Wallis statistic** `12 / (N (N + 1)) ∑ j, R_j² / n_j - 3 (N + 1)` for a group
assignment `g : Fin N → Fin k` and pooled sample `x : Fin N → α`. -/
def kruskalWallis (g : Fin N → Fin k) (x : Fin N → α) : ℝ :=
  12 / ((N : ℝ) * ((N : ℝ) + 1)) *
    (∑ j : Fin k, groupRankSum g x j ^ 2 / (groupSize g j : ℝ)) - 3 * ((N : ℝ) + 1)

/-- The defining formula of the Kruskal–Wallis statistic. -/
theorem kruskalWallis_def (g : Fin N → Fin k) (x : Fin N → α) :
    kruskalWallis g x =
      12 / ((N : ℝ) * ((N : ℝ) + 1)) *
        (∑ j : Fin k, groupRankSum g x j ^ 2 / (groupSize g j : ℝ)) - 3 * ((N : ℝ) + 1) := (rfl)

/-- The Kruskal–Wallis statistic is a measurable function of the pooled sample. -/
@[fun_prop]
theorem measurable_kruskalWallis [TopologicalSpace α] [OrderClosedTopology α]
    [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] (g : Fin N → Fin k) :
    Measurable (kruskalWallis (α := α) g) :=
  (measurable_of_countable fun r : Fin N → ℕ ↦ 12 / ((N : ℝ) * ((N : ℝ) + 1)) *
      (∑ j : Fin k, (∑ i ∈ univ.filter (fun i ↦ g i = j), (r i : ℝ)) ^ 2 /
        (groupSize g j : ℝ)) - 3 * ((N : ℝ) + 1)).comp measurable_ranks

private theorem sum_groupRankSum (g : Fin N → Fin k) (x : Fin N → α) :
    ∑ j : Fin k, groupRankSum g x j = ∑ i : Fin N, (rank x i : ℝ) :=
  Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) fun i ↦ (rank x i : ℝ)

end Preorder

/-- Each group rank sum is a linear rank statistic with the group indicator as coefficients and
the identity score function `a r = r`. -/
theorem groupRankSum_eq_linearRankStatistic (g : Fin N → Fin k) (x : Fin N → ℝ) (j : Fin k) :
    groupRankSum g x j =
      linearRankStatistic (fun i ↦ if g i = j then 1 else 0) (fun r ↦ (r : ℝ)) x := by
  simp [groupRankSum, linearRankStatistic_def, Finset.sum_filter]

private theorem groupSize_ne_zero_iff (g : Fin N → Fin k) (j : Fin k) :
    groupSize g j ≠ 0 ↔ j ∈ univ.image g := by
  simp only [groupSize, ne_eq, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_true_left,
    not_forall, not_not, mem_image, true_and]

private theorem sum_groupSize (g : Fin N → Fin k) : ∑ j : Fin k, groupSize g j = N := by
  simpa [groupSize] using (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N)))
    (t := (univ : Finset (Fin k))) (f := g) fun _ _ ↦ mem_univ _).symm

section LinearOrder
variable [LinearOrder α]

/-- **Centered mean-rank-deviation identity for the Kruskal–Wallis statistic** (van der Vaart,
Example 13.16): for `0 < N` and an injective pooled sample `x`, `kruskalWallis g x` equals
`12 / (N (N + 1)) ∑ j, n_j (R_j / n_j - (N + 1) / 2)²`. Empty groups contribute `0` to both
sides. -/
theorem kruskalWallis_eq_sum_sq (hN : 0 < N) (g : Fin N → Fin k) {x : Fin N → α}
    (hx : Injective x) :
    kruskalWallis g x =
      12 / ((N : ℝ) * ((N : ℝ) + 1)) *
        ∑ j : Fin k, (groupSize g j : ℝ) *
          (groupRankSum g x j / (groupSize g j : ℝ) - ((N : ℝ) + 1) / 2) ^ 2 := by
  have hterm (j : Fin k) :
      (groupSize g j : ℝ) * (groupRankSum g x j / (groupSize g j : ℝ) - ((N : ℝ) + 1) / 2) ^ 2 =
        groupRankSum g x j ^ 2 / (groupSize g j : ℝ) - ((N : ℝ) + 1) * groupRankSum g x j +
          (groupSize g j : ℝ) * (((N : ℝ) + 1) ^ 2 / 4) := by
    rcases eq_or_ne (groupSize g j) 0 with hj | hj
    · simp [show groupRankSum g x j = 0 by rw [groupRankSum, card_eq_zero.1 hj, sum_empty], hj]
    · have hjR : (groupSize g j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hj; field_simp [hjR]; ring
  have hsumN : ∑ j : Fin k, (groupSize g j : ℝ) = (N : ℝ) := by exact_mod_cast sum_groupSize g
  have hsumR : ∑ j : Fin k, groupRankSum g x j = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
    rw [sum_groupRankSum, sum_rank_of_injective hx fun r ↦ (r : ℝ)]; simpa using sum_range_add_one N
  rw [sum_congr rfl fun j _ ↦ hterm j, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
    hsumR, hsumN, kruskalWallis_def]
  field_simp [Nat.cast_ne_zero.2 hN.ne', show (N : ℝ) + 1 ≠ 0 by positivity]; ring

/-- For `0 < N`, the Kruskal–Wallis statistic is nonnegative (even in the presence of ties,
because tied observations receive their maximum rank). -/
theorem kruskalWallis_nonneg (hN : 0 < N) (g : Fin N → Fin k) (x : Fin N → α) :
    0 ≤ kruskalWallis g x := by
  have hsum_le : (N : ℝ) * ((N : ℝ) + 1) / 2 ≤ ∑ j : Fin k, groupRankSum g x j := by
    rw [sum_groupRankSum, ← Equiv.sum_comp (Tuple.sort x) fun i ↦ (rank x i : ℝ),
      ← sum_range_add_one N, ← Fin.sum_univ_eq_sum_range (fun m ↦ ((m : ℝ) + 1)) N]
    refine sum_le_sum fun m _ ↦ ?_
    have hcard : (m : ℕ) + 1 ≤ rank x (Tuple.sort x m) := by
      rw [← rank_comp_equiv x (Tuple.sort x) m, rank_def]
      simpa [Fin.card_Iic] using card_le_card (s := Iic m) fun l hl ↦
        mem_filter.2 ⟨mem_univ _, Tuple.monotone_sort x (mem_Iic.1 hl)⟩
    exact_mod_cast hcard
  have hsumN : ∑ j : Fin k, (groupSize g j : ℝ) = (N : ℝ) := by exact_mod_cast sum_groupSize g
  have hdiff : 0 ≤ ∑ j : Fin k, groupRankSum g x j ^ 2 / (groupSize g j : ℝ) -
      (∑ j : Fin k, groupRankSum g x j) ^ 2 / (N : ℝ) := by
    rw [← hsumN, Finset.sum_sq_div_sub_sq_sum_div univ fun j _ hj ↦ by
      rw [groupRankSum, card_eq_zero.1 (Nat.cast_eq_zero.1 hj), sum_empty]]
    exact sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hsq : (N : ℝ) * ((N : ℝ) + 1) ^ 2 / 4 ≤ (∑ j : Fin k, groupRankSum g x j) ^ 2 / (N : ℝ) :=
    (show (N : ℝ) * ((N : ℝ) + 1) ^ 2 / 4 = ((N : ℝ) * ((N : ℝ) + 1) / 2) ^ 2 / (N : ℝ) by
      field_simp [hNR.ne']; ring).trans_le
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsum_le 2) hNR.le)
  have hmul := mul_le_mul_of_nonneg_left (show (N : ℝ) * ((N : ℝ) + 1) ^ 2 / 4 ≤
      ∑ j : Fin k, groupRankSum g x j ^ 2 / (groupSize g j : ℝ) by linarith)
    (show (0 : ℝ) ≤ 12 / ((N : ℝ) * ((N : ℝ) + 1)) by positivity)
  rw [kruskalWallis_def]
  linarith [show 12 / ((N : ℝ) * ((N : ℝ) + 1)) * ((N : ℝ) * ((N : ℝ) + 1) ^ 2 / 4) =
      3 * ((N : ℝ) + 1) by field_simp [hNR.ne', (show (N : ℝ) + 1 ≠ 0 by positivity)]; ring]

/-- If all observations belong to a single group and have distinct values, the Kruskal–Wallis
statistic vanishes. -/
theorem kruskalWallis_eq_zero_of_const (hN : 0 < N) {g : Fin N → Fin k} {j₀ : Fin k}
    (hg : ∀ i, g i = j₀) {x : Fin N → α} (hx : Injective x) : kruskalWallis g x = 0 := by
  rw [kruskalWallis_eq_sum_sq hN g hx]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun j _ ↦ ?_)
  by_cases hj : j = j₀
  · subst hj
    have hsum : groupRankSum g x j = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
      simpa [groupRankSum, hg] using
        (sum_rank_of_injective hx fun r ↦ (r : ℝ)).trans (by simpa using sum_range_add_one N)
    rw [show groupSize g j = N by simp [groupSize, hg], hsum]
    field_simp [Nat.cast_ne_zero.2 hN.ne']; ring
  · simp [show groupSize g j = 0 by simp [groupSize, hg, Ne.symm hj]]

end LinearOrder
end KruskalWallis

/-! ### Private bridge: uniform permutation law and reference measure -/

section NullLawHelpers

private theorem map_rank_pi {n : ℕ} {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (P : Measure α) [IsProbabilityMeasure P] [NullSingletonClass P] :
    (Measure.pi fun _ : Fin n ↦ P).map (rank (α := α) (ι := Fin n)) =
      (uniformOn Set.univ : Measure (Equiv.Perm (Fin n))).map fun σ i ↦ (σ i : ℕ) + 1 := by
  refine Measure.ext_of_singleton fun r ↦ ?_
  rw [Measure.map_apply measurable_ranks (measurableSet_singleton r),
    Measure.map_apply (measurable_of_finite _) (measurableSet_singleton r)]
  by_cases hr : ∃ σ : Equiv.Perm (Fin n), ∀ i, r i = (σ i : ℕ) + 1
  · obtain ⟨σ, hσ⟩ := hr
    have h1 := P.measure_rank_eq_perm σ Set.univ
    simp only [Set.mem_univ, and_true, Set.ofPred_true, measure_univ, mul_one] at h1
    rw [show (rank (α := α) (ι := Fin n)) ⁻¹' {r} = {x | ∀ i, rank x i = (σ i : ℕ) + 1} by
        ext x; simp [funext_iff, hσ],
      show (fun τ : Equiv.Perm (Fin n) ↦ fun i ↦ (τ i : ℕ) + 1) ⁻¹' {r} = {σ} by
        ext τ; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, hσ, add_left_inj,
          Fin.val_inj, Equiv.ext_iff], h1]; simp [uniformOn_univ, Fintype.card_perm]
  · have hL : (Measure.pi fun _ : Fin n ↦ P) (rank ⁻¹' {r}) = 0 :=
      measure_mono_null (t := {x : Fin n → α | ¬ ∃ σ : Equiv.Perm (Fin n), ∀ i,
          rank x i = (σ i : ℕ) + 1}) (fun x hx ⟨σ, hσ⟩ ↦ hr ⟨σ, fun i ↦ by rw [← hx, hσ i]⟩)
        (ae_iff.1 (P.ae_exists_perm_rank_eq (n := n)))
    rw [hL, show (fun τ : Equiv.Perm (Fin n) ↦ fun i ↦ (τ i : ℕ) + 1) ⁻¹' {r} = ∅ from
      Set.eq_empty_iff_forall_notMem.2 fun τ h ↦ hr ⟨τ, fun i ↦ (congrFun h i).symm⟩,
      measure_empty]

private noncomputable def spearmanFromRank {n : ℕ} (r : Fin n → ℕ) : ℝ :=
  1 - 6 * (∑ i : Fin n, (((i : ℝ) + 1) - (r i : ℝ)) ^ 2) / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))

private theorem map_prod_uniformOn_spearman {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    ((uniformOn Set.univ : Measure (Equiv.Perm (Fin n))).prod (uniformOn Set.univ)).map
      (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
        1 - 6 * (∑ i : Fin n, (((p.fst i : ℝ) + 1) - ((p.snd i : ℝ) + 1)) ^ 2) /
          ((n : ℝ) * ((n : ℝ) ^ 2 - 1))) =
      (uniformOn Set.univ : Measure (Equiv.Perm (Fin n))).map
        fun σ ↦ spearmanFromRank fun i ↦ (σ i : ℕ) + 1 := by
  set u : Measure (Equiv.Perm (Fin n)) := uniformOn Set.univ
  set g : Equiv.Perm (Fin n) → ℝ := fun σ ↦ spearmanFromRank fun i ↦ (σ i : ℕ) + 1
  rw [show (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ 1 - 6 *
      (∑ i : Fin n, (((p.fst i : ℝ) + 1) - ((p.snd i : ℝ) + 1)) ^ 2) /
        ((n : ℝ) * ((n : ℝ) ^ 2 - 1))) = fun p ↦ g (p.snd * p.fst⁻¹) by
    ext ⟨σ, τ⟩; simp only [g, spearmanFromRank, Nat.cast_add, Nat.cast_one]; congr 3
    rw [← Equiv.sum_comp σ.symm (fun i : Fin n ↦ (((σ i : ℝ) + 1) - ((τ i : ℝ) + 1)) ^ 2)]
    exact sum_congr rfl fun j _ ↦ by simp [Equiv.Perm.mul_apply]]
  ext S hS
  rw [Measure.map_apply (measurable_of_finite _) hS,
    Measure.prod_apply ((measurable_of_finite _) hS), Measure.map_apply (measurable_of_finite _) hS]
  have hslice (σ : Equiv.Perm (Fin n)) : u (Prod.mk σ ⁻¹' ((fun p : Equiv.Perm (Fin n) ×
      Equiv.Perm (Fin n) ↦ g (p.snd * p.fst⁻¹)) ⁻¹' S)) = u (g ⁻¹' S) :=
    ((Equiv.mulRight σ⁻¹).measurePreserving_uniformOn_univ
      (measurable_of_finite _)).measure_preimage ((measurable_of_finite _) hS).nullMeasurableSet
  simp_rw [hslice]; simp

private theorem spearmanFromRank_ae_eq_linearRankStatistic {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)),
      spearmanFromRank (rank y) =
        12 / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) *
          linearRankStatistic (fun i : Fin n ↦ (i : ℝ) + 1) (fun k ↦ (k : ℝ)) y -
          3 * ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
  filter_upwards [(volume.restrict (Set.Ioc (0 : ℝ) 1)).ae_sum_rank_eq (n := n)
    fun k ↦ (k : ℝ) ^ 2] with y hy
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : ∑ i : Fin n, (((i : ℝ) + 1) - (rank y i : ℝ)) ^ 2 =
      ∑ i : Fin n, ((i : ℝ) + 1) ^ 2 -
        2 * linearRankStatistic (fun i : Fin n ↦ (i : ℝ) + 1) (fun k ↦ (k : ℝ)) y +
        ∑ i : Fin n, (rank y i : ℝ) ^ 2 := by
    simp only [linearRankStatistic_def, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [spearmanFromRank, hexp, Fin.sum_univ_eq_sum_range (fun k ↦ ((k : ℝ) + 1) ^ 2) n, hy]
  simp only [Nat.cast_add, Nat.cast_one,
    eq_div_of_mul_eq (by norm_num) (sum_range_natCast_add_one_sq_mul_six (R := ℝ) n)]
  field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith,
    show (n : ℝ) ^ 2 - 1 ≠ 0 by nlinarith]; ring

private theorem variance_spearmanFromRank_volume_Ioc {n : ℕ} (hn : 2 ≤ n) :
    Var[fun y : Fin n → ℝ ↦ spearmanFromRank (rank y); Measure.pi fun _ : Fin n ↦
      volume.restrict (Set.Ioc (0 : ℝ) 1)] = 1 / ((n : ℝ) - 1) := by
  set U : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  set μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ U
  set c : Fin n → ℝ := fun i ↦ (i : ℝ) + 1; set a : ℕ → ℝ := fun k ↦ (k : ℝ)
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (n : ℝ) ≠ 0 := by linarith
  have hsq0 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hc : ∑ i : Fin n, c i = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((k : ℝ) + 1)) n, sum_range_add_one]
  have ha : ∑ k ∈ range n, a (k + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    simpa [a] using sum_range_add_one n
  have hmeas : AEStronglyMeasurable (fun y ↦ 12 / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) *
      linearRankStatistic c a y) μ :=
    ((measurable_linearRankStatistic c a).const_mul _).aestronglyMeasurable
  have hc_sq : ∑ i : Fin n, (c i - ((n : ℝ) + 1) / 2) ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (((k : ℝ) + 1) - ((n : ℝ) + 1) / 2) ^ 2) n]
    exact sum_range_add_one_sub_avg_sq n
  rw [variance_congr (spearmanFromRank_ae_eq_linearRankStatistic hn),
    variance_sub_const hmeas, variance_const_mul, U.variance_linearRankStatistic,
    hc, ha, show (n : ℝ)⁻¹ * ((n : ℝ) * ((n : ℝ) + 1) / 2) = ((n : ℝ) + 1) / 2 by field_simp [h1],
    hc_sq, show ∑ k ∈ range n, (a (k + 1) - ((n : ℝ) + 1) / 2) ^ 2 =
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 by simpa [a] using sum_range_add_one_sub_avg_sq n]
  field_simp [h1, hsq0]

private theorem sum_perm_spearmanRho_eq_zero {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (hn : 2 ≤ n) {x : Fin n → α} {y : Fin n → β} (hx : Injective x) (hy : Injective y) :
    ∑ τ : Equiv.Perm (Fin n), spearmanRho (fun i ↦ (x (τ i), y i)) = 0 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (n : ℝ) ≠ 0 := by linarith
  have hsq : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hperm (i : Fin n) :
      ∑ τ : Equiv.Perm (Fin n), ((rank x (τ i) : ℝ) - (rank y i : ℝ)) ^ 2 =
        ((n.factorial : ℝ) / (n : ℝ)) * ∑ j : Fin n, ((rank x j : ℝ) - (rank y i : ℝ)) ^ 2 := by
    let f : Fin n → ℝ := fun j ↦ ((rank x j : ℝ) - (rank y i : ℝ)) ^ 2
    have hmul := Equiv.Perm.sum_sum_apply f
    simp_rw [fun k ↦ Equiv.Perm.sum_apply_eq_sum_apply f k i] at hmul
    simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, f] at hmul
    field_simp [h1]; linarith
  have hsq_sum : ∑ i : Fin n, ∑ j : Fin n, ((rank x j : ℝ) - (rank y i : ℝ)) ^ 2 =
      (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 6 := by
    have hs := sum_range_natCast (K := ℝ) n
    simp_rw [fun i ↦ sum_rank_of_injective hx fun a ↦ ((a : ℝ) - (rank y i : ℝ)) ^ 2]
    rw [sum_comm]
    simp_rw [fun a ↦ sum_rank_of_injective hy fun b ↦ (((a + 1 : ℕ) : ℝ) - (b : ℝ)) ^ 2]
    simp only [Nat.cast_add, Nat.cast_one, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const,
      card_range, nsmul_eq_mul, ← mul_sum, ← sum_mul, hs,
      eq_div_of_mul_eq (by norm_num) (sum_range_natCast_add_one_sq_mul_six (R := ℝ) n)]; ring
  simp only [spearmanRho_def, sum_sub_distrib, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← sum_div, ← mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ (i : Fin n) (τ : Equiv.Perm (Fin n)),
      rank (Prod.fst ∘ fun j ↦ (x (τ j), y j)) i = rank x (τ i) from
      fun i τ ↦ rank_comp_equiv x τ i,
    show ∀ (i : Fin n) (τ : Equiv.Perm (Fin n)),
      rank (Prod.snd ∘ fun j ↦ (x (τ j), y j)) i = rank y i from fun _ _ ↦ rfl,
    hperm, ← mul_sum, hsq_sum]
  field_simp [h1, hsq]; ring

private theorem sum_indicator_sub_avg_sq {N k : ℕ} (g : Fin N → Fin k) (j : Fin k) :
    ∑ i : Fin N, ((if g i = j then (1 : ℝ) else 0) -
          (N : ℝ)⁻¹ * ∑ l : Fin N, if g l = j then (1 : ℝ) else 0) ^ 2 =
      (groupSize g j : ℝ) * ((N : ℝ) - (groupSize g j : ℝ)) / (N : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hN; · simp [groupSize]
  set c : Fin N → ℝ := fun i ↦ if g i = j then 1 else 0
  have hc_sum : ∑ i : Fin N, c i = (groupSize g j : ℝ) := by simp [c, groupSize]
  have hexp (i : Fin N) : (c i - (N : ℝ)⁻¹ * (groupSize g j : ℝ)) ^ 2 =
      c i - 2 * ((N : ℝ)⁻¹ * (groupSize g j : ℝ)) * c i +
        ((N : ℝ)⁻¹ * (groupSize g j : ℝ)) ^ 2 := by
    have hci : c i ^ 2 = c i := by simp only [c]; split_ifs <;> norm_num
    linear_combination hci
  rw [show (∑ l : Fin N, if g l = j then (1 : ℝ) else 0) = (groupSize g j : ℝ) from hc_sum,
    sum_congr rfl fun i _ ↦ hexp i, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    hc_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.2 hN]; ring

private theorem variance_groupRankSum_volume_Ioc {N k : ℕ} (g : Fin N → Fin k) (j : Fin k) :
    variance (fun x ↦ groupRankSum g x j)
      (Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) =
      (groupSize g j : ℝ) * ((N : ℝ) - (groupSize g j : ℝ)) * ((N : ℝ) + 1) / 12 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [groupSize, groupRankSum, variance_eq_integral aemeasurable_const]
  rw [show (fun x ↦ groupRankSum g x j) = linearRankStatistic
        (fun i ↦ if g i = j then 1 else 0) (fun r ↦ (r : ℝ)) from
      funext fun x ↦ groupRankSum_eq_linearRankStatistic g x j,
    (volume.restrict (Set.Ioc (0 : ℝ) 1)).variance_linearRankStatistic]
  rcases eq_or_ne N 1 with rfl | hN1
  · have hle : groupSize g j ≤ 1 := by
      simpa [groupSize] using card_filter_le (univ : Finset (Fin 1)) (fun i ↦ g i = j)
    rcases (show groupSize g j = 0 ∨ groupSize g j = 1 by omega) with h | h <;> simp [h]
  · have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
    have hNR : (N : ℝ) ≠ 0 := by linarith
    have ha_avg : (N : ℝ)⁻¹ * ∑ l ∈ range N, ((l + 1 : ℕ) : ℝ) = ((N : ℝ) + 1) / 2 := by
      simp only [Nat.cast_add, Nat.cast_one]; rw [sum_range_add_one]; field_simp [hNR]
    rw [sum_indicator_sub_avg_sq g j, ha_avg]
    simp only [Nat.cast_add, Nat.cast_one, sum_range_add_one_sub_avg_sq]
    field_simp [hNR, show (N : ℝ) - 1 ≠ 0 by linarith]; ring

private theorem integral_groupRankSum_sq_volume_Ioc {N k : ℕ} (g : Fin N → Fin k) (j : Fin k) :
    ∫ x, groupRankSum g x j ^ 2
      ∂(Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) =
      (groupSize g j : ℝ) * ((N : ℝ) - (groupSize g j : ℝ)) * ((N : ℝ) + 1) / 12 +
        (groupSize g j : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2 / 4 := by
  rcases eq_or_ne N 0 with rfl | hN0; · simp [groupSize, groupRankSum]
  set U : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hmem : MemLp (fun x ↦ groupRankSum g x j) 2 (Measure.pi fun _ : Fin N ↦ U) :=
    MemLp.of_bound (C := (N : ℝ) ^ 2) (by
      simp_rw [groupRankSum_eq_linearRankStatistic]
      exact (measurable_linearRankStatistic _ _).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      rw [groupRankSum, Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
      exact ((sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _).trans
        (sum_le_sum (g := fun _ : Fin N ↦ (N : ℝ)) fun i _ ↦ by
          exact_mod_cast (rank_le_card x i).trans_eq (Fintype.card_fin N))).trans_eq (by simp [sq]))
  have hmean : ∫ x, groupRankSum g x j ∂(Measure.pi fun _ : Fin N ↦ U) =
      (groupSize g j : ℝ) * ((N : ℝ) + 1) / 2 := by
    simp_rw [groupRankSum_eq_linearRankStatistic]; rw [U.integral_linearRankStatistic]
    simp only [Nat.cast_add, Nat.cast_one, sum_range_add_one,
      show ∑ i : Fin N, (if g i = j then (1 : ℝ) else 0) = (groupSize g j : ℝ) by simp [groupSize]]
    field_simp [Nat.cast_ne_zero.2 hN0]
  have hsq : ∫ x, groupRankSum g x j ^ 2 ∂(Measure.pi fun _ : Fin N ↦ U) =
      Var[fun x ↦ groupRankSum g x j; Measure.pi fun _ : Fin N ↦ U] +
        (∫ x, groupRankSum g x j ∂(Measure.pi fun _ : Fin N ↦ U)) ^ 2 := by
    simpa [Pi.pow_apply] using eq_add_of_sub_eq (variance_eq_sub hmem).symm
  rw [hsq, variance_groupRankSum_volume_Ioc g j, hmean]; ring

private theorem integral_kruskalWallis_volume_Ioc {N k : ℕ} (hN : 0 < N) (g : Fin N → Fin k) :
    ∫ x, kruskalWallis g x
      ∂(Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) =
      (#(univ.image g) : ℝ) - 1 := by
  set μ := Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hint (j : Fin k) : Integrable (fun x ↦ groupRankSum g x j ^ 2 / (groupSize g j : ℝ)) μ :=
    (μ.integrable_comp_ranks fun s ↦
      (∑ i ∈ univ.filter (fun i ↦ g i = j), (s i : ℝ)) ^ 2).div_const _
  simp only [kruskalWallis_def]
  rw [integral_sub ((integrable_finsetSum _ fun j _ ↦ hint j).const_mul _) (integrable_const _),
    integral_const_mul, integral_finsetSum _ fun j _ ↦ hint j, integral_const, probReal_univ,
    one_smul]
  have hterm (j : Fin k) : ∫ x, groupRankSum g x j ^ 2 / (groupSize g j : ℝ) ∂μ =
      if j ∈ univ.image g then ((N : ℝ) - (groupSize g j : ℝ)) * ((N : ℝ) + 1) / 12 +
          (groupSize g j : ℝ) * ((N : ℝ) + 1) ^ 2 / 4 else 0 := by
    rw [integral_div, integral_groupRankSum_sq_volume_Ioc g j]
    by_cases hj : j ∈ univ.image g
    · simp only [hj, ite_true]
      field_simp [Nat.cast_ne_zero.2 ((groupSize_ne_zero_iff g j).2 hj)]
    · simp [hj, not_ne_iff.1 ((groupSize_ne_zero_iff g j).not.2 hj)]
  have hsum_sz : ∑ j ∈ univ.image g, (groupSize g j : ℝ) = (N : ℝ) := by
    rw [sum_subset (subset_univ _) fun j _ hj ↦ by
      simp [not_ne_iff.1 ((groupSize_ne_zero_iff g j).not.2 hj)]]
    exact_mod_cast sum_groupSize g
  simp_rw [hterm, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [sum_add_distrib, ← sum_div, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← sum_div, ← sum_mul, hsum_sz]
  field_simp [Nat.cast_ne_zero.2 hN.ne', show (N : ℝ) + 1 ≠ 0 by positivity]; ring

end NullLawHelpers
end TauCeti

/-! ### Exact null laws and moments under `MeasureTheory.Measure` -/

namespace MeasureTheory.Measure
open TauCeti

section SpearmanNull
variable {n : ℕ} {α β : Type*}
variable [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
variable [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
variable [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β]
variable [SecondCountableTopology β] [MeasurableSpace β] [OpensMeasurableSpace β]

section SpearmanProb
variable (P₁ : Measure α) (P₂ : Measure β) [IsProbabilityMeasure P₁] [NullSingletonClass P₁]
variable [IsProbabilityMeasure P₂] [NullSingletonClass P₂]

/-- **Exact null law of Spearman's rank correlation**: for i.i.d. pairs with independent coordinates
from probability laws with null singletons, `spearmanRho` has the uniform-permutation law. -/
theorem map_spearmanRho_pi
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    (Measure.pi fun _ : Fin n ↦ P₁.prod P₂).map spearmanRho =
      (uniformOn Set.univ : Measure (Equiv.Perm (Fin n))).map fun σ ↦
        1 - 6 * (∑ i : Fin n, (((i : ℝ) + 1) - ((σ i : ℝ) + 1)) ^ 2) /
          ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by
  let F : (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun p ↦
    1 - 6 * (∑ i : Fin n, ((p.fst i : ℝ) - (p.snd i : ℝ)) ^ 2) / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))
  have hmp := measurePreserving_arrowProdEquivProdArrow α β (Fin n) (fun _ ↦ P₁) (fun _ ↦ P₂)
  rw [show (spearmanRho (n := n) (α := α) (β := β)) =
      (F ∘ Prod.map rank rank) ∘ MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n) from rfl,
    ← Measure.map_map ((measurable_of_countable F).comp (measurable_ranks.prodMap measurable_ranks))
      hmp.measurable, hmp.map_eq, ← Measure.map_map (measurable_of_countable F)
      (measurable_ranks.prodMap measurable_ranks),
    ← Measure.map_prod_map _ _ measurable_ranks measurable_ranks, map_rank_pi P₁, map_rank_pi P₂,
    Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _),
    Measure.map_map (measurable_of_countable F)
      ((measurable_of_finite _).prodMap (measurable_of_finite _))]
  simpa only [F, spearmanFromRank, Function.comp_def, Prod.map_fst, Prod.map_snd, Nat.cast_add,
    Nat.cast_one] using map_prod_uniformOn_spearman (n := n)

/-- **Distribution-freeness of Spearman's rank correlation**: under independent coordinates from
probability laws with null singletons, the law of `spearmanRho` does not depend on `P₁`, `P₂`. -/
theorem map_spearmanRho_pi_eq
    {γ : Type*} [LinearOrder γ] [TopologicalSpace γ] [OrderClosedTopology γ]
    [SecondCountableTopology γ] [MeasurableSpace γ] [OpensMeasurableSpace γ]
    {δ : Type*} [LinearOrder δ] [TopologicalSpace δ] [OrderClosedTopology δ]
    [SecondCountableTopology δ] [MeasurableSpace δ] [OpensMeasurableSpace δ]
    (Q₁ : Measure γ) (Q₂ : Measure δ) [IsProbabilityMeasure Q₁] [NullSingletonClass Q₁]
    [IsProbabilityMeasure Q₂] [NullSingletonClass Q₂] :
    (Measure.pi fun _ : Fin n ↦ P₁.prod P₂).map spearmanRho =
      (Measure.pi fun _ : Fin n ↦ Q₁.prod Q₂).map spearmanRho := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  rw [map_spearmanRho_pi P₁ P₂, map_spearmanRho_pi Q₁ Q₂]

private theorem identDistrib_spearmanRho_volume_Ioc :
    IdentDistrib (spearmanRho (n := n) (α := α) (β := β))
      (fun y : Fin n → ℝ ↦ spearmanFromRank (rank y))
      (Measure.pi fun _ : Fin n ↦ P₁.prod P₂)
      (Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  refine ⟨measurable_spearmanRho.aemeasurable,
    ((measurable_of_countable spearmanFromRank).comp measurable_ranks).aemeasurable, ?_⟩
  rw [map_spearmanRho_pi P₁ P₂,
    show (fun y : Fin n → ℝ ↦ spearmanFromRank (rank y)) = spearmanFromRank ∘ rank from rfl,
    ← Measure.map_map (measurable_of_countable spearmanFromRank) measurable_ranks,
    map_rank_pi (volume.restrict (Set.Ioc (0 : ℝ) 1)),
    Measure.map_map (measurable_of_countable spearmanFromRank) (measurable_of_finite _)]
  congr 1; ext σ; simp [spearmanFromRank]

/-- **Null variance of Spearman's rank correlation** (Hollander–Wolfe–Chicken, (8.72)): for `0 < n`
and independent coordinates from probability laws with null singletons, `Var r_s = 1 / (n - 1)`
(at `n = 1` both sides are `0`). -/
theorem variance_spearmanRho (hn : 0 < n) :
    Var[spearmanRho; Measure.pi fun _ : Fin n ↦ P₁.prod P₂] = 1 / ((n : ℝ) - 1) := by
  rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn2
  · rw [show (spearmanRho (n := 1) (α := α) (β := β)) = fun _ ↦ 1 from
      funext fun _ ↦ by simp [spearmanRho_def], variance_eq_integral aemeasurable_const]; simp
  · exact (identDistrib_spearmanRho_volume_Ioc P₁ P₂).variance_eq.trans
      (variance_spearmanFromRank_volume_Ioc (by omega))

end SpearmanProb
end SpearmanNull

private theorem measure_pi_eq_zero_of_not_injective {m : ℕ} {γ : Type*} [MeasurableSpace γ]
    (P : Measure γ) [SigmaFinite P] [NullSingletonClass P] {E : Set (Fin m → γ)}
    (hE : MeasurableSet E) (hni : ∀ x ∈ E, ¬ Injective x) :
    (Measure.pi fun _ : Fin m ↦ P) E = 0 := by
  induction m with
  | zero =>
    rw [Set.eq_empty_of_forall_notMem fun x hx ↦ hni x hx (injective_of_subsingleton x),
      measure_empty]
  | succ m ih =>
    have hfc := Measure.measurePreserving_finCons_succ fun _ : Fin (m + 1) ↦ P
    rw [← hfc.measure_preimage hE.nullMeasurableSet, Measure.prod_apply_symm (hfc.measurable hE)]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right (hfc.measurable hE))).2 ?_
    filter_upwards [ae_iff.2 (ih (measurable_measure_prodMk_right (hfc.measurable hE)
        (measurableSet_singleton 0).compl) fun x hx hxi ↦ hx <| measure_mono_null
        (t := Set.range x) (fun a ha ↦ by
          by_contra har
          exact hni _ ha (Fin.cons_injective_of_injective har hxi))
        (by
          rw [Set.range_eq_iUnion]
          exact measure_iUnion_null fun i ↦ measure_singleton (μ := P) _))]
      with x hx; simpa using hx

private theorem ae_eq_zero_of_injective_pair {n : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (P₁ : Measure α) (P₂ : Measure β)
    [SigmaFinite P₁] [NullSingletonClass P₁] [SigmaFinite P₂] [NullSingletonClass P₂]
    {g : (Fin n → α) × (Fin n → β) → ℝ}
    (hg : AEStronglyMeasurable g
      ((Measure.pi fun _ : Fin n ↦ P₁).prod (Measure.pi fun _ : Fin n ↦ P₂)))
    (hzero : ∀ x y, Injective x → Injective y → g (x, y) = 0) :
    g =ᵐ[(Measure.pi fun _ : Fin n ↦ P₁).prod (Measure.pi fun _ : Fin n ↦ P₂)] fun _ ↦ 0 := by
  let ν := (Measure.pi fun _ : Fin n ↦ P₁).prod (Measure.pi fun _ : Fin n ↦ P₂)
  set g' := hg.mk g
  obtain ⟨N₀, hN₀sub, hN₀meas, hN₀zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 hg.ae_eq_mk)
  let E : Set ((Fin n → α) × (Fin n → β)) := {p | g' p ≠ 0} \ N₀
  have hE : MeasurableSet E :=
    (hg.stronglyMeasurable_mk.measurable
      (measurableSet_singleton 0).compl).diff hN₀meas
  have hE0 : ν E = 0 := by
    rw [Measure.prod_apply hE]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hE)).2 ?_
    filter_upwards [ae_iff.2 (measure_pi_eq_zero_of_not_injective P₁
        (measurable_measure_prodMk_left hE (measurableSet_singleton 0).compl) fun x hx hxi ↦ hx <|
        measure_pi_eq_zero_of_not_injective P₂ (measurable_prodMk_left hE) fun y hy hyi ↦
          hy.left <| by
            rw [show g' (x, y) = g (x, y) from (not_not.1 fun hne ↦ hy.right (hN₀sub hne)).symm]
            exact hzero x y hxi hyi)]
      with x hx; simpa using hx
  have hg0 : g =ᵐ[ν] fun _ ↦ 0 := ae_iff.2 (measure_mono_null (t := E ∪ N₀) (fun p hp ↦ by
    by_cases hN : p ∈ N₀
    · exact Or.inr hN
    · exact Or.inl ⟨by simpa [not_not.1 fun hne ↦ hN (hN₀sub hne)] using hp, hN⟩)
    (measure_union_null hE0 hN₀zero))
  exact hg0

/-- **Null mean of Spearman's rank correlation** (Hollander–Wolfe–Chicken, (8.71)): for `2 ≤ n`
and independent coordinates from σ-finite measures with null singletons (in particular, probability
laws with null singletons), `E r_s = 0`. -/
theorem integral_spearmanRho {n : ℕ} {α β : Type*} [LinearOrder α] [MeasurableSpace α]
    [LinearOrder β] [MeasurableSpace β] (P₁ : Measure α) (P₂ : Measure β) [SigmaFinite P₁]
    [NullSingletonClass P₁] [SigmaFinite P₂] [NullSingletonClass P₂] (hn : 2 ≤ n) :
    ∫ z, spearmanRho z ∂(Measure.pi fun _ : Fin n ↦ P₁.prod P₂) = 0 := by
  let f : (Fin n → α) × (Fin n → β) → ℝ := fun p ↦ spearmanRho fun i ↦ (p.fst i, p.snd i)
  let ν := (Measure.pi fun _ : Fin n ↦ P₁).prod (Measure.pi fun _ : Fin n ↦ P₂)
  have hmp := measurePreserving_arrowProdEquivProdArrow α β (Fin n) (fun _ ↦ P₁) (fun _ ↦ P₂)
  rw [show (spearmanRho (n := n) (α := α) (β := β)) =
      fun z ↦ f (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n) z) from rfl,
    hmp.integral_comp' (g := f)]
  by_cases hInt : Integrable f ν
  · let e (τ : Equiv.Perm (Fin n)) : ((Fin n → α) × (Fin n → β)) ≃ᵐ (Fin n → α) × (Fin n → β) :=
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ α) τ.symm).prodCongr (MeasurableEquiv.refl _)
    have hτ (τ : Equiv.Perm (Fin n)) : MeasurePreserving (e τ) ν ν :=
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ P₁) τ.symm).prod (MeasurePreserving.id _)
    let g : (Fin n → α) × (Fin n → β) → ℝ := fun p ↦ ∑ τ : Equiv.Perm (Fin n), f (e τ p)
    have hIntg : Integrable g ν := integrable_finsetSum _ fun τ _ ↦
      ((hτ τ).integrable_comp_emb (e τ).measurableEmbedding).2 hInt
    have hg_int : ∫ p, g p ∂ν = (n.factorial : ℝ) * ∫ p, f p ∂ν := by
      rw [show (fun p ↦ g p) = fun p ↦ ∑ τ : Equiv.Perm (Fin n), (f ∘ e τ) p from rfl,
        integral_finsetSum _ fun τ _ ↦
          ((hτ τ).integrable_comp_emb (e τ).measurableEmbedding).2 hInt]
      simp_rw [show ∀ τ, ∫ p, (f ∘ e τ) p ∂ν = ∫ p, f p ∂ν from
        fun τ ↦ (hτ τ).integral_comp' (g := f)]; simp [Fintype.card_perm]
    have hg0 : g =ᵐ[ν] fun _ ↦ 0 := by
      refine ae_eq_zero_of_injective_pair P₁ P₂ hIntg.aestronglyMeasurable fun x y hxi hyi ↦ ?_
      have he (τ : Equiv.Perm (Fin n)) : e τ (x, y) = (fun i ↦ x (τ i), y) := by
        refine Prod.ext (funext fun i ↦ ?_) rfl
        change Equiv.piCongrLeft (fun _ : Fin n ↦ α) τ.symm x i = x (τ i)
        exact (Equiv.piCongrLeft_apply_eq_cast _ i).trans (cast_eq _ _)
      simpa [g, f, he] using sum_perm_spearmanRho_eq_zero hn hxi hyi
    have h0 : (n.factorial : ℝ) * ∫ p, f p ∂ν = 0 := by
      rw [← hg_int, integral_congr_ae hg0, integral_zero]
    exact (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))
  · exact integral_undef hInt

section KruskalWallisNull
variable {N k : ℕ} {α : Type*}
variable [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
variable [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
variable (P : Measure α) [IsProbabilityMeasure P] [NullSingletonClass P]

/-- **Exact null law of the Kruskal–Wallis statistic**: under an i.i.d. sample from a probability
law with null singletons, `kruskalWallis g` has the pushforward law of the uniform permutation on
`Fin N`. -/
theorem map_kruskalWallis_pi
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (g : Fin N → Fin k) :
    (Measure.pi fun _ : Fin N ↦ P).map (kruskalWallis g) =
      (uniformOn Set.univ : Measure (Equiv.Perm (Fin N))).map fun σ ↦
        12 / ((N : ℝ) * ((N : ℝ) + 1)) *
          (∑ j : Fin k, (∑ i ∈ univ.filter (fun i ↦ g i = j), ((σ i : ℝ) + 1)) ^ 2 /
            (groupSize g j : ℝ)) - 3 * ((N : ℝ) + 1) := by
  let F : (Fin N → ℕ) → ℝ := fun r ↦ 12 / ((N : ℝ) * ((N : ℝ) + 1)) * (∑ j : Fin k,
      (∑ i ∈ univ.filter (fun i ↦ g i = j), (r i : ℝ)) ^ 2 / (groupSize g j : ℝ)) -
    3 * ((N : ℝ) + 1)
  rw [show (kruskalWallis (α := α) g) = F ∘ rank from rfl,
    ← Measure.map_map (measurable_of_countable F) measurable_ranks, map_rank_pi P,
    Measure.map_map (measurable_of_countable F) (measurable_of_finite _)]
  congr 1; ext σ; simp [F]

/-- **Distribution-freeness of the Kruskal–Wallis statistic**: under an i.i.d. sample from a
probability law with null singletons, the law of `kruskalWallis g` does not depend on `P`. -/
theorem map_kruskalWallis_pi_eq
    {β : Type*} [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [OpensMeasurableSpace β]
    (Q : Measure β) [IsProbabilityMeasure Q] [NullSingletonClass Q] (g : Fin N → Fin k) :
    (Measure.pi fun _ : Fin N ↦ P).map (kruskalWallis g) =
      (Measure.pi fun _ : Fin N ↦ Q).map (kruskalWallis g) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin N)) := ⟨fun _ ↦ trivial⟩
  rw [map_kruskalWallis_pi P g, map_kruskalWallis_pi Q g]

/-- **Null mean of the Kruskal–Wallis statistic** for an arbitrary group map `g : Fin N → Fin k`
with `0 < N`: under an i.i.d. sample from a probability law with null singletons, `E H` equals
one less than the number of nonempty groups. -/
theorem integral_kruskalWallis_of_pos (hN : 0 < N) (g : Fin N → Fin k) :
    ∫ x, kruskalWallis g x ∂(Measure.pi fun _ : Fin N ↦ P) = (#(univ.image g) : ℝ) - 1 :=
  (IdentDistrib.mk (measurable_kruskalWallis g).aemeasurable
    (measurable_kruskalWallis g).aemeasurable
    (map_kruskalWallis_pi_eq P (volume.restrict (Set.Ioc (0 : ℝ) 1)) g)).integral_eq.trans
    (integral_kruskalWallis_volume_Ioc hN g)

/-- **Null mean of the Kruskal–Wallis statistic**: for `0 < N` and a surjective group map
`g : Fin N → Fin k` (every group nonempty), under an i.i.d. sample from a probability law with
null singletons, `E H = k - 1`. -/
theorem integral_kruskalWallis (hN : 0 < N) {g : Fin N → Fin k} (hg : Surjective g) :
    ∫ x, kruskalWallis g x ∂(Measure.pi fun _ : Fin N ↦ P) = (k : ℝ) - 1 := by
  rw [integral_kruskalWallis_of_pos P hN g,
    show univ.image g = univ by ext j; simpa [mem_image] using hg j, card_univ, Fintype.card_fin]

end KruskalWallisNull
end MeasureTheory.Measure

/-! ### Concrete checks and sharpness examples -/

namespace TauCeti

/-- Check: at `n = 3`, ranks `(1, 2, 3)` vs `(1, 3, 2)` give `spearmanRho = sampleCorrelation =`
`1 / 2`; identical ranks give `1`; reversed ranks give `-1`. -/
example :
    let z : Fin 3 → ℝ × ℝ := ![(1, 1), (2, 3), (3, 2)]
    spearmanRho z = 1 / 2 ∧ sampleCorrelation (fun i ↦ (rank (Prod.fst ∘ z) i : ℝ))
        (fun i ↦ (rank (Prod.snd ∘ z) i : ℝ)) = 1 / 2 ∧
      spearmanRho ![((1 : ℝ), (1 : ℝ)), (2, 2), (3, 3)] = 1 ∧
      spearmanRho ![((1 : ℝ), (3 : ℝ)), (2, 2), (3, 1)] = -1 := by
  intro z
  have hR : rank (Prod.fst ∘ z) = ![1, 2, 3] := by
    ext i; fin_cases i <;> (rw [rank_def, card_filter, Fin.sum_univ_three]; norm_num [z])
  have hS : rank (Prod.snd ∘ z) = ![1, 3, 2] := by
    ext i; fin_cases i <;> (rw [rank_def, card_filter, Fin.sum_univ_three]; norm_num [z])
  have hrho : spearmanRho z = 1 / 2 := by
    simp only [spearmanRho_def, Fin.sum_univ_three, hR, hS]; norm_num
  refine ⟨hrho, (spearmanRho_eq_sampleCorrelation (by norm_num)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [z])
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [z])).symm.trans hrho,
    spearmanRho_eq_one_of_rank_eq fun i ↦ ?_, spearmanRho_eq_neg_one_of_rank_add_eq (by norm_num)
      fun i ↦ ?_⟩ <;>
    (fin_cases i <;> (rw [rank_def, rank_def, card_filter, card_filter, Fin.sum_univ_three,
      Fin.sum_univ_three]; norm_num))

/-- Check: at `n = 3, 4, 5`, `Var r_s = 1 / 2`, `1 / 3`, `1 / 4`. -/
example (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁] [NullSingletonClass P₁]
    [IsProbabilityMeasure P₂] [NullSingletonClass P₂] :
    Var[spearmanRho (n := 3); Measure.pi fun _ : Fin 3 ↦ P₁.prod P₂] = 1 / 2 ∧
      Var[spearmanRho (n := 4); Measure.pi fun _ : Fin 4 ↦ P₁.prod P₂] = 1 / 3 ∧
      Var[spearmanRho (n := 5); Measure.pi fun _ : Fin 5 ↦ P₁.prod P₂] = 1 / 4 := by
  simp [Measure.variance_spearmanRho]; norm_num

/-- Sharpness of injectivity in `spearmanRho_eq_sampleCorrelation` (ties at `n = 3` give
`-1 / 4 ≠ 0`) and of `NullSingletonClass` in `integral_spearmanRho` / `variance_spearmanRho`
(Dirac mass at `n = 2` gives `E r_s = 1 ≠ 0` and `Var r_s = 0 ≠ 1`). -/
example :
    let z : Fin 3 → ℝ × ℝ := ![(0, 0), (0, 1), (0, 2)]
    let μ := Measure.pi fun _ : Fin 2 ↦ (Measure.dirac (0 : ℝ)).prod (Measure.dirac (0 : ℝ))
    spearmanRho z ≠ sampleCorrelation (fun i ↦ (rank (Prod.fst ∘ z) i : ℝ))
        (fun i ↦ (rank (Prod.snd ∘ z) i : ℝ)) ∧
      (∫ w, spearmanRho w ∂μ) = 1 ∧ Var[spearmanRho; μ] = 0 := by
  intro z μ
  have hR : rank (Prod.fst ∘ z) = fun _ ↦ 3 := by
    ext i; fin_cases i <;> (rw [rank_def, card_filter, Fin.sum_univ_three]; norm_num [z])
  have hS : rank (Prod.snd ∘ z) = ![1, 2, 3] := by
    ext i; fin_cases i <;> (rw [rank_def, card_filter, Fin.sum_univ_three]; norm_num [z])
  have hpi : μ = Measure.dirac (fun _ : Fin 2 ↦ ((0 : ℝ), (0 : ℝ))) := by
    simp only [μ, Measure.dirac_prod_dirac]; exact Measure.pi_dirac _
  refine ⟨?_, ?_, ?_⟩
  · rw [show sampleCorrelation (fun i ↦ (rank (Prod.fst ∘ z) i : ℝ))
        (fun i ↦ (rank (Prod.snd ∘ z) i : ℝ)) = 0 by
      simp only [hR]; exact sampleCorrelation_const_left _ _,
      spearmanRho_def, Fin.sum_univ_three, hR, hS]; norm_num
  · rw [hpi, integral_dirac]; exact spearmanRho_eq_one_of_rank_eq fun _ ↦ rfl
  · rw [hpi, variance_dirac]

/-- Kruskal–Wallis checks and sharpness: `N = 0` gives `-3 ≠ k - 1`; `k = 1, N = 3` gives `H = 0`
and `E H = 0`; non-surjective `g : Fin 2 → Fin 2` gives `E H = 0 ≠ 1`; Dirac mass at `N = 2, k = 1`
gives `E H = 7 ≠ 0`. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] [NullSingletonClass P] :
    kruskalWallis (N := 0) (k := 1) Fin.elim0 (Fin.elim0 : Fin 0 → ℝ) = -3 ∧
      kruskalWallis (fun _ : Fin 3 ↦ (0 : Fin 1)) (![1, 2, 3] : Fin 3 → ℝ) = 0 ∧
      (∫ x, kruskalWallis (fun _ : Fin 3 ↦ (0 : Fin 1)) x ∂(Measure.pi fun _ : Fin 3 ↦ P)) = 0 ∧
      (∫ x, kruskalWallis (fun _ : Fin 2 ↦ (0 : Fin 2)) x ∂(Measure.pi fun _ : Fin 2 ↦ P)) = 0 ∧
      (∫ x, kruskalWallis (fun _ : Fin 2 ↦ (0 : Fin 1)) x
        ∂(Measure.pi fun _ : Fin 2 ↦ Measure.dirac (0 : ℝ))) = 7 := by
  refine ⟨by simp [kruskalWallis_def],
    kruskalWallis_eq_zero_of_const (by norm_num) (j₀ := 0) (fun _ ↦ rfl)
      fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    ?_, ?_, ?_⟩
  · simpa using P.integral_kruskalWallis (by norm_num) (g := fun _ : Fin 3 ↦ (0 : Fin 1))
      fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  · rw [P.integral_kruskalWallis_of_pos (by norm_num)]
    simp [show univ.image (fun _ : Fin 2 ↦ (0 : Fin 2)) = {0} by decide]
  · rw [Measure.pi_dirac (fun _ : Fin 2 ↦ (0 : ℝ)), integral_dirac]
    have hrank : ∀ i : Fin 2, rank (fun _ : Fin 2 ↦ (0 : ℝ)) i = 2 := fun i ↦ by
      fin_cases i <;> simp [rank_def]
    simp only [kruskalWallis_def, Fin.sum_univ_one, groupRankSum,
      show groupSize (fun _ : Fin 2 ↦ (0 : Fin 1)) 0 = 2 by decide, filter_true,
      Fin.sum_univ_two, hrank]; norm_num

end TauCeti
