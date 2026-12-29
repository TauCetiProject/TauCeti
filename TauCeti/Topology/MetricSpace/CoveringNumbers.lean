/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Topology.MetricSpace.CoveringNumbers
-- Private: `ENat.toENNReal_iSup` is used only in a proof.
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Order.Interval.Set.Card
import TauCeti.Algebra.Order.Floor.Abs
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.Data.Set.Card

/-!
# Packing and covering numbers via finite subsets

Facts relating `ℕ∞`-valued packing and external covering numbers to finite separated sets and
finite covers, and a criterion for sequences controlled by finite covers to tend to zero.
The internal covering number is subadditive under union, and is bounded by the number of sets
of diameter at most the radius needed to cover the set. Finally, vectors whose coordinates lie
near a small finite set, apart from a few exceptional coordinates, have an explicit finite net in
the sup metric; this count turns the coordinatewise structure of the inverse Littlewood–Offord
theorem into a bound on the size of a net.

## Main results

* `Metric.coveringNumber_union_le`: the covering number is subadditive under union.
* `Isometry.coveringNumber_image_eq`: an isometry preserves covering numbers, also when it is not
  injective.
* `Metric.coveringNumber_le_encard_of_subset_biUnion`: a cover of a set by an indexed family of
  sets of diameter at most `ε` bounds its covering number at radius `ε` by the size of the index
  set.
* `Metric.coveringNumber_inter_Iio_mul_le_encard`: the part of a set of nonnegative reals below
  `M * δ` has covering number at radius `δ` at most the number of the first `M` consecutive
  intervals of length `δ` that meet the set.
* `Metric.externalCoveringNumber_ne_top_iff`: finiteness of the external covering number
  is equivalent to existence of a finite cover.
* `TauCeti.packingNumber_le_of_forall_finset_card_le`: a bound on the sizes of the finite
  `ε`-separated subsets of a set bounds its packing number.
* `TauCeti.exists_finset_isCover_isSeparated_card_eq_packingNumber`: a set of finite packing number
  at scale `ε` contains a finite `ε`-separated `ε`-net whose cardinality is the packing number.
* `Metric.IsSeparated.pairwiseDisjoint_closedBall`: the closed balls of radius `ε / 2` around
  the points of an `ε`-separated set are pairwise disjoint.
* `Metric.externalCoveringNumber_le_natCast_iff`: `externalCoveringNumber ε A ≤ k` if and only if
  `A` admits a finite `ε`-cover of cardinality at most `k`.
* `Metric.div_two_le_of_externalCoveringNumber_lt_card` and `Metric.IsCover.div_two_le_of_card_lt`:
  if `A` contains a finite subset of mutual distance at least `δ` strictly larger than an
  `ε`-cover, then `δ / 2 ≤ ε`.
* `Antitone.tendsto_atTop_nhds_zero_of_isCover`: an antitone sequence bounded by a multiple of `ε`
  at the size of every finite `ε`-cover of a totally bounded set tends to zero.
* `Metric.IsCover.exists_finset_subset_isCover_two_mul`: a finite `ε`-cover of `A` by arbitrary
  points gives a `2ε`-cover by points of `A` of no larger cardinality.
* `Metric.packingNumber_anti`: the packing number is antitone in the radius.
* `TotallyBounded.externalCoveringNumber_ne_top`, `TotallyBounded.packingNumber_ne_top`,
  `TotallyBounded.coveringNumber_ne_top`, `TotallyBounded.diamCoveringNumber_ne_top`: totally
  bounded sets have finite covering, packing, and diameter-covering counts at every positive radius.
* `TotallyBounded.gridCubeCount_ne_top`: for finite `ι`, totally bounded subsets of `ι → ℝ` have
  finite grid-cube counts at every scale (including `0`).
* `TauCeti.diamCoveringNumber`: the least cardinality, in `ℕ∞`, of a cover of `A` by sets of
  extended diameter at most `ε`, with `TauCeti.diamCoveringNumber_def`,
  `TauCeti.diamCoveringNumber_le_natCast_iff`, `TauCeti.diamCoveringNumber_zero`,
  `TauCeti.diamCoveringNumber_union_le`, and its comparisons to `Metric.coveringNumber` and
  `Metric.externalCoveringNumber`.
* `TauCeti.gridCubeCount`: the cardinality, in `ℕ∞`, of the image of `A ⊆ ι → ℝ` under
  `x ↦ fun i ↦ ⌊x i / ε⌋` (for `ε > 0`, the number of half-open grid cubes of side `ε` meeting `A`,
  by `TauCeti.gridCubeCount_eq_encard_inter_pi_Ico`; at `ε = 0`, `Set.Nonempty.gridCubeCount_zero`
  gives `1` for nonempty sets), with `TauCeti.gridCubeCount_union_le` and its comparison
  inequalities to `TauCeti.diamCoveringNumber`, `Metric.coveringNumber`, and
  `Metric.externalCoveringNumber`.
* `TauCeti.exists_finset_isCover_pi_card_le_sum_choose`: in the sup metric on `ι → E`, with
  `n = card ι`, if every vector of `S` lies within `ε` of `A θ` for some `θ ∈ Θ` in all but at
  most `m` coordinates, and within `ε` of `G` in those exceptional coordinates, then `S` has an
  `ε`-cover by at most `#Θ * ∑_{i ≤ m} (n choose i) g^i a^(n - i)` vectors, where `#G ≤ g` and
  `#(A θ) ≤ a`.

## References

* M. Rudelson and R. Vershynin, *The Littlewood–Offord problem and invertibility of random
  matrices*, Adv. Math. 218 (2008), Lemma 5.7.
* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  §10 (proof of Theorem 3.2).
-/

public section

open Metric Set
open scoped ENNReal NNReal

namespace TauCeti

/-- If every finite `ε`-separated subset of `A` has at most `B` elements, then the packing number of
`A` at scale `ε` is at most `B`. -/
theorem packingNumber_le_of_forall_finset_card_le {X : Type*} [PseudoEMetricSpace X] {ε : ℝ≥0}
    {A : Set X} {B : ℝ≥0∞}
    (h : ∀ s : Finset X, (s : Set X) ⊆ A → IsSeparated ε (s : Set X) → (s.card : ℝ≥0∞) ≤ B) :
    (packingNumber ε A : ℝ≥0∞) ≤ B := by
  rcases eq_or_ne B ∞ with rfl | hB
  · exact le_top
  rw [packingNumber]
  simp only [ENat.toENNReal_iSup]
  refine iSup₂_le fun C hCA ↦ iSup_le fun hC ↦ ?_
  have hCf : C.Finite := Set.finite_of_forall_finset_card_mul_le one_ne_zero hB fun s hsC ↦ by
    simpa using h s (hsC.trans hCA) (hC.subset hsC)
  rw [hCf.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
  exact h hCf.toFinset (by simpa using hCA) (by simpa using hC)

/-- If the packing number of `A` at scale `ε` is finite, then `A` contains a finite `ε`-separated
`ε`-net whose cardinality is the packing number. Such a net is `Metric.maximalSeparatedSet ε A`,
viewed as a `Finset`. -/
theorem exists_finset_isCover_isSeparated_card_eq_packingNumber {X : Type*}
    [PseudoEMetricSpace X] {ε : ℝ≥0} {A : Set X} (h : packingNumber ε A ≠ ⊤) :
    ∃ C : Finset X, (C : Set X) ⊆ A ∧ IsCover ε A C ∧ IsSeparated ε (C : Set X) ∧
      (C.card : ℕ∞) = packingNumber ε A := by
  have hC : (maximalSeparatedSet ε A).Finite := by
    rw [← Set.encard_ne_top_iff, encard_maximalSeparatedSet h]
    exact h
  refine ⟨hC.toFinset, by simpa using maximalSeparatedSet_subset,
    by simpa using isCover_maximalSeparatedSet h, by simpa using isSeparated_maximalSeparatedSet,
    ?_⟩
  rw [← hC.encard_eq_coe_toFinset_card, encard_maximalSeparatedSet h]

end TauCeti

namespace Metric

/-- An isometry between pseudo-emetric spaces preserves covering numbers. Unlike Mathlib's
`Isometry.coveringNumber_image'`, this does not assume that the isometry is injective. -/
theorem _root_.Isometry.coveringNumber_image_eq {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} (hf : Isometry f) (ε : ℝ≥0) (A : Set X) :
    coveringNumber ε (f '' A) = coveringNumber ε A := by
  refine le_antisymm (le_iInf₂ fun C hCA ↦ le_iInf fun hC ↦ ?_)
    (le_iInf₂ fun C hCA ↦ le_iInf fun hC ↦ ?_)
  · exact (((hf.isCover_image_iff C).2 hC).coveringNumber_le_encard (image_mono hCA)).trans
      (encard_image_le f C)
  · -- a cover of the image lifts to a cover of `A` with as many points
    obtain ⟨D, hDA, hD⟩ := SurjOn.exists_bijOn_subset hCA
    rw [← hD.image_eq] at hC ⊢
    rw [hD.injOn.encard_image]
    exact ((hf.isCover_image_iff D).1 hC).coveringNumber_le_encard hDA

/-- The covering number of `A ∪ B` at radius `ε` is at most the sum of the covering numbers
of `A` and `B` at the same radius. -/
theorem coveringNumber_union_le {X : Type*} [PseudoEMetricSpace X] (ε : ℝ≥0) (A B : Set X) :
    coveringNumber ε (A ∪ B) ≤ coveringNumber ε A + coveringNumber ε B := by
  by_cases hA : coveringNumber ε A = ⊤
  · simp [hA]
  by_cases hB : coveringNumber ε B = ⊤
  · simp [hB]
  have hcover : IsCover ε (A ∪ B) (minimalCover ε A ∪ minimalCover ε B) :=
    SetRel.IsCover.union (isCover_minimalCover hA) (isCover_minimalCover hB)
  have hsubset : minimalCover ε A ∪ minimalCover ε B ⊆ A ∪ B :=
    Set.union_subset_union minimalCover_subset minimalCover_subset
  calc
    coveringNumber ε (A ∪ B) ≤ (minimalCover ε A ∪ minimalCover ε B).encard :=
      hcover.coveringNumber_le_encard hsubset
    _ ≤ (minimalCover ε A).encard + (minimalCover ε B).encard := Set.encard_union_le _ _
    _ = coveringNumber ε A + coveringNumber ε B := by
      rw [encard_minimalCover hA, encard_minimalCover hB]

/-- If `A` is covered by the sets `t i`, `i ∈ I`, each of extended diameter at most `ε`, then the
covering number of `A` at radius `ε` is at most the cardinality of `I`. -/
theorem coveringNumber_le_encard_of_subset_biUnion {X ι : Type*} [PseudoEMetricSpace X]
    {ε : ℝ≥0} {A : Set X} {I : Set ι} {t : ι → Set X} (hA : A ⊆ ⋃ i ∈ I, t i)
    (ht : ∀ i ∈ I, ediam (t i) ≤ ε) : coveringNumber ε A ≤ I.encard := by
  classical
  obtain rfl | ⟨x₀, -⟩ := A.eq_empty_or_nonempty
  · simp
  -- A point of `A` in each set `t i` that meets `A` gives an `ε`-cover of `A` by points of `A`;
  -- `c i` is a chosen point of `A ∩ t i`, when this set is nonempty.
  let c : ι → X := fun i ↦ if h : (A ∩ t i).Nonempty then h.some else x₀
  have hc : ∀ i, (A ∩ t i).Nonempty → c i ∈ A ∩ t i := fun i h ↦ by
    simpa [c, h] using h.some_mem
  let J := {i ∈ I | (A ∩ t i).Nonempty}
  refine (IsCover.coveringNumber_le_encard (C := c '' J) ?_ fun x hx ↦ ?_).trans
    ((Set.encard_image_le c J).trans (Set.encard_le_encard (Set.sep_subset _ _)))
  · rintro _ ⟨i, hi, rfl⟩
    exact (hc i hi.2).1
  · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (hA hx)
    have hne : (A ∩ t i).Nonempty := ⟨x, hx, hxi⟩
    exact ⟨c i, ⟨i, ⟨hi, hne⟩, rfl⟩,
      (edist_le_ediam_of_mem hxi (hc i hne).2).trans (ht i hi)⟩

/-- The part of a set `A` of nonnegative reals below `M * δ` has covering number at radius `δ` at
most the number of the intervals `[k * δ, k * δ + δ]`, `k < M`, that meet `A`. -/
theorem coveringNumber_inter_Iio_mul_le_encard (A : Set ℝ≥0) (δ : ℝ≥0) (M : ℕ) :
    coveringNumber δ (A ∩ Set.Iio (M * δ)) ≤
      {k : ℕ | k < M ∧ (A ∩ Set.Icc (k * δ) (k * δ + δ)).Nonempty}.encard := by
  obtain rfl | hδ' := eq_zero_or_pos δ
  · simp
  refine coveringNumber_le_encard_of_subset_biUnion (t := fun k : ℕ ↦ Set.Icc (k * δ) (k * δ + δ))
    (fun t ⟨htA, htM⟩ ↦ ?_) fun k _ ↦ ediam_le fun x hx y hy ↦ ?_
  · have hk₁ : (⌊t / δ⌋₊ : ℝ≥0) * δ ≤ t := (le_div_iff₀ hδ').1 (Nat.floor_le zero_le)
    have hk₂ : t ≤ (⌊t / δ⌋₊ : ℝ≥0) * δ + δ := by
      rw [← add_one_mul, ← div_le_iff₀ hδ']
      exact (Nat.lt_floor_add_one _).le
    have hk : ⌊t / δ⌋₊ < M := (Nat.floor_lt zero_le).2 ((div_lt_iff₀ hδ').2 htM)
    exact Set.mem_iUnion₂.2 ⟨⌊t / δ⌋₊, ⟨hk, t, htA, hk₁, hk₂⟩, hk₁, hk₂⟩
  · rw [eDist_nnDist, ENNReal.coe_le_coe, NNReal.nnDist_eq, max_le_iff, tsub_le_iff_left,
      tsub_le_iff_left]
    exact ⟨hx.2.trans (by gcongr; exact hy.1), hy.2.trans (by gcongr; exact hx.1)⟩

/-- The closed balls of radius `ε / 2` around the points of an `ε`-separated set are pairwise
disjoint. -/
theorem IsSeparated.pairwiseDisjoint_closedBall {X : Type*} [PseudoMetricSpace X] {ε : ℝ≥0}
    {C : Set X} (hC : IsSeparated ε C) : C.PairwiseDisjoint fun x ↦ closedBall x (ε / 2) := by
  intro x hx y hy hxy
  refine closedBall_disjoint_closedBall ?_
  have h : (ε : ℝ≥0∞) < edist x y := hC hx hy hxy
  rw [eDist_nnDist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnDist] at h
  linarith

/-- The external covering number of `A` at radius `ε` is at most a natural number `k` if and only
if `A` admits a finite `ε`-cover of cardinality at most `k`. -/
theorem externalCoveringNumber_le_natCast_iff {X : Type*} [PseudoEMetricSpace X] {ε : ℝ≥0}
    {A : Set X} {k : ℕ} :
    externalCoveringNumber ε A ≤ k ↔ ∃ N : Finset X, N.card ≤ k ∧ IsCover ε A N := by
  rw [externalCoveringNumber]
  exact Set.iInf_encard_le_natCast_iff

/-- The external covering number is finite exactly when a finite cover exists. -/
theorem externalCoveringNumber_ne_top_iff {X : Type*} [PseudoEMetricSpace X]
    {s : Set X} {r : ℝ≥0} :
    externalCoveringNumber r s ≠ ⊤ ↔ ∃ N : Set X, N.Finite ∧ IsCover r s N := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h
    obtain ⟨N, _, hN⟩ := externalCoveringNumber_le_natCast_iff.mp hk.ge
    exact ⟨N, N.finite_toSet, hN⟩
  · rintro ⟨N, hN, hc⟩
    exact ne_top_of_le_ne_top (encard_ne_top_iff.mpr hN) hc.externalCoveringNumber_le_encard

/-- If `A` contains a finite subset `s` of points at mutual distance at least `δ` and the external
covering number of `A` at radius `ε` is strictly less than `s.card`, then `δ / 2 ≤ ε`. -/
theorem div_two_le_of_externalCoveringNumber_lt_card {X : Type*} [PseudoMetricSpace X] {ε : ℝ≥0}
    {A : Set X} {s : Finset X} {δ : ℝ} (hsA : (s : Set X) ⊆ A)
    (hsep : (s : Set X).Pairwise (δ ≤ dist · ·)) (hlt : externalCoveringNumber ε A < s.card) :
    δ / 2 ≤ ε := by
  by_contra! h
  have hsep' : IsSeparated (2 * ε : ℝ≥0) (s : Set X) := by
    intro x hx y hy hxy
    rw [eDist_nnDist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnDist, NNReal.coe_mul,
      NNReal.coe_ofNat]
    linarith [hsep hx hy hxy]
  have hle : (s.card : ℕ∞) ≤ externalCoveringNumber ε A := by
    simpa using (hsep'.encard_le_packingNumber hsA).trans
      (packingNumber_two_mul_le_externalCoveringNumber ε A)
  exact hlt.not_ge hle

/-- Pigeonhole principle for metric covers: if `N` is an `ε`-cover of `A` and `s ⊆ A` has
strictly more points than `N` at mutual distance at least `δ`, then `δ / 2 ≤ ε`. -/
theorem IsCover.div_two_le_of_card_lt {X : Type*} [PseudoMetricSpace X] {ε : ℝ≥0}
    {A : Set X} {s N : Finset X} {δ : ℝ} (hcov : IsCover ε A N) (hsA : (s : Set X) ⊆ A)
    (hsep : (s : Set X).Pairwise (δ ≤ dist · ·)) (hcard : N.card < s.card) :
    δ / 2 ≤ ε :=
  div_two_le_of_externalCoveringNumber_lt_card hsA hsep <|
    hcov.externalCoveringNumber_le_encard.trans_lt (by simpa using hcard)

/-- A finite `ε`-cover `N` of `A`, whose points need not lie in `A`, yields a `2ε`-cover by points
of `A` with no more points than `N`. -/
theorem IsCover.exists_finset_subset_isCover_two_mul {X : Type*} [PseudoEMetricSpace X]
    {ε : ℝ≥0} {A : Set X} {N : Finset X} (hN : IsCover ε A N) :
    ∃ N' : Finset X, (N' : Set X) ⊆ A ∧ IsCover (2 * ε) A N' ∧ N'.card ≤ N.card := by
  have hle : coveringNumber (2 * ε) A ≤ N.card :=
    (coveringNumber_two_mul_le_externalCoveringNumber ε A).trans
      (hN.externalCoveringNumber_le_encard.trans_eq (encard_coe_eq_coe_finsetCard N))
  obtain ⟨C, hCA, hCf, hC, hCcard⟩ :=
    exists_set_encard_eq_coveringNumber (hle.trans_lt (ENat.natCast_lt_top _)).ne
  refine ⟨hCf.toFinset, by simpa using hCA, by simpa using hC, ?_⟩
  rw [← Nat.cast_le (α := ℕ∞), ← hCf.encard_eq_coe_toFinset_card, hCcard]
  exact hle

/-- The packing number is antitone in the radius. -/
theorem packingNumber_anti {X : Type*} [PseudoEMetricSpace X] {A : Set X} {ε δ : ℝ≥0}
    (h : ε ≤ δ) : packingNumber δ A ≤ packingNumber ε A := by
  simp only [packingNumber, iSup_le_iff]
  intro C hCA hC
  exact (hC.anti (ENNReal.coe_le_coe.2 h)).encard_le_packingNumber hCA

/-- A totally bounded set has finite external covering number at every positive radius. -/
theorem _root_.TotallyBounded.externalCoveringNumber_ne_top {X : Type*} [PseudoEMetricSpace X]
    {A : Set X} (hA : TotallyBounded A) {ε : ℝ≥0} (hε : ε ≠ 0) :
    externalCoveringNumber ε A ≠ ⊤ := by
  obtain ⟨N, -, hNfin, hN⟩ := exists_finite_isCover_of_totallyBounded hε hA
  exact externalCoveringNumber_ne_top_iff.2 ⟨N, hNfin, hN⟩

/-- A totally bounded set has finite packing number at every positive radius. -/
theorem _root_.TotallyBounded.packingNumber_ne_top {X : Type*} [PseudoEMetricSpace X]
    {A : Set X} (hA : TotallyBounded A) {ε : ℝ≥0} (hε : ε ≠ 0) :
    packingNumber ε A ≠ ⊤ := by
  have hle : packingNumber ε A ≤ externalCoveringNumber (ε / 2) A := by
    simpa [mul_div_cancel₀ ε (two_ne_zero : (2 : ℝ≥0) ≠ 0)] using
      packingNumber_two_mul_le_externalCoveringNumber (ε / 2) A
  exact ne_top_of_le_ne_top (hA.externalCoveringNumber_ne_top (div_ne_zero hε two_ne_zero)) hle

/-- A totally bounded set has finite covering number at every positive radius. -/
theorem _root_.TotallyBounded.coveringNumber_ne_top {X : Type*} [PseudoEMetricSpace X]
    {A : Set X} (hA : TotallyBounded A) {ε : ℝ≥0} (hε : ε ≠ 0) :
    coveringNumber ε A ≠ ⊤ :=
  ne_top_of_le_ne_top (hA.packingNumber_ne_top hε) (coveringNumber_le_packingNumber ε A)

end Metric

namespace TauCeti

section DiamCoveringNumber

variable {X : Type*} [PseudoEMetricSpace X] {A B : Set X} {ε δ : ℝ≥0}

/-- The least cardinality, in `ℕ∞`, of a cover of `A` by sets of extended diameter at most `ε`. -/
noncomputable def diamCoveringNumber (ε : ℝ≥0) (A : Set X) : ℕ∞ :=
  ⨅ (S : Set (Set X)) (_ : A ⊆ ⋃ s ∈ S, s) (_ : ∀ s ∈ S, ediam s ≤ ε), S.encard

/-- Explicit definition of `TauCeti.diamCoveringNumber`. -/
theorem diamCoveringNumber_def (ε : ℝ≥0) (A : Set X) :
    diamCoveringNumber ε A =
      ⨅ (S : Set (Set X)) (_ : A ⊆ ⋃ s ∈ S, s) (_ : ∀ s ∈ S, ediam s ≤ ε), S.encard :=
  (rfl)

/-- Lower bound characterization of `TauCeti.diamCoveringNumber`. -/
theorem le_diamCoveringNumber_iff {n : ℕ∞} :
    n ≤ diamCoveringNumber ε A ↔
      ∀ S : Set (Set X), A ⊆ ⋃ s ∈ S, s → (∀ s ∈ S, ediam s ≤ ε) → n ≤ S.encard := by
  simp [diamCoveringNumber]

/-- Any cover of `A` by sets of extended diameter at most `ε` bounds
`TauCeti.diamCoveringNumber`. -/
theorem diamCoveringNumber_le_encard {S : Set (Set X)} (hcov : A ⊆ ⋃ s ∈ S, s)
    (hdiam : ∀ s ∈ S, ediam s ≤ ε) : diamCoveringNumber ε A ≤ S.encard :=
  iInf₂_le_of_le S hcov (iInf_le _ hdiam)

/-- The diameter covering number of `A` at scale `ε` is at most a natural number `k` if and only
if `A` admits a finite cover by at most `k` sets of extended diameter at most `ε`. -/
theorem diamCoveringNumber_le_natCast_iff {k : ℕ} :
    diamCoveringNumber ε A ≤ k ↔
      ∃ S : Finset (Set X), S.card ≤ k ∧ A ⊆ ⋃ s ∈ S, s ∧ ∀ s ∈ S, ediam s ≤ ε := by
  simp only [diamCoveringNumber, iInf_and']
  simpa only [Finset.mem_coe] using
    Set.iInf_encard_le_natCast_iff
      (P := fun S : Set (Set X) ↦ A ⊆ ⋃ s ∈ S, s ∧ ∀ s ∈ S, ediam s ≤ ε)

/-- Any indexed cover of `A` by sets of extended diameter at most `ε` bounds
`TauCeti.diamCoveringNumber` by the cardinality of the index set. -/
theorem diamCoveringNumber_le_encard_of_subset_biUnion {ι : Type*} {I : Set ι} {t : ι → Set X}
    (hA : A ⊆ ⋃ i ∈ I, t i) (ht : ∀ i ∈ I, ediam (t i) ≤ ε) :
    diamCoveringNumber ε A ≤ I.encard :=
  (diamCoveringNumber_le_encard (S := t '' I) (by simpa [biUnion_image] using hA) (by
    rintro _ ⟨i, hi, rfl⟩
    exact ht i hi)).trans (encard_image_le t I)

@[simp]
theorem diamCoveringNumber_empty (ε : ℝ≥0) : diamCoveringNumber ε (∅ : Set X) = 0 :=
  le_antisymm ((diamCoveringNumber_le_encard (S := ∅) (by simp) (by simp)).trans_eq encard_empty)
    zero_le

/-- The internal covering number at radius `ε` is at most the minimum number of sets of extended
diameter at most `ε` covering the set. -/
theorem coveringNumber_le_diamCoveringNumber (ε : ℝ≥0) (A : Set X) :
    coveringNumber ε A ≤ diamCoveringNumber ε A :=
  le_diamCoveringNumber_iff.2 fun _ hcov hdiam ↦
    coveringNumber_le_encard_of_subset_biUnion hcov hdiam

/-- At diameter bound `0` in an extended metric space, the diameter covering number of `A` equals
its extended cardinality `A.encard`. -/
@[simp]
theorem diamCoveringNumber_zero {E : Type*} [EMetricSpace E] (A : Set E) :
    diamCoveringNumber 0 A = A.encard := by
  refine le_antisymm ?_ ?_
  · exact diamCoveringNumber_le_encard_of_subset_biUnion (I := A) (t := fun x ↦ {x})
      (fun x hx ↦ mem_biUnion hx rfl) (fun _ _ ↦ by simp)
  · rw [← coveringNumber_zero A]
    exact coveringNumber_le_diamCoveringNumber 0 A

@[simp]
theorem diamCoveringNumber_eq_zero : diamCoveringNumber ε A = 0 ↔ A = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ diamCoveringNumber_empty ε⟩
  exact coveringNumber_eq_zero.1
    (le_antisymm ((coveringNumber_le_diamCoveringNumber ε A).trans_eq h) zero_le)

@[simp]
theorem diamCoveringNumber_pos_iff : 0 < diamCoveringNumber ε A ↔ A.Nonempty := by
  rw [← not_iff_not]
  simp [not_nonempty_iff_eq_empty]

/-- A set of extended diameter at most `ε` is covered by itself, so its diameter covering number is
at most `1`. -/
theorem diamCoveringNumber_le_one_of_ediam_le (hA : ediam A ≤ ε) :
    diamCoveringNumber ε A ≤ 1 :=
  (diamCoveringNumber_le_encard (S := {A}) (by simp) (by simpa)).trans_eq (encard_singleton A)

/-- A nonempty set of extended diameter at most `ε` has diameter covering number `1`. -/
theorem diamCoveringNumber_eq_one_of_ediam_le (h_nonempty : A.Nonempty) (hA : ediam A ≤ ε) :
    diamCoveringNumber ε A = 1 :=
  le_antisymm (diamCoveringNumber_le_one_of_ediam_le hA)
    (Order.one_le_iff_pos.2 (diamCoveringNumber_pos_iff.2 h_nonempty))

@[simp]
theorem diamCoveringNumber_singleton (ε : ℝ≥0) (x : X) :
    diamCoveringNumber ε ({x} : Set X) = 1 :=
  diamCoveringNumber_eq_one_of_ediam_le (singleton_nonempty x) (by simp)

/-- The diameter covering number is antitone in the diameter bound. -/
theorem diamCoveringNumber_anti (h : ε ≤ δ) : diamCoveringNumber δ A ≤ diamCoveringNumber ε A :=
  le_diamCoveringNumber_iff.2 fun _ hcov hdiam ↦
    diamCoveringNumber_le_encard hcov fun s hs ↦ (hdiam s hs).trans (ENNReal.coe_le_coe.2 h)

/-- The diameter covering number is monotone in the set. -/
theorem diamCoveringNumber_mono_set (h : A ⊆ B) :
    diamCoveringNumber ε A ≤ diamCoveringNumber ε B :=
  le_diamCoveringNumber_iff.2 fun _ hcov hdiam ↦
    diamCoveringNumber_le_encard (h.trans hcov) hdiam

/-- The diameter covering number is subadditive under union. -/
theorem diamCoveringNumber_union_le (ε : ℝ≥0) (A B : Set X) :
    diamCoveringNumber ε (A ∪ B) ≤ diamCoveringNumber ε A + diamCoveringNumber ε B := by
  by_cases hA : diamCoveringNumber ε A = ⊤
  · simp [hA]
  by_cases hB : diamCoveringNumber ε B = ⊤
  · simp [hB]
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hA
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hB
  obtain ⟨S₁, hS₁card, hS₁cov, hS₁diam⟩ := diamCoveringNumber_le_natCast_iff.1 hk.ge
  obtain ⟨S₂, hS₂card, hS₂cov, hS₂diam⟩ := diamCoveringNumber_le_natCast_iff.1 hm.ge
  rw [← hk, ← hm, ← Nat.cast_add, diamCoveringNumber_le_natCast_iff]
  classical
  refine ⟨S₁ ∪ S₂, (Finset.card_union_le S₁ S₂).trans (Nat.add_le_add hS₁card hS₂card), ?_, ?_⟩
  · rintro x (hx | hx)
    · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hS₁cov hx)
      exact mem_iUnion₂.2 ⟨s, Finset.mem_union_left S₂ hs, hxs⟩
    · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hS₂cov hx)
      exact mem_iUnion₂.2 ⟨s, Finset.mem_union_right S₁ hs, hxs⟩
  · intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    exacts [hS₁diam s hs, hS₂diam s hs]

/-- Covering by closed balls of radius `ε` gives a cover by sets of extended diameter at most
`2 * ε`. -/
theorem diamCoveringNumber_two_mul_le_externalCoveringNumber (ε : ℝ≥0) (A : Set X) :
    diamCoveringNumber (2 * ε) A ≤ externalCoveringNumber ε A := by
  simp only [externalCoveringNumber, le_iInf_iff]
  intro C hC
  exact diamCoveringNumber_le_encard_of_subset_biUnion (t := fun y ↦ closedEBall y ε)
    (isCover_iff_subset_iUnion_closedEBall.1 hC) fun y _ ↦ by
      simpa [ENNReal.coe_mul, ENNReal.coe_ofNat] using (ediam_closedEBall_le (x := y) (r := ε))

/-- A totally bounded set can be covered by finitely many sets of extended diameter at most `ε`
for every positive `ε`. -/
theorem _root_.TotallyBounded.diamCoveringNumber_ne_top (hA : TotallyBounded A) {ε : ℝ≥0}
    (hε : ε ≠ 0) : diamCoveringNumber ε A ≠ ⊤ := by
  have hle : diamCoveringNumber ε A ≤ externalCoveringNumber (ε / 2) A := by
    simpa [mul_div_cancel₀ ε (two_ne_zero : (2 : ℝ≥0) ≠ 0)] using
      diamCoveringNumber_two_mul_le_externalCoveringNumber (ε / 2) A
  exact ne_top_of_le_ne_top (hA.externalCoveringNumber_ne_top (div_ne_zero hε two_ne_zero)) hle

end DiamCoveringNumber

section GridCubeCount

variable {ι : Type*} {A B : Set (ι → ℝ)} {ε : ℝ≥0}

/-- The cardinality, in `ℕ∞`, of the image of `A ⊆ ι → ℝ` under `x ↦ (fun i ↦ ⌊x i / ε⌋)`. For
`ε > 0`, this is the number of half-open grid cubes `∏ i, [m i * ε, (m i + 1) * ε)` of side
length `ε` in `ι → ℝ` that meet `A`. At `ε = 0`, division by zero sends every point of a nonempty
set to `0`, so `gridCubeCount 0 A = 1` (and `gridCubeCount 0 ∅ = 0`). -/
noncomputable def gridCubeCount (ε : ℝ≥0) (A : Set (ι → ℝ)) : ℕ∞ :=
  ((fun x : ι → ℝ ↦ fun i ↦ ⌊x i / (ε : ℝ)⌋) '' A).encard

/-- Explicit definition of `TauCeti.gridCubeCount`. -/
theorem gridCubeCount_def (ε : ℝ≥0) (A : Set (ι → ℝ)) :
    gridCubeCount ε A = ((fun x : ι → ℝ ↦ fun i ↦ ⌊x i / (ε : ℝ)⌋) '' A).encard :=
  (rfl)

/-- For `ε > 0`, `TauCeti.gridCubeCount ε A` is the cardinality of the set of grid indices
`m : ι → ℤ` whose half-open cube `∏ i, [m i * ε, (m i + 1) * ε)` meets `A`. -/
theorem gridCubeCount_eq_encard_inter_pi_Ico (hε : 0 < ε) (A : Set (ι → ℝ)) :
    gridCubeCount ε A =
      {m : ι → ℤ | (A ∩ Set.univ.pi fun i ↦
        Set.Ico ((m i : ℝ) * ε) (((m i : ℝ) + 1) * ε)).Nonempty}.encard := by
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  rw [gridCubeCount]
  congr 1
  ext m
  simp only [mem_image, mem_ofPred_eq, Set.Nonempty, mem_inter_iff, mem_univ_pi, mem_Ico,
    funext_iff, Int.floor_eq_iff, le_div_iff₀ hε', div_lt_iff₀ hε']

@[simp]
theorem gridCubeCount_empty (ε : ℝ≥0) : gridCubeCount ε (∅ : Set (ι → ℝ)) = 0 := by
  simp [gridCubeCount]

/-- At scale `0`, division by zero maps every point of a nonempty set to the zero grid index, so
`TauCeti.gridCubeCount 0 A = 1`. -/
@[simp]
theorem _root_.Set.Nonempty.gridCubeCount_zero (hA : A.Nonempty) :
    gridCubeCount 0 A = 1 := by
  simp [gridCubeCount, hA.image_const]

@[simp]
theorem gridCubeCount_eq_zero : gridCubeCount ε A = 0 ↔ A = ∅ := by
  simp [gridCubeCount]

@[simp]
theorem gridCubeCount_pos_iff : 0 < gridCubeCount ε A ↔ A.Nonempty := by
  rw [← not_iff_not]
  simp [not_nonempty_iff_eq_empty]

@[simp]
theorem gridCubeCount_singleton (ε : ℝ≥0) (x : ι → ℝ) :
    gridCubeCount ε ({x} : Set (ι → ℝ)) = 1 := by
  simp [gridCubeCount]

/-- The grid-cube count is monotone in the set. -/
theorem gridCubeCount_mono_set (h : A ⊆ B) : gridCubeCount ε A ≤ gridCubeCount ε B :=
  encard_le_encard (image_mono h)

/-- The grid-cube count is subadditive under union. -/
theorem gridCubeCount_union_le (ε : ℝ≥0) (A B : Set (ι → ℝ)) :
    gridCubeCount ε (A ∪ B) ≤ gridCubeCount ε A + gridCubeCount ε B := by
  simp only [gridCubeCount, image_union]
  exact encard_union_le _ _

/-- The grid cubes of side length `ε > 0` meeting `A` cover `A` by sets of extended diameter at
most `ε`. -/
theorem diamCoveringNumber_le_gridCubeCount [Fintype ι] {ε : ℝ≥0} (hε : 0 < ε) (A : Set (ι → ℝ)) :
    diamCoveringNumber ε A ≤ gridCubeCount ε A := by
  let g : (ι → ℝ) → (ι → ℤ) := fun x i ↦ ⌊x i / (ε : ℝ)⌋
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  refine diamCoveringNumber_le_encard_of_subset_biUnion (I := g '' A) (t := fun m ↦ g ⁻¹' {m})
    (fun x hx ↦ mem_iUnion₂.2 ⟨g x, mem_image_of_mem g hx, rfl⟩) fun m _ ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ediam_le_of_forall_dist_le fun x hx y hy ↦ (dist_pi_le_iff hε'.le).2 fun i ↦ ?_
  have hxi : ⌊x i / (ε : ℝ)⌋ = m i := congrFun hx i
  have hyi : ⌊y i / (ε : ℝ)⌋ = m i := congrFun hy i
  have hlt : |x i - y i| / (ε : ℝ) < 1 := by
    simpa [← sub_div, abs_div, abs_of_pos hε'] using
      Int.abs_sub_lt_one_of_floor_eq_floor (hxi.trans hyi.symm)
  rw [Real.dist_eq]
  exact ((div_lt_one hε').1 hlt).le

/-- The internal covering number at radius `ε > 0` is at most the number of grid cubes of side
length `ε` meeting `A`. -/
theorem coveringNumber_le_gridCubeCount [Fintype ι] {ε : ℝ≥0} (hε : 0 < ε) (A : Set (ι → ℝ)) :
    coveringNumber ε A ≤ gridCubeCount ε A :=
  (coveringNumber_le_diamCoveringNumber ε A).trans (diamCoveringNumber_le_gridCubeCount hε A)

/-- A closed sup-norm ball of radius `ε` in `ι → ℝ` meets at most `3 ^ card ι` grid cubes of
side length `ε` (at `ε = 0`, every point maps to `0`). -/
private theorem encard_gridIndex_image_closedBall_le [Fintype ι] (ε : ℝ≥0) (c : ι → ℝ) :
    ((fun x : ι → ℝ ↦ fun i ↦ ⌊x i / (ε : ℝ)⌋) '' closedBall c ε).encard ≤
      3 ^ Fintype.card ι := by
  let I : ι → Set ℤ := fun i ↦ Set.Icc (⌊c i / (ε : ℝ)⌋ - 1) (⌊c i / (ε : ℝ)⌋ + 1)
  have hsub : (fun x : ι → ℝ ↦ fun i ↦ ⌊x i / (ε : ℝ)⌋) '' closedBall c ε ⊆ Set.univ.pi I := by
    rintro _ ⟨x, hx, rfl⟩ i _
    rcases eq_zero_or_pos ε with rfl | hε
    · simp [I]
    · have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
      have hi : |x i - c i| ≤ ε := by
        simpa [Real.dist_eq] using (dist_le_pi_dist x c i).trans (mem_closedBall.1 hx)
      have h := abs_le.1 (Int.abs_floor_sub_floor_le_one (a := c i / (ε : ℝ)) (b := x i / (ε : ℝ))
        (by rw [← sub_div, abs_div, abs_of_pos hε']; exact (div_le_one hε').2 hi))
      dsimp only
      exact ⟨by omega, by omega⟩
  refine (encard_le_encard hsub).trans_eq ?_
  rw [Set.encard_pi_eq_prod_encard]
  have hcard (i : ι) : (I i).encard = 3 := by
    rw [Set.encard_Icc, Int.card_Icc]
    have : (⌊c i / (ε : ℝ)⌋ + 1 + 1 - (⌊c i / (ε : ℝ)⌋ - 1)).toNat = 3 := by omega
    rw [this]
    norm_num
  simp [hcard]

/-- Each closed sup-norm ball of radius `ε` in `ι → ℝ` meets at most `3 ^ card ι` grid cubes of
side length `ε`, so `gridCubeCount ε A` is at most `3 ^ card ι` times the external covering
number. -/
theorem gridCubeCount_le_three_pow_mul_externalCoveringNumber [Fintype ι] (ε : ℝ≥0)
    (A : Set (ι → ℝ)) :
    gridCubeCount ε A ≤ 3 ^ Fintype.card ι * externalCoveringNumber ε A := by
  rcases eq_top_or_lt_top (externalCoveringNumber ε A) with htop | hlt
  · have h3 : (3 ^ Fintype.card ι : ℕ∞) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [htop, ENat.mul_top h3]
    exact le_top
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hlt.ne
  obtain ⟨N, hNcard, hNcov⟩ := externalCoveringNumber_le_natCast_iff.1 hk.ge
  let g : (ι → ℝ) → (ι → ℤ) := fun x i ↦ ⌊x i / (ε : ℝ)⌋
  have hsub : g '' A ⊆ ⋃ c ∈ N, g '' closedBall c ε := by
    rw [← Set.image_iUnion₂]
    exact Set.image_mono (isCover_iff_subset_iUnion_closedBall.1 hNcov)
  calc gridCubeCount ε A ≤ (⋃ c ∈ N, g '' closedBall c ε).encard := encard_le_encard hsub
    _ ≤ (k * 3 ^ Fintype.card ι : ℕ) :=
        Finset.set_encard_biUnion_le_mul hNcard fun c _ ↦ by
          simpa using encard_gridIndex_image_closedBall_le ε c
    _ = 3 ^ Fintype.card ι * externalCoveringNumber ε A := by
        rw [← hk, Nat.cast_mul, mul_comm]
        norm_cast

/-- For finite `ι`, a totally bounded subset of `ι → ℝ` has finite `TauCeti.gridCubeCount` at
every scale `ε` (for `ε > 0`, it meets only finitely many grid cubes of side length `ε`; at
`ε = 0` the count is at most `1`). -/
theorem _root_.TotallyBounded.gridCubeCount_ne_top [Finite ι] {A : Set (ι → ℝ)}
    (hA : TotallyBounded A) (ε : ℝ≥0) : gridCubeCount ε A ≠ ⊤ := by
  rcases eq_or_ne ε 0 with rfl | hε
  · rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · simp [hne.gridCubeCount_zero]
  have := Fintype.ofFinite ι
  exact ne_top_of_le_ne_top
    (WithTop.mul_ne_top (ENat.pow_ne_top_iff.2 (.inl (ENat.ofNat_ne_top 3)))
      (hA.externalCoveringNumber_ne_top hε))
    (gridCubeCount_le_three_pow_mul_externalCoveringNumber ε A)

end GridCubeCount

end TauCeti

open Filter in
open scoped Topology in
/-- If `S` is totally bounded and the antitone sequence `s` satisfies `s |N| ≤ C ε` for every
finite `ε`-cover `N` of `S`, then `s` tends to zero. -/
theorem Antitone.tendsto_atTop_nhds_zero_of_isCover {X : Type*} [PseudoEMetricSpace X]
    {S : Set X} {s : ℕ → ℝ≥0} (hs : Antitone s) (hS : TotallyBounded S) {C : ℝ≥0}
    (h : ∀ (ε : ℝ≥0) (N : Finset X), IsCover ε S N → s N.card ≤ C * ε) :
    Tendsto s atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ ha ↦ (ha.not_ge zero_le).elim, fun a ha ↦ ?_⟩
  -- Cover `S` by finitely many balls of radius `a / (2 (C + 1))`.
  have hε : a / (2 * (C + 1)) ≠ 0 := (div_pos ha (by positivity)).ne'
  obtain ⟨N, -, hNfin, hN⟩ := exists_finite_isCover_of_totallyBounded hε hS
  refine eventually_atTop.2 ⟨hNfin.toFinset.card, fun n hn ↦ ?_⟩
  have hCa : C * (a / (2 * (C + 1))) ≤ a / 2 :=
    calc C * (a / (2 * (C + 1))) ≤ (C + 1) * (a / (2 * (C + 1))) := by gcongr; exact le_self_add
      _ = a / 2 := by field_simp
  exact ((hs hn).trans (h _ _ (by simpa using hN))).trans_lt <|
    hCa.trans_lt (NNReal.half_lt_self ha.ne')

namespace TauCeti

/-- **Nets for vectors with few exceptional coordinates.** Give `ι → E` the sup metric, and let
`n` be the cardinality of `ι`. Suppose every vector `V ∈ S` admits a parameter `θ ∈ Θ` and a
set `J` of at most `m` exceptional coordinates such that `V j` lies within `ε` of `G` for every
`j ∈ J`, and within `ε` of `A θ` for every other coordinate `j`. If `#G ≤ g` and `#(A θ) ≤ a`
for every `θ ∈ Θ`, then `S` has a finite `ε`-cover by at most
`#Θ * ∑_{i ≤ m} (n choose i) g^i a^(n - i)` vectors. -/
theorem exists_finset_isCover_pi_card_le_sum_choose {ι E τ : Type*} [Fintype ι]
    [PseudoEMetricSpace E] {Θ : Finset τ} {G : Finset E} {A : τ → Finset E} {ε : ℝ≥0}
    {m g a : ℕ} {S : Set (ι → E)} (hG : G.card ≤ g) (hA : ∀ θ ∈ Θ, (A θ).card ≤ a)
    (hS : ∀ V ∈ S, ∃ θ ∈ Θ, ∃ J : Finset ι, J.card ≤ m ∧
      (∀ j ∈ J, ∃ x ∈ G, edist (V j) x ≤ ε) ∧ ∀ j ∉ J, ∃ x ∈ A θ, edist (V j) x ≤ ε) :
    ∃ T : Finset (ι → E), IsCover ε S T ∧ T.card ≤ Θ.card *
      ∑ i ∈ Finset.range (m + 1), (Fintype.card ι).choose i * g ^ i * a ^ (Fintype.card ι - i) := by
  classical
  -- The candidate vectors for the parameter `θ` and the exceptional set `J`: coordinates in `G`
  -- on `J` and in `A θ` off `J`.
  let F : τ → Finset ι → Finset (ι → E) := fun θ J ↦
    Fintype.piFinset fun j ↦ if j ∈ J then G else A θ
  refine ⟨Θ.biUnion fun θ ↦ (Finset.range (m + 1)).biUnion fun i ↦
    (Finset.univ.powersetCard i).biUnion (F θ), fun V hV ↦ ?_, ?_⟩
  · obtain ⟨θ, hθ, J, hJ, hin, hout⟩ := hS V hV
    have h j : ∃ x ∈ (if j ∈ J then G else A θ), edist (V j) x ≤ ε := by
      split_ifs with hj
      exacts [hin j hj, hout j hj]
    choose x hx hVx using h
    refine ⟨x, ?_, edist_pi_le_iff.2 hVx⟩
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range,
      Finset.mem_powersetCard, exists_prop]
    exact ⟨θ, hθ, J.card, by omega, J, ⟨Finset.subset_univ J, rfl⟩, Fintype.mem_piFinset.2 hx⟩
  · -- Each candidate set with `#J = i` has at most `g ^ i * a ^ (n - i)` elements.
    have hF {θ : τ} (hθ : θ ∈ Θ) {J : Finset ι} :
        (F θ J).card ≤ g ^ J.card * a ^ (Fintype.card ι - J.card) := by
      calc (F θ J).card = ∏ j, (if j ∈ J then G else A θ).card := Fintype.card_piFinset _
        _ ≤ ∏ j, if j ∈ J then g else a := by
          gcongr with j
          split_ifs
          exacts [hG, hA θ hθ]
        _ = g ^ J.card * a ^ (Fintype.card ι - J.card) := by
          simp [Finset.prod_ite, Finset.filter_not, Finset.card_sdiff_of_subset]
    calc _ ≤ ∑ θ ∈ Θ, ∑ i ∈ Finset.range (m + 1), ∑ J ∈ Finset.univ.powersetCard i,
          (F θ J).card :=
        Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun θ _ ↦
          Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun i _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ θ ∈ Θ, ∑ i ∈ Finset.range (m + 1), ∑ _J ∈ Finset.univ.powersetCard i,
          g ^ i * a ^ (Fintype.card ι - i) := by
        gcongr with θ hθ i _ _ hJ
        rw [← (Finset.mem_powersetCard.1 hJ).2]
        exact hF hθ
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul,
          mul_assoc]

end TauCeti
