/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.Holder
-- Private: `ENat.toENNReal_iSup` is used only in a proof.
import Mathlib.Algebra.Order.Floor.Extended
import TauCeti.Algebra.Order.Floor.Abs
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.Data.Int.Interval
import TauCeti.Data.Set.Card
import TauCeti.Topology.MetricSpace.Cover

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
* `Metric.coveringNumber_closure_le` and `Metric.externalCoveringNumber_closure`: closures do not
  increase the internal covering number and preserve the external covering number.
* `HolderOnWith.coveringNumber_image_le`, `HolderWith.coveringNumber_image_le`,
  `HolderWith.externalCoveringNumber_image_le`, `LipschitzOnWith.coveringNumber_image_le`,
  `LipschitzWith.coveringNumber_image_le`, `LipschitzWith.externalCoveringNumber_image_le`, and
  `AntilipschitzWith.coveringNumber_le_image`: covering-number bounds under Hölder, Lipschitz, and
  antilipschitz maps.
* `Metric.eventually_coveringNumber_le_of_scale_rpow`: power-law transfer of eventual
  covering-number bounds under scaling by `C * ε ^ r`.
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
* `TauCeti.exists_finset_isCover_pi_card_le_sum_choose`: in the sup metric on `ι → E`, with
  `n = card ι`, if every vector of `S` lies within `ε` of `A θ` for some `θ ∈ Θ` in all but at
  most `m` coordinates, and within `ε` of `G` in those exceptional coordinates, then `S` has an
  `ε`-cover by at most `#Θ * ∑_{i ≤ m} (n choose i) g^i a^(n - i)` vectors, where `#G ≤ g` and
  `#(A θ) ≤ a`.
* `TotallyBounded.coveringNumber_ne_top`, `TotallyBounded.externalCoveringNumber_ne_top`,
  `TotallyBounded.packingNumber_ne_top`, `TotallyBounded.diamCoverNumber_ne_top`: finiteness at
  every nonzero radius for totally bounded sets; `TotallyBounded.gridCubeCount_ne_top`: finiteness
  for finite `ι` at every radius.
* `TauCeti.diamCoverNumber`: least cardinality, in `ℕ∞`, of a cover by sets of extended diameter
  at most `ε`, with its basic API (`TauCeti.le_diamCoverNumber_iff`,
  `TauCeti.diamCoverNumber_union_le`, `Set.diamCoverNumber_zero`,
  `Set.Nonempty.diamCoverNumber_eq_one_of_ediam_le`) and comparisons with `Metric.coveringNumber`
  and `Metric.externalCoveringNumber`.
* `TauCeti.gridCubeCount`: cardinality, in `ℕ∞`, of the `ε`-grid index image of a subset of
  `ι → ℝ`, with its basic API (`Set.gridCubeCount_zero`) and comparisons with
  `TauCeti.diamCoverNumber`, `Metric.coveringNumber`
  (`TauCeti.gridCubeCount_le_three_pow_mul_coveringNumber`), and `Metric.externalCoveringNumber`.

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

/-- A `HolderOnWith C r` map on `A` bounds the covering number of `f '' A` at radius
`C * ε ^ r` by the covering number of `A` at radius `ε`. -/
theorem _root_.HolderOnWith.coveringNumber_image_le {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {C r : ℝ≥0} {f : X → Y} {A : Set X} (hf : HolderOnWith C r f A)
    (ε : ℝ≥0) :
    coveringNumber (C * ε ^ (r : ℝ)) (f '' A) ≤ coveringNumber ε A := by
  refine le_iInf₂ fun N hNA ↦ le_iInf fun hN ↦ ?_
  exact ((hf.isCover_image hNA hN).coveringNumber_le_encard (image_mono hNA)).trans
    (encard_image_le f N)

/-- A `HolderWith C r` map bounds the covering number of `f '' A` at radius `C * ε ^ r` by the
covering number of `A` at radius `ε`. -/
theorem _root_.HolderWith.coveringNumber_image_le {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {C r : ℝ≥0} {f : X → Y} (hf : HolderWith C r f) (ε : ℝ≥0)
    (A : Set X) :
    coveringNumber (C * ε ^ (r : ℝ)) (f '' A) ≤ coveringNumber ε A :=
  (hf.holderOnWith A).coveringNumber_image_le ε

/-- A `HolderWith C r` map bounds the external covering number of `f '' A` at radius `C * ε ^ r`
by the external covering number of `A` at radius `ε`. -/
theorem _root_.HolderWith.externalCoveringNumber_image_le {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {C r : ℝ≥0} {f : X → Y} (hf : HolderWith C r f) (ε : ℝ≥0)
    (A : Set X) :
    externalCoveringNumber (C * ε ^ (r : ℝ)) (f '' A) ≤ externalCoveringNumber ε A :=
  le_iInf₂ fun N hN ↦
    (hf.isCover_image hN).externalCoveringNumber_le_encard.trans (encard_image_le f N)

/-- A `K`-Lipschitz map on `A` bounds the covering number of `f '' A` at radius `K * ε` by the
covering number of `A` at radius `ε`. -/
theorem _root_.LipschitzOnWith.coveringNumber_image_le {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {K : ℝ≥0} {f : X → Y} {A : Set X} (hf : LipschitzOnWith K f A)
    (ε : ℝ≥0) :
    coveringNumber (K * ε) (f '' A) ≤ coveringNumber ε A := by
  simpa using hf.holderOnWith.coveringNumber_image_le ε

/-- A `K`-Lipschitz map bounds the covering number of `f '' A` at radius `K * ε` by the covering
number of `A` at radius `ε`. -/
theorem _root_.LipschitzWith.coveringNumber_image_le {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) (ε : ℝ≥0)
    (A : Set X) :
    coveringNumber (K * ε) (f '' A) ≤ coveringNumber ε A :=
  hf.lipschitzOnWith.coveringNumber_image_le ε

/-- A `K`-Lipschitz map bounds the external covering number of `f '' A` at radius `K * ε` by the
external covering number of `A` at radius `ε`. -/
theorem _root_.LipschitzWith.externalCoveringNumber_image_le {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) (ε : ℝ≥0)
    (A : Set X) :
    externalCoveringNumber (K * ε) (f '' A) ≤ externalCoveringNumber ε A := by
  simpa using hf.holderWith.externalCoveringNumber_image_le ε A

/-- A `K`-antilipschitz map bounds the covering number of `A` at radius `K * ε` by the covering
number of `f '' A` at radius `ε`. -/
theorem _root_.AntilipschitzWith.coveringNumber_le_image {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {K : ℝ≥0} {f : X → Y} (hf : AntilipschitzWith K f) (ε : ℝ≥0)
    (A : Set X) :
    coveringNumber (K * ε) A ≤ coveringNumber ε (f '' A) := by
  refine le_iInf₂ fun N hNA ↦ le_iInf fun hN ↦ ?_
  obtain ⟨M, hMA, hM⟩ := SurjOn.exists_bijOn_subset hNA
  rw [← hM.image_eq, hM.injOn.encard_image]
  refine IsCover.coveringNumber_le_encard hMA fun x hx ↦ ?_
  obtain ⟨y, hy, hxy⟩ := hN (mem_image_of_mem f hx)
  obtain ⟨m, hm, rfl⟩ := hM.image_eq ▸ hy
  exact ⟨m, hm, (hf x m).trans (by rw [ENNReal.coe_mul]; exact mul_le_mul_right hxy _)⟩

/-- An isometry between pseudo-emetric spaces preserves covering numbers. Unlike Mathlib's
`Isometry.coveringNumber_image'`, this does not assume that the isometry is injective. -/
theorem _root_.Isometry.coveringNumber_image_eq {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} (hf : Isometry f) (ε : ℝ≥0) (A : Set X) :
    coveringNumber ε (f '' A) = coveringNumber ε A :=
  le_antisymm (by simpa using hf.lipschitzWith.lipschitzOnWith.coveringNumber_image_le ε)
    (by simpa using hf.antilipschitzWith.coveringNumber_le_image ε A)

open Filter in
open scoped Topology in
/-- If `N(C * ε ^ r, B) ≤ N(ε, A)` for small `ε > 0`, with `d₀ < r * d`, then
`N(ε, A) ≤ ε ^ (-d₀)` eventually implies `N(C * ε ^ r, B) ≤ (C * ε ^ r) ^ (-d)`. -/
theorem eventually_coveringNumber_le_of_scale_rpow {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {A : Set X} {B : Set Y} {C r d₀ d : ℝ≥0} (hd : d₀ < r * d)
    (h : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, coveringNumber (C * ε ^ (r : ℝ)) B ≤ coveringNumber ε A) :
    ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
      (coveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) →
        (coveringNumber (C * ε ^ (r : ℝ)) B : ℝ≥0∞) ≤
          ((C * ε ^ (r : ℝ) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by
  rcases eq_or_ne C 0 with rfl | hC
  · have hd_pos : 0 < d := pos_of_mul_pos_right ((zero_le (a := d₀)).trans_lt hd) zero_le
    exact Eventually.of_forall fun _ _ ↦ by
      simp [ENNReal.top_rpow_of_pos (NNReal.coe_pos.2 hd_pos)]
  have hc0 : (C : ℝ≥0∞) ^ (d : ℝ) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hC]
  have hc : (C : ℝ≥0∞) ^ (d : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg d.coe_nonneg ENNReal.coe_ne_top
  filter_upwards [h, ENNReal.eventually_mul_inv_rpow_le hc (NNReal.coe_lt_coe.2 hd)] with
    ε hN hpow hA
  have hrhs : ((C * ε ^ (r : ℝ) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) =
      ((C : ℝ≥0∞) ^ (d : ℝ))⁻¹ * (ε : ℝ≥0∞)⁻¹ ^ ((r * d : ℝ≥0) : ℝ) := by
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ r.coe_nonneg,
      ENNReal.mul_inv (.inl (ENNReal.coe_ne_zero.2 hC)) (.inl ENNReal.coe_ne_top)]
    simp only [ENNReal.mul_rpow_of_nonneg _ _ d.coe_nonneg, ENNReal.inv_rpow,
      NNReal.coe_mul, ENNReal.rpow_mul]
  calc (coveringNumber (C * ε ^ (r : ℝ)) B : ℝ≥0∞)
      ≤ coveringNumber ε A := ENat.toENNReal_le.2 hN
    _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := hA
    _ ≤ ((C : ℝ≥0∞) ^ (d : ℝ))⁻¹ * (ε : ℝ≥0∞)⁻¹ ^ ((r * d : ℝ≥0) : ℝ) :=
      (ENNReal.mul_le_iff_le_inv hc0 hc).1 hpow
    _ = ((C * ε ^ (r : ℝ) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) := hrhs.symm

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
    externalCoveringNumber ε A ≤ k ↔ ∃ N : Finset X, N.card ≤ k ∧ IsCover ε A N :=
  Set.iInf_encard_le_natCast_iff

/-- The external covering number is finite exactly when a finite cover exists. -/
theorem externalCoveringNumber_ne_top_iff {X : Type*} [PseudoEMetricSpace X]
    {s : Set X} {r : ℝ≥0} :
    externalCoveringNumber r s ≠ ⊤ ↔ ∃ N : Set X, N.Finite ∧ IsCover r s N := by
  rw [← lt_top_iff_ne_top, externalCoveringNumber]
  simp only [iInf_lt_iff, exists_prop, Set.encard_lt_top_iff, and_comm]

/-- Taking the closure does not increase the internal covering number. -/
theorem coveringNumber_closure_le {X : Type*} [PseudoEMetricSpace X] (ε : ℝ≥0) (A : Set X) :
    coveringNumber ε (closure A) ≤ coveringNumber ε A := by
  by_cases hA : coveringNumber ε A = ⊤
  · simp [hA]
  exact ((isCover_minimalCover hA).closure_of_finite finite_minimalCover).coveringNumber_le_encard
    (minimalCover_subset.trans subset_closure) |>.trans_eq (encard_minimalCover hA)

/-- Taking the closure does not change the external covering number. -/
@[simp]
theorem externalCoveringNumber_closure {X : Type*} [PseudoEMetricSpace X] (ε : ℝ≥0)
    (A : Set X) :
    externalCoveringNumber ε (closure A) = externalCoveringNumber ε A := by
  refine le_antisymm ?_ (externalCoveringNumber_mono_set subset_closure)
  by_cases hA : externalCoveringNumber ε A = ⊤
  · simp [hA]
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hA
  obtain ⟨N, hcard, hN⟩ := externalCoveringNumber_le_natCast_iff.1 hk.ge
  exact (externalCoveringNumber_le_natCast_iff.2
    ⟨N, hcard, hN.closure_of_finite N.finite_toSet⟩).trans_eq hk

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

end Metric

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

/-! ### Finiteness of covering and packing numbers on totally bounded sets -/

/-- A totally bounded set has finite covering number at every nonzero radius. -/
theorem _root_.TotallyBounded.coveringNumber_ne_top {X : Type*} [PseudoEMetricSpace X] {A : Set X}
    (hA : TotallyBounded A) {ε : ℝ≥0} (hε : ε ≠ 0) : coveringNumber ε A ≠ ⊤ := by
  obtain ⟨C, hCA, hCfin, hC⟩ := exists_finite_isCover_of_totallyBounded hε hA
  exact ne_top_of_le_ne_top hCfin.encard_lt_top.ne (hC.coveringNumber_le_encard hCA)

/-- A totally bounded set has finite external covering number at every nonzero radius. -/
theorem _root_.TotallyBounded.externalCoveringNumber_ne_top {X : Type*} [PseudoEMetricSpace X]
    {A : Set X} (hA : TotallyBounded A) {ε : ℝ≥0} (hε : ε ≠ 0) :
    externalCoveringNumber ε A ≠ ⊤ :=
  ne_top_of_le_ne_top (hA.coveringNumber_ne_top hε) (externalCoveringNumber_le_coveringNumber ε A)

private theorem ne_top_of_mul_le_externalCoveringNumber {X : Type*} [PseudoEMetricSpace X]
    {A : Set X} (hA : TotallyBounded A) {N : ℝ≥0 → ℕ∞} {a : ℝ≥0} (ha : a ≠ 0)
    (hN : ∀ r, N (a * r) ≤ externalCoveringNumber r A) {ε : ℝ≥0} (hε : ε ≠ 0) :
    N ε ≠ ⊤ := by
  have hle : N ε ≤ externalCoveringNumber (ε / a) A := by
    simpa [mul_div_cancel₀ ε ha] using hN (ε / a)
  exact ne_top_of_le_ne_top (hA.externalCoveringNumber_ne_top (div_ne_zero hε ha)) hle

/-- A totally bounded set has finite packing number at every nonzero radius. -/
theorem _root_.TotallyBounded.packingNumber_ne_top {X : Type*} [PseudoEMetricSpace X] {A : Set X}
    (hA : TotallyBounded A) {ε : ℝ≥0} (hε : ε ≠ 0) : packingNumber ε A ≠ ⊤ :=
  ne_top_of_mul_le_externalCoveringNumber (N := fun r => packingNumber r A) hA (two_ne_zero' ℝ≥0)
    (fun r => packingNumber_two_mul_le_externalCoveringNumber r A) hε

/-! ### Covering numbers by sets of bounded diameter -/

/-- The least cardinality (in `ℕ∞`) of a family of sets of extended diameter at most `ε` whose
union covers `A`. -/
noncomputable def diamCoverNumber {X : Type*} [PseudoEMetricSpace X] (ε : ℝ≥0) (A : Set X) : ℕ∞ :=
  ⨅ (S : Set (Set X)) (_ : A ⊆ ⋃ s ∈ S, s) (_ : ∀ s ∈ S, ediam s ≤ ε), S.encard

section DiamCoverNumber

variable {X : Type*} [PseudoEMetricSpace X] {A B : Set X} {ε δ : ℝ≥0}

/-- Defining expression of `diamCoverNumber`. -/
theorem diamCoverNumber_def (ε : ℝ≥0) (A : Set X) :
    diamCoverNumber ε A =
      ⨅ (S : Set (Set X)) (_ : A ⊆ ⋃ s ∈ S, s) (_ : ∀ s ∈ S, ediam s ≤ ε), S.encard := (rfl)

/-- A cover of `A` by sets of extended diameter at most `ε` bounds `diamCoverNumber ε A`. -/
theorem diamCoverNumber_le_encard {S : Set (Set X)} (hcov : A ⊆ ⋃ s ∈ S, s)
    (hdiam : ∀ s ∈ S, ediam s ≤ ε) : diamCoverNumber ε A ≤ S.encard :=
  iInf₂_le_of_le S hcov (iInf_le _ hdiam)

/-- Lower-bound universal property of `diamCoverNumber`: `n ≤ diamCoverNumber ε A` if and only if
every cover of `A` by sets of extended diameter at most `ε` has cardinality at least `n`. -/
theorem le_diamCoverNumber_iff {n : ℕ∞} :
    n ≤ diamCoverNumber ε A ↔
      ∀ S : Set (Set X), A ⊆ ⋃ s ∈ S, s → (∀ s ∈ S, ediam s ≤ ε) → n ≤ S.encard := by
  simp only [diamCoverNumber, le_iInf_iff]

/-- `diamCoverNumber ε A ≤ k` if and only if `A` is covered by a `Finset` of at most `k` sets,
each of extended diameter at most `ε`. -/
theorem diamCoverNumber_le_natCast_iff {k : ℕ} :
    diamCoverNumber ε A ≤ k ↔
      ∃ S : Finset (Set X), S.card ≤ k ∧ A ⊆ ⋃ s ∈ S, s ∧ ∀ s ∈ S, ediam s ≤ ε := by
  simp_rw [diamCoverNumber, iInf_and', Set.iInf_encard_le_natCast_iff, Finset.mem_coe]

/-- `diamCoverNumber ε A` is finite if and only if `A` has a finite cover by sets of extended
diameter at most `ε`. -/
theorem diamCoverNumber_ne_top_iff :
    diamCoverNumber ε A ≠ ⊤ ↔
      ∃ S : Set (Set X), S.Finite ∧ A ⊆ ⋃ s ∈ S, s ∧ ∀ s ∈ S, ediam s ≤ ε := by
  rw [← lt_top_iff_ne_top, diamCoverNumber]
  simp only [iInf_lt_iff, exists_prop, Set.encard_lt_top_iff]
  exact ⟨fun ⟨S, hcov, hdiam, hfin⟩ => ⟨S, hfin, hcov, hdiam⟩,
    fun ⟨S, hfin, hcov, hdiam⟩ => ⟨S, hcov, hdiam, hfin⟩⟩

@[simp]
theorem diamCoverNumber_empty (ε : ℝ≥0) : diamCoverNumber ε (∅ : Set X) = 0 :=
  le_antisymm ((diamCoverNumber_le_encard (S := ∅) (by simp) (by simp)).trans_eq (by simp)) bot_le

@[simp]
theorem diamCoverNumber_eq_zero : diamCoverNumber ε A = 0 ↔ A = ∅ := by
  simp only [diamCoverNumber, ENat.iInf_eq_zero, Set.encard_eq_zero]
  simp

@[simp]
theorem diamCoverNumber_pos_iff : 0 < diamCoverNumber ε A ↔ A.Nonempty := by
  rw [← not_iff_not]
  simp [not_nonempty_iff_eq_empty]

theorem diamCoverNumber_le_encard_self (ε : ℝ≥0) (A : Set X) :
    diamCoverNumber ε A ≤ A.encard := by
  refine (diamCoverNumber_le_encard (S := (fun x => ({x} : Set X)) '' A) ?_ ?_).trans
    (Set.encard_image_le _ _)
  · rw [Set.biUnion_image, Set.biUnion_of_singleton]
  · rintro _ ⟨x, -, rfl⟩
    simp

theorem diamCoverNumber_anti (h : ε ≤ δ) : diamCoverNumber δ A ≤ diamCoverNumber ε A :=
  le_diamCoverNumber_iff.2 fun _ hcov hdiam =>
    diamCoverNumber_le_encard hcov fun s hs => (hdiam s hs).trans (ENNReal.coe_le_coe.2 h)

theorem diamCoverNumber_mono_set (h : A ⊆ B) : diamCoverNumber ε A ≤ diamCoverNumber ε B :=
  le_diamCoverNumber_iff.2 fun _ hcov hdiam => diamCoverNumber_le_encard (h.trans hcov) hdiam

/-- The diameter covering number of `A ∪ B` at diameter `ε` is at most the sum of the diameter
covering numbers of `A` and `B` at the same diameter. -/
theorem diamCoverNumber_union_le (ε : ℝ≥0) (A B : Set X) :
    diamCoverNumber ε (A ∪ B) ≤ diamCoverNumber ε A + diamCoverNumber ε B := by
  simp only [diamCoverNumber, ENat.iInf_add, ENat.add_iInf, le_iInf_iff]
  intro T hTcov hTdiam S hScov hSdiam
  refine (diamCoverNumber_le_encard (S := S ∪ T) ?_ ?_).trans (Set.encard_union_le S T)
  · rw [Set.biUnion_union]
    exact Set.union_subset_union hScov hTcov
  · rintro s (hs | hs)
    exacts [hSdiam s hs, hTdiam s hs]

/-- The internal covering number at radius `ε` is at most the diameter covering number at
diameter `ε`: picking one point of `A` in each covering set that meets `A` yields an internal
`ε`-cover. -/
theorem coveringNumber_le_diamCoverNumber (ε : ℝ≥0) (A : Set X) :
    coveringNumber ε A ≤ diamCoverNumber ε A :=
  le_diamCoverNumber_iff.2 fun _ hcov hdiam =>
    coveringNumber_le_encard_of_subset_biUnion hcov hdiam

@[simp]
theorem _root_.Set.diamCoverNumber_zero {E : Type*} [EMetricSpace E] (A : Set E) :
    diamCoverNumber 0 A = A.encard := by
  refine le_antisymm (diamCoverNumber_le_encard_self 0 A) ?_
  rw [← coveringNumber_zero]
  exact coveringNumber_le_diamCoverNumber 0 A

theorem _root_.Set.Nonempty.diamCoverNumber_eq_one_of_ediam_le (hne : A.Nonempty)
    (hA : ediam A ≤ ε) : diamCoverNumber ε A = 1 := by
  refine le_antisymm ?_ ?_
  · exact (diamCoverNumber_le_encard (S := {A}) (by simp) (by simp [hA])).trans_eq (by simp)
  · simpa [Order.one_le_iff_pos]

theorem diamCoverNumber_le_one_of_ediam_le (hA : ediam A ≤ ε) : diamCoverNumber ε A ≤ 1 := by
  rcases eq_empty_or_nonempty A with rfl | hne
  · simp
  · exact (hne.diamCoverNumber_eq_one_of_ediam_le hA).le

@[simp]
theorem diamCoverNumber_singleton (ε : ℝ≥0) (x : X) : diamCoverNumber ε ({x} : Set X) = 1 :=
  (Set.singleton_nonempty x).diamCoverNumber_eq_one_of_ediam_le (by simp)

/-- The diameter covering number at diameter `2 * ε` is at most the external covering number at
radius `ε`: closed balls of radius `ε` have extended diameter at most `2 * ε`. -/
theorem diamCoverNumber_two_mul_le_externalCoveringNumber (ε : ℝ≥0) (A : Set X) :
    diamCoverNumber (2 * ε) A ≤ externalCoveringNumber ε A := by
  simp only [externalCoveringNumber, le_iInf_iff]
  intro C hC
  refine (diamCoverNumber_le_encard (S := (fun c => closedEBall c ε) '' C) ?_ ?_).trans
    (Set.encard_image_le _ _)
  · rw [Set.biUnion_image]
    exact Metric.isCover_iff_subset_iUnion_closedEBall.1 hC
  · rintro _ ⟨c, -, rfl⟩
    rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
    exact ediam_closedEBall_le

/-- A totally bounded set has finite diameter covering number at every nonzero diameter. -/
theorem _root_.TotallyBounded.diamCoverNumber_ne_top (hA : TotallyBounded A) (hε : ε ≠ 0) :
    diamCoverNumber ε A ≠ ⊤ :=
  ne_top_of_mul_le_externalCoveringNumber (N := fun r => diamCoverNumber r A) hA (two_ne_zero' ℝ≥0)
    (fun r => diamCoverNumber_two_mul_le_externalCoveringNumber r A) hε

end DiamCoverNumber

/-! ### Grid-cube counts in `ι → ℝ` -/

/-- The number (in `ℕ∞`) of half-open axis-aligned cubes of side length `ε` in the lattice
`ε • (ι → ℤ)` that meet `A`. At `ε = 0` division by `0` maps every point to `0`. -/
noncomputable def gridCubeCount {ι : Type*} (ε : ℝ≥0) (A : Set (ι → ℝ)) : ℕ∞ :=
  ((fun (x : ι → ℝ) (i : ι) => ⌊x i / (ε : ℝ)⌋) '' A).encard

section GridCubeCount

variable {ι : Type*} {ε : ℝ≥0} {A B : Set (ι → ℝ)}

/-- Defining expression of `gridCubeCount`. -/
theorem gridCubeCount_def (ε : ℝ≥0) (A : Set (ι → ℝ)) :
    gridCubeCount ε A = ((fun (x : ι → ℝ) (i : ι) => ⌊x i / (ε : ℝ)⌋) '' A).encard := (rfl)

@[simp]
theorem gridCubeCount_empty (ε : ℝ≥0) : gridCubeCount ε (∅ : Set (ι → ℝ)) = 0 := by
  simp [gridCubeCount]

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

open scoped Classical in
theorem _root_.Set.gridCubeCount_zero (A : Set (ι → ℝ)) :
    gridCubeCount 0 A = if A.Nonempty then 1 else 0 := by
  split_ifs with h
  · simp [gridCubeCount, h.image_const]
  · simp [Set.not_nonempty_iff_eq_empty.1 h]

theorem gridCubeCount_le_encard_self (ε : ℝ≥0) (A : Set (ι → ℝ)) :
    gridCubeCount ε A ≤ A.encard :=
  Set.encard_image_le _ A

theorem gridCubeCount_mono_set (h : A ⊆ B) : gridCubeCount ε A ≤ gridCubeCount ε B :=
  Set.encard_le_encard (Set.image_mono h)

theorem gridCubeCount_union_le (ε : ℝ≥0) (A B : Set (ι → ℝ)) :
    gridCubeCount ε (A ∪ B) ≤ gridCubeCount ε A + gridCubeCount ε B := by
  rw [gridCubeCount, Set.image_union]
  exact Set.encard_union_le _ _

/-- For `ε > 0` and finite index type `ι`, the diameter covering number of `A ⊆ ι → ℝ` at
diameter `ε` is at most the number of `ε`-grid cubes meeting `A`. -/
theorem diamCoverNumber_le_gridCubeCount [Fintype ι] (hε : 0 < ε) (A : Set (ι → ℝ)) :
    diamCoverNumber ε A ≤ gridCubeCount ε A := by
  let idx : (ι → ℝ) → (ι → ℤ) := fun x i => ⌊x i / (ε : ℝ)⌋
  let cube : (ι → ℤ) → Set (ι → ℝ) := fun k => idx ⁻¹' {k}
  refine (diamCoverNumber_le_encard (S := cube '' (idx '' A)) ?_ ?_).trans
    (Set.encard_image_le cube _)
  · rw [Set.biUnion_image, Set.biUnion_preimage_singleton]
    exact Set.subset_preimage_image idx A
  · rintro _ ⟨k, -, rfl⟩
    refine ediam_le fun x hx y hy => edist_pi_le_iff.2 fun i => ?_
    have hx' : ⌊x i / (ε : ℝ)⌋ = k i := congrFun hx i
    have hy' : ⌊y i / (ε : ℝ)⌋ = k i := congrFun hy i
    have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
    have habs : |x i / (ε : ℝ) - y i / (ε : ℝ)| ≤ 1 :=
      (Int.abs_sub_lt_one_of_floor_eq_floor (hx'.trans hy'.symm)).le
    have hdist : dist (x i) (y i) ≤ (ε : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos hε', div_le_one hε'] at habs
      simpa [Real.dist_eq] using habs
    simpa only [edist_le_coe, dist_le_coe] using hdist

/-- For `ε > 0` and finite index type `ι`, the covering number of `A ⊆ ι → ℝ` at radius `ε` is at
most the number of `ε`-grid cubes meeting `A`. -/
theorem coveringNumber_le_gridCubeCount [Fintype ι] (hε : 0 < ε) (A : Set (ι → ℝ)) :
    coveringNumber ε A ≤ gridCubeCount ε A :=
  (coveringNumber_le_diamCoverNumber ε A).trans (diamCoverNumber_le_gridCubeCount hε A)

/-- For finite index type `ι` and any radius `ε : ℝ≥0`, the number of `ε`-grid cubes meeting `A`
is at most `3 ^ Fintype.card ι` times the external covering number of `A` at radius `ε`. -/
theorem gridCubeCount_le_three_pow_mul_externalCoveringNumber [Fintype ι] (ε : ℝ≥0)
    (A : Set (ι → ℝ)) :
    gridCubeCount ε A ≤ (3 : ℕ∞) ^ Fintype.card ι * externalCoveringNumber ε A := by
  classical
  let idx : (ι → ℝ) → (ι → ℤ) := fun x i => ⌊x i / (ε : ℝ)⌋
  have h3₀ : (3 : ℕ∞) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by simp)
  rw [externalCoveringNumber]
  simp_rw [ENat.mul_iInf_of_ne h3₀]
  refine le_iInf₂ fun C hC => ?_
  let e := Int.finSuccEquivIccSub 1 2
  let shift : (ι → ℝ) × (ι → Fin 3) → (ι → ℤ) := fun p i => idx p.1 i + (e (p.2 i) : ℤ)
  have hsub : idx '' A ⊆ shift '' (C ×ˢ (Set.univ : Set (ι → Fin 3))) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hdist⟩ := hC hx
    have hcoord (i : ι) : |idx x i - idx c i| ≤ 1 := by
      refine Int.abs_floor_sub_floor_le_one ?_
      have hdi : dist (x i) (c i) ≤ (ε : ℝ) := by
        simpa only [edist_le_coe, dist_le_coe] using (edist_pi_le_iff.1 hdist) i
      rw [Real.dist_eq] at hdi
      rcases eq_zero_or_pos ε with rfl | hε'
      · simp
      · have hεr : (0 : ℝ) < ε := NNReal.coe_pos.2 hε'
        rw [← sub_div, abs_div, abs_of_pos hεr]
        exact (div_le_one hεr).2 hdi
    let j : ι → Fin 3 := fun i => e.symm ⟨idx x i - idx c i, Set.mem_Icc.mpr <| by
      have hi := abs_le.mp (hcoord i)
      exact ⟨by omega, hi.2⟩⟩
    refine ⟨(c, j), ⟨hc, Set.mem_univ j⟩, funext fun i => ?_⟩
    simp only [shift, j, e.apply_symm_apply, add_sub_cancel]
  calc gridCubeCount ε A
      ≤ (shift '' (C ×ˢ (Set.univ : Set (ι → Fin 3)))).encard := Set.encard_le_encard hsub
    _ ≤ (C ×ˢ (Set.univ : Set (ι → Fin 3))).encard := Set.encard_image_le shift _
    _ = C.encard * (Set.univ : Set (ι → Fin 3)).encard := Set.encard_prod
    _ = (3 : ℕ∞) ^ Fintype.card ι * C.encard := by
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_fin,
        mul_comm]
      push_cast
      rfl

/-- For finite index type `ι` and any radius `ε : ℝ≥0`, the number of `ε`-grid cubes meeting `A`
is at most `3 ^ Fintype.card ι` times the covering number of `A` at radius `ε`. -/
theorem gridCubeCount_le_three_pow_mul_coveringNumber [Fintype ι] (ε : ℝ≥0) (A : Set (ι → ℝ)) :
    gridCubeCount ε A ≤ (3 : ℕ∞) ^ Fintype.card ι * coveringNumber ε A :=
  (gridCubeCount_le_three_pow_mul_externalCoveringNumber ε A).trans
    (mul_le_mul_right (externalCoveringNumber_le_coveringNumber ε A) _)

/-- For finite `ι`, a totally bounded subset of `ι → ℝ` meets only finitely many `ε`-grid cubes,
for every `ε : ℝ≥0`. -/
theorem _root_.TotallyBounded.gridCubeCount_ne_top [Finite ι] (hA : TotallyBounded A) (ε : ℝ≥0) :
    gridCubeCount ε A ≠ ⊤ := by
  classical
  rcases eq_zero_or_pos ε with rfl | hε
  · rw [Set.gridCubeCount_zero]
    split_ifs <;> simp
  · let : Fintype ι := Fintype.ofFinite ι
    exact ne_top_of_le_ne_top
      (WithTop.mul_ne_top (WithTop.pow_ne_top (ENat.ofNat_ne_top 3))
        (hA.externalCoveringNumber_ne_top hε.ne'))
      (gridCubeCount_le_three_pow_mul_externalCoveringNumber ε A)

end GridCubeCount

end TauCeti
