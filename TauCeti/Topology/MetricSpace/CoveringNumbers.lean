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
* `Metric.coveringNumber_le_encard_of_subset_biUnion`: a cover of a set by an indexed family of
  sets of diameter at most `ε` bounds its covering number at radius `ε` by the size of the index
  set.
* `Metric.externalCoveringNumber_ne_top_iff`: finiteness of the external covering number
  is equivalent to existence of a finite cover.
* `Isometry.packingNumber_image'`, `Isometry.packingNumber_image` and
  `Metric.packingNumber_subtype_univ`: injective isometries preserve packing numbers,
  including the inclusion of a subset with its induced metric.
* `TauCeti.packingNumber_le_of_forall_finset_card_le`: a finite bound on the sizes of the finite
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

/-- If every finite `ε`-separated subset of `A` has at most `B ≠ ∞` elements, then the packing
number of `A` at scale `ε` is at most `B`. -/
theorem packingNumber_le_of_forall_finset_card_le {X : Type*} [PseudoEMetricSpace X] {ε : ℝ≥0}
    {A : Set X} {B : ℝ≥0∞} (hB : B ≠ ∞)
    (h : ∀ s : Finset X, (s : Set X) ⊆ A → IsSeparated ε (s : Set X) → (s.card : ℝ≥0∞) ≤ B) :
    (packingNumber ε A : ℝ≥0∞) ≤ B := by
  rw [packingNumber]
  simp only [ENat.toENNReal_iSup]
  refine iSup₂_le fun C hCA ↦ iSup_le fun hC ↦ ?_
  rcases C.finite_or_infinite with hCf | hCi
  · rw [hCf.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
    exact h hCf.toFinset (by simpa using hCA) (by simpa using hC)
  · -- An infinite separated subset would contain finite separated subsets of every size.
    exfalso
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hB
    obtain ⟨s, hsC, rfl⟩ := hCi.exists_subset_card_eq n
    exact (h s (hsC.trans hCA) (hC.subset hsC)).not_gt hn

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

/-- An isometry that is injective on a set preserves its packing number. -/
theorem Isometry.packingNumber_image' {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} (hf : Isometry f) {A : Set X} (hinj : InjOn f A)
    (r : ℝ≥0) : packingNumber r (f '' A) = packingNumber r A := by
  apply le_antisymm
  · rw [packingNumber]
    refine iSup_le fun C ↦ iSup_le fun hC ↦ iSup_le fun hsep ↦ ?_
    let B := A ∩ f ⁻¹' C
    have hBA : B ⊆ A := inter_subset_left
    have himage : f '' B = C := by
      refine Subset.antisymm (fun y ⟨x, hx, hxy⟩ ↦ hxy ▸ hx.2) ?_
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hC hy
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
    have hB : IsSeparated (r : ℝ≥0∞) B := by
      intro x hx y hy hxy
      rw [← hf.edist_eq x y]
      exact hsep hx.2 hy.2 (fun heq ↦ hxy (hinj hx.1 hy.1 heq))
    rw [← himage, (hinj.mono hBA).encard_image]
    exact hB.encard_le_packingNumber hBA
  · rw [packingNumber]
    refine iSup_le fun C ↦ iSup_le fun hC ↦ iSup_le fun hsep ↦ ?_
    have himage : IsSeparated (r : ℝ≥0∞) (f '' C) := by
      simpa only [div_one] using hsep.image_antilipschitz hf.antilipschitzWith zero_lt_one
    rw [← (hinj.mono hC).encard_image]
    exact himage.encard_le_packingNumber (image_mono hC)

/-- An isometry from an extended metric space preserves packing numbers. -/
theorem Isometry.packingNumber_image {X Y : Type*} [EMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (A : Set X) (r : ℝ≥0) :
    packingNumber r (f '' A) = packingNumber r A :=
  hf.packingNumber_image' hf.injective.injOn r

namespace Metric

/-- A subset has the same packing number with its induced metric as in the ambient space. -/
@[simp]
theorem packingNumber_subtype_univ {X : Type*} [PseudoEMetricSpace X] (s : Set X) (r : ℝ≥0) :
    packingNumber r (univ : Set s) = packingNumber r s := by
  simpa only [image_univ, Subtype.range_coe] using
    (isometry_subtypeVal (s := s)).packingNumber_image'
      (A := univ) Subtype.val_injective.injOn r |>.symm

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
  constructor
  · intro h
    have hlt : externalCoveringNumber ε A < (k : ℕ∞) + 1 :=
      (ENat.lt_add_one_iff (ENat.natCast_ne_top k)).mpr h
    simp only [externalCoveringNumber, iInf_lt_iff] at hlt
    obtain ⟨C, hC, hcard⟩ := hlt
    have hle : C.encard ≤ k := (ENat.lt_add_one_iff (ENat.natCast_ne_top k)).mp hcard
    have hfin : C.Finite := encard_lt_top_iff.mp (hle.trans_lt (ENat.natCast_lt_top k))
    refine ⟨hfin.toFinset, ?_, by simpa using hC⟩
    rwa [← Nat.cast_le (α := ℕ∞), ← hfin.encard_eq_coe_toFinset_card]
  · rintro ⟨N, hcard, hcov⟩
    exact hcov.externalCoveringNumber_le_encard.trans (by simpa using hcard)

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

end TauCeti
