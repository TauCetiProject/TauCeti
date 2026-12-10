/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Path
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Short paths in finite-length compact connected metric sets

In a compact connected metric set of finite one-dimensional Hausdorff measure, any two
points can be joined by a Lipschitz path whose constant is at most that measure.
Small-diameter open covers give finite chains of bounded total length. Compactness
then turns chains of vanishing mesh into a path in the set.
-/

public section
noncomputable section

open Filter Function MeasureTheory Measure Metric Set Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [MetricSpace X]

private theorem exists_open_cover_ediam_le [MeasurableSpace X] [BorelSpace X]
    {K : Set X} (hK : μH[1] K ≠ ∞) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ U : ℕ → Set X, (∀ i, IsOpen (U i)) ∧ K ⊆ ⋃ i, U i ∧
      (∀ i, ediam (U i) ≤ δ) ∧ ∑' i, ediam (U i) ≤ μH[1] K + δ := by
  let r : ℝ≥0 := δ / 2
  have hr : 0 < r := half_pos hδ
  have hr' : 0 < (r : ℝ≥0∞) := ENNReal.coe_pos.mpr hr
  have hcontent := (le_iSup₂ (f := fun a (_ : 0 < a) ↦
    ⨅ (c : ℕ → Set X) (_ : K ⊆ ⋃ i, c i) (_ : ∀ i, ediam (c i) ≤ a),
      ∑' i, ⨆ _ : (c i).Nonempty, ediam (c i) ^ (1 : ℝ)) _ hr').trans_eq
      (hausdorffMeasure_apply 1 K).symm
  obtain ⟨V, hV⟩ := iInf_lt_iff.mp (hcontent.trans_lt (ENNReal.lt_add_right hK hr'.ne'))
  obtain ⟨hcov, hV⟩ := iInf_lt_iff.mp hV
  obtain ⟨hmesh, hV⟩ := iInf_lt_iff.mp hV
  have hediam (s : Set X) : (⨆ _ : s.Nonempty, ediam s ^ (1 : ℝ)) = ediam s := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · simp [hs]
  simp only [hediam] at hV
  obtain ⟨η, hη, hηsum⟩ := ENNReal.exists_pos_sum_of_countable hr'.ne' ℕ
  let U (i : ℕ) := thickening (↑(η i / 2)) (V i)
  have hVU (i : ℕ) : V i ⊆ U i :=
    self_subset_thickening (NNReal.coe_pos.mpr (half_pos (hη i))) _
  have hdiam (i : ℕ) : ediam (U i) ≤ ediam (V i) + η i := by
    refine (ediam_thickening_le (η i / 2)).trans_eq ?_
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, mul_div_cancel₀ _ two_ne_zero]
  have hrδ : (r : ℝ≥0∞) + r = δ := by
    rw [← ENNReal.coe_add]
    exact_mod_cast add_halves δ
  refine ⟨U, fun _ ↦ isOpen_thickening, hcov.trans (iUnion_mono hVU), ?_, ?_⟩
  · intro i
    rw [← hrδ]
    have hηi : (η i : ℝ≥0∞) ≤ r :=
      (le_tsum (fun j ↦ (η j : ℝ≥0∞)) i).trans hηsum.le
    exact (hdiam i).trans (add_le_add (hmesh i) hηi)
  · calc
      ∑' i, ediam (U i) ≤ ∑' i, (ediam (V i) + η i) := tsum_le_tsum hdiam
      _ = (∑' i, ediam (V i)) + ∑' i, (η i : ℝ≥0∞) := tsum_add
      _ ≤ (μH[1] K + r) + r := add_le_add hV.le hηsum.le
      _ = _ := by rw [add_assoc, hrδ]

private def coverGraph (U : ℕ → Set X) : SimpleGraph ℕ where
  Adj i j := i ≠ j ∧ (U i ∩ U j).Nonempty
  symm := ⟨by
    intro i j hij
    exact ⟨hij.1.symm, by simpa only [inter_comm] using hij.2⟩⟩
  loopless := ⟨fun i h ↦ h.1 rfl⟩

private theorem coverGraph_reachable [PreconnectedSpace X] {U : ℕ → Set X}
    (hopen : ∀ i, IsOpen (U i)) (hcov : (univ : Set X) ⊆ ⋃ i, U i)
    {i j : ℕ} (hi : (U i).Nonempty) (hj : (U j).Nonempty) : (coverGraph U).Reachable i j := by
  let G := coverGraph U
  let A := ⋃ k : {k // G.Reachable i k}, U k.val
  let B := ⋃ k : {k // ¬ G.Reachable i k}, U k.val
  have hA : IsOpen A := isOpen_iUnion fun k ↦ hopen k.val
  have hB : IsOpen B := isOpen_iUnion fun k ↦ hopen k.val
  have hdis : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    obtain ⟨a, ha⟩ := mem_iUnion.mp hxA
    obtain ⟨b, hb⟩ := mem_iUnion.mp hxB
    by_cases hab : a.val = b.val
    · exact b.property (hab ▸ a.property)
    · have hAdj : G.Adj a.val b.val := ⟨hab, x, ha, hb⟩
      exact b.property (a.property.trans hAdj.reachable)
  have hcover : (univ : Set X) ⊆ A ∪ B := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov hx)
    by_cases h : G.Reachable i k
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k, h⟩, hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k, h⟩, hk⟩)
  rcases isPreconnected_univ.subset_or_subset hA hB hdis hcover with hU | hU
  · by_contra h
    obtain ⟨y, hy⟩ := hj
    exact Set.disjoint_left.mp hdis (hU (mem_univ y)) (mem_iUnion.mpr ⟨⟨j, h⟩, hy⟩)
  · obtain ⟨x, hx⟩ := hi
    exact (Set.disjoint_left.mp hdis
      (mem_iUnion.mpr ⟨⟨i, SimpleGraph.Reachable.refl i⟩, hx⟩) (hU (mem_univ x))).elim

private theorem exists_chain_of_walk {U : ℕ → Set X} {δ : ℝ≥0∞}
    (hmesh : ∀ i, ediam (U i) ≤ δ) {i j : ℕ} (w : (coverGraph U).Walk i j)
    {x y : X} (hx : x ∈ U i) (hy : y ∈ U j) :
    ∃ (n : ℕ) (v : ℕ → X), v 0 = x ∧ v n = y ∧
      (∀ k < n, edist (v k) (v (k + 1)) ≤ δ) ∧
      (∑ k ∈ Finset.range n, edist (v k) (v (k + 1))) ≤ (w.support.map (ediam ∘ U)).sum := by
  induction w generalizing x y with
  | nil =>
    let v (k : ℕ) : X := if k = 0 then x else y
    refine ⟨1, v, rfl, rfl, ?_, ?_⟩
    · intro k hk
      obtain rfl : k = 0 := by omega
      exact (edist_le_ediam_of_mem hx hy).trans (hmesh _)
    · simpa [v] using edist_le_ediam_of_mem hx hy
  | @cons i j k hij w ih =>
    obtain ⟨z, hzi, hzj⟩ := hij.2
    obtain ⟨n, v, hvx, hvy, hδ, hsum⟩ := ih hzj hy
    let v' (m : ℕ) : X := m.casesOn x v
    refine ⟨n + 1, v', rfl, hvy, ?_, ?_⟩
    · intro m hm
      cases m with
      | zero =>
        exact (show edist x (v 0) ≤ δ from hvx ▸ (edist_le_ediam_of_mem hx hzi).trans (hmesh i))
      | succ m => exact hδ m (by omega)
    · rw [Finset.sum_range_succ']
      change (∑ m ∈ Finset.range n, edist (v m) (v (m + 1))) + edist x (v 0) ≤
        ediam (U i) + (w.support.map (ediam ∘ U)).sum
      rw [hvx, add_comm]
      exact add_le_add (edist_le_ediam_of_mem hx hzi) hsum

private theorem exists_edist_chain_of_preconnectedSpace [PreconnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] (hμ : μH[1] (univ : Set X) ≠ ∞)
    {δ : ℝ≥0} (hδ : 0 < δ) (x y : X) :
    ∃ (n : ℕ) (v : ℕ → X), v 0 = x ∧ v n = y ∧
      (∀ k < n, edist (v k) (v (k + 1)) ≤ δ) ∧
      (∑ k ∈ Finset.range n, edist (v k) (v (k + 1))) ≤ μH[1] (univ : Set X) + δ := by
  obtain ⟨U, hopen, hcov, hmesh, hsum⟩ := exists_open_cover_ediam_le hμ hδ
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (mem_univ x))
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov (mem_univ y))
  refine (coverGraph_reachable hopen hcov ⟨x, hi⟩ ⟨y, hj⟩).elim_path fun p ↦ ?_
  obtain ⟨n, v, hvx, hvy, hδv, hlen⟩ := exists_chain_of_walk hmesh p.val hi hj
  refine ⟨n, v, hvx, hvy, hδv, hlen.trans ?_⟩
  rw [← List.sum_toFinset (ediam ∘ U) p.property.support_nodup]
  exact (sum_le_tsum _).trans hsum

private theorem exists_step_approximation_of_chain (n : ℕ) (v : ℕ → X) {L δ : ℝ}
    (hδ : 0 ≤ δ) (hmesh : ∀ i < n, dist (v i) (v (i + 1)) ≤ δ)
    (hL : (∑ i ∈ Finset.range n, dist (v i) (v (i + 1))) ≤ L) :
    ∃ c : unitInterval → X, c 0 = v 0 ∧ c 1 = v n ∧
      ∀ s t, dist (c s) (c t) ≤ L * dist s t + δ := by
  let ℓ (i : ℕ) := ∑ j ∈ Finset.range i, dist (v j) (v (j + 1))
  have hnonneg (i : ℕ) : 0 ≤ ℓ i := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  have hstep (i : ℕ) : ℓ (i + 1) = ℓ i + dist (v i) (v (i + 1)) := Finset.sum_range_succ _ _
  have hex (t : unitInterval) : ∃ i, (t : ℝ) * ℓ n ≤ ℓ i :=
    ⟨n, mul_le_of_le_one_left (hnonneg n) t.property.2⟩
  let idx (t : unitInterval) := Nat.find (hex t)
  have hidx (t : unitInterval) : (t : ℝ) * ℓ n ≤ ℓ (idx t) := Nat.find_spec (hex t)
  have hidxn (t : unitInterval) : idx t ≤ n :=
    Nat.find_min' (hex t) (mul_le_of_le_one_left (hnonneg n) t.property.2)
  have hidx_mono : Monotone idx := fun s t hst ↦ by
    have hst' : (s : ℝ) ≤ t := hst
    exact Nat.find_min' (hex s) ((mul_le_mul_of_nonneg_right hst' (hnonneg n)).trans (hidx t))
  have hround (t : unitInterval) : ℓ (idx t) ≤ (t : ℝ) * ℓ n + δ := by
    cases hi : idx t with
    | zero =>
      refine le_trans (show ℓ 0 ≤ 0 by simp [ℓ]) ?_
      exact add_nonneg (mul_nonneg t.property.1 (hnonneg n)) hδ
    | succ k =>
      have hk : k < idx t := by omega
      have hsmall : ℓ k < (t : ℝ) * ℓ n := lt_of_not_ge (Nat.find_min (hex t) hk)
      linarith [hstep k, hmesh k (hk.trans_le (hidxn t))]
  have hdist {i j : ℕ} (hij : i ≤ j) : dist (v i) (v j) ≤ ℓ j - ℓ i :=
    (dist_le_Ico_sum_dist v hij).trans_eq (Finset.sum_Ico_eq_sub _ hij)
  let c (t : unitInterval) := v (idx t)
  have hzero : idx 0 = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (hex 0) (by simp [ℓ]))
  have hone : v (idx 1) = v n := by
    apply dist_le_zero.mp ((hdist (hidxn 1)).trans ?_)
    have h := hidx 1
    simp only [Icc.coe_one, one_mul] at h
    linarith
  refine ⟨c, by simp only [c, hzero], hone, ?_⟩
  have hord {s t : unitInterval} (hst : s ≤ t) : dist (c s) (c t) ≤ L * dist s t + δ := by
    calc
      _ ≤ ℓ (idx t) - ℓ (idx s) := hdist (hidx_mono hst)
      _ ≤ ((t : ℝ) - s) * ℓ n + δ := by
        linarith [hround t, hidx s]
      _ ≤ _ := by
        have hs : (s : ℝ) ≤ t := hst
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs), neg_sub, mul_comm L]
        exact add_le_add (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hs)) le_rfl
  intro s t
  rcases le_total s t with hst | hts
  · exact hord hst
  · simpa only [dist_comm] using hord hts

private theorem exists_short_path_of_compact_preconnectedSpace [CompactSpace X]
    [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    (hμ : μH[1] (univ : Set X) ≠ ∞) (x y : X) :
    ∃ p : Path x y, LipschitzWith (μH[1] (univ : Set X)).toNNReal p := by
  let δ (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  have hδ (n : ℕ) : 0 < δ n := by positivity
  have hδlim : Tendsto (fun n ↦ (δ n : ℝ)) atTop (𝓝 0) := by
    simpa only [δ, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let L : ℝ := (μH[1] (univ : Set X)).toReal
  have hstep (n : ℕ) : ∃ c : unitInterval → X, c 0 = x ∧ c 1 = y ∧
      ∀ s t, dist (c s) (c t) ≤ (L + δ n) * dist s t + δ n := by
    obtain ⟨m, v, h0, h1, hmesh, hlen⟩ :=
      exists_edist_chain_of_preconnectedSpace hμ (hδ n) x y
    have hmesh' (i : ℕ) (hi : i < m) : dist (v i) (v (i + 1)) ≤ δ n := by
      simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg, ENNReal.coe_toReal] using
        ENNReal.toReal_mono ENNReal.coe_ne_top (hmesh i hi)
    have hlen' : (∑ i ∈ Finset.range m, dist (v i) (v (i + 1))) ≤ L + δ n := by
      have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hμ, ENNReal.coe_ne_top⟩) hlen
      rw [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _),
        ENNReal.toReal_add hμ ENNReal.coe_ne_top, ENNReal.coe_toReal] at he
      simpa only [← dist_edist, L] using he
    obtain ⟨c, hc₀, hc₁, hc⟩ :=
      exists_step_approximation_of_chain m v (δ n).property hmesh' hlen'
    exact ⟨c, hc₀.trans h0, hc₁.trans h1, hc⟩
  choose c h0 h1 hc using hstep
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let f := (U.map c).lim
  have hf : Tendsto c (U : Filter ℕ) (𝓝 f) := (U.map c).le_nhds_lim
  have hlim (t : unitInterval) : Tendsto (fun n ↦ c n t) (U : Filter ℕ) (𝓝 (f t)) :=
    (continuous_apply t).continuousAt.tendsto.comp hf
  have hf0 : f 0 = x := tendsto_nhds_unique (hlim 0) (by simpa only [h0] using tendsto_const_nhds)
  have hf1 : f 1 = y := tendsto_nhds_unique (hlim 1) (by simpa only [h1] using tendsto_const_nhds)
  have hLip : LipschitzWith (μH[1] (univ : Set X)).toNNReal f := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun s t ↦ ?_
    have hδ' := hδlim.mono_left hU
    have hLim : Tendsto (fun n ↦ (L + δ n) * dist s t + δ n)
        (U : Filter ℕ) (𝓝 (L * dist s t)) := by
      simpa only [add_zero] using ((tendsto_const_nhds.add hδ').mul_const (dist s t)).add hδ'
    exact le_of_tendsto_of_tendsto' ((hlim s).dist (hlim t)) hLim fun n ↦ hc n s t
  exact ⟨⟨⟨f, hLip.continuous⟩, hf0, hf1⟩, hLip⟩

/-- Any two points in a compact preconnected set of finite one-dimensional Hausdorff measure
can be joined inside the set by a path with Lipschitz constant at most that measure. -/
theorem _root_.IsCompact.exists_lipschitz_path_of_finite_hausdorffMeasure [MeasurableSpace X]
    [BorelSpace X] {K : Set X} (hK : IsCompact K) (hconn : IsPreconnected K)
    (hμ : μH[1] K ≠ ∞) {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    ∃ p : Path x y, range p ⊆ K ∧ LipschitzWith (μH[1] K).toNNReal p := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hconn
  have hiso : Isometry ((↑) : K → X) := isometry_subtypeVal
  have hvol : μH[1] (univ : Set K) = μH[1] K := by
    rw [← hiso.hausdorffMeasure_image (Or.inl zero_le_one), image_univ, Subtype.range_coe_subtype]
    rfl
  obtain ⟨p, hp⟩ := exists_short_path_of_compact_preconnectedSpace (hvol ▸ hμ)
    (⟨x, hx⟩ : K) (⟨y, hy⟩ : K)
  refine ⟨p.map continuous_subtypeVal, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact (p t).property
  · have h := hiso.lipschitzWith.comp hp
    rwa [one_mul, hvol] at h

end TauCeti
