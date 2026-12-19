/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.Alexandrov.HyperbolicFourPoint
public import TauCeti.Topology.MetricSpace.Alexandrov.HyperbolicPacking.Basic
public import TauCeti.Topology.MetricSpace.GromovHausdorff.Correspondence

/-!
# Hyperbolic four-point comparison in metric limits

Correspondences with distortion tending to zero preserve hyperbolic four-point comparison and
uniform bounds for angular packing. In particular, both pass to Gromov–Hausdorff limits of
compact metric spaces.
-/

public section

open Filter GromovHausdorff Set
open scoped Topology

namespace TauCeti

private theorem exists_approximation_maps_of_tendsto_distortion
    {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {Y : Type*} [MetricSpace Y] {C : ∀ i, Set (X i × Y)}
    (hC : ∀ i, IsCorrespondence (C i)) (hD : Tendsto (fun i ↦ distortion (C i)) l (𝓝 0)) :
    ∃ f : ∀ i, Y → X i, ∀ a b, Tendsto (fun i ↦ dist (f i a) (f i b)) l (𝓝 (dist a b)) := by
  choose f hf using fun i y ↦ (isCorrespondence_iff.mp (hC i)).2 y
  refine ⟨f, fun a b ↦ ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hD.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)] with i hi
  rw [Real.dist_eq]
  exact abs_dist_sub_dist_lt_of_distortion_lt (hf i a) (hf i b) hi

private theorem exists_tendsto_distortion_of_tendsto_ghDist
    {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (h : Tendsto (fun i ↦ ghDist (X i) Y) l (𝓝 0)) :
    ∃ C : ∀ i, Set (X i × Y), (∀ i, IsCorrespondence (C i)) ∧
      Tendsto (fun i ↦ distortion (C i)) l (𝓝 0) := by
  choose C hC hdist using fun i ↦
    exists_isCorrespondence_and_distortion_le_ofReal_two_mul_ghDist (X i) Y
  refine ⟨C, hC, ?_⟩
  have hupper : Tendsto (fun i ↦ ENNReal.ofReal (2 * ghDist (X i) Y)) l (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (h.const_mul 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ bot_le) hdist

/-- Hyperbolic four-point comparison passes across a family of correspondences whose
distortions tend to zero. No compactness or geodesic hypothesis is required. -/
theorem HasHyperbolicFourPointComparison.of_tendsto_distortion
    {ι : Type*} {l : Filter ι} [l.NeBot] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {Y : Type*} [MetricSpace Y] {C : ∀ i, Set (X i × Y)}
    (hX : ∀ᶠ i in l, HasHyperbolicFourPointComparison (X i))
    (hC : ∀ i, IsCorrespondence (C i))
    (hD : Tendsto (fun i ↦ distortion (C i)) l (𝓝 0)) : HasHyperbolicFourPointComparison Y := by
  obtain ⟨f, hf⟩ := exists_approximation_maps_of_tendsto_distortion hC hD
  apply HasHyperbolicFourPointComparison.of_angle_sum_le
  intro q hq
  exact angle_sum_le_of_tendsto_dist (f := fun i a ↦ f i (q a)) hX hq
    (fun a b ↦ hf (q a) (q b))

/-- The Gromov–Hausdorff limit of compact metric spaces satisfying hyperbolic four-point
comparison eventually also satisfies that comparison. -/
theorem HasHyperbolicFourPointComparison.of_tendsto_ghDist
    {ι : Type*} {l : Filter ι} [l.NeBot] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (hX : ∀ᶠ i in l, HasHyperbolicFourPointComparison (X i))
    (h : Tendsto (fun i ↦ ghDist (X i) Y) l (𝓝 0)) : HasHyperbolicFourPointComparison Y := by
  obtain ⟨C, hC, hD⟩ := exists_tendsto_distortion_of_tendsto_ghDist h
  exact of_tendsto_distortion hX hC hD

/-- Uniform angular packing at a strict threshold passes across correspondences with distortion
tending to zero. -/
theorem HyperbolicAnglePackingBound.of_tendsto_distortion
    {ι : Type*} {l : Filter ι} [l.NeBot] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {Y : Type*} [MetricSpace Y] {α : ℝ} {N : ℕ} {C : ∀ i, Set (X i × Y)}
    (hX : ∀ᶠ i in l, HyperbolicAnglePackingBound (X i) α N)
    (hC : ∀ i, IsCorrespondence (C i)) (hD : Tendsto (fun i ↦ distortion (C i)) l (𝓝 0)) :
    HyperbolicAnglePackingBound Y α N := by
  obtain ⟨f, hf⟩ := exists_approximation_maps_of_tendsto_distortion hC hD
  apply HyperbolicAnglePackingBound.of_card_fin_le
  intro k p q hq hangle
  have hne (a : Fin k) : ∀ᶠ i in l, f i (q a) ≠ f i p := by
    filter_upwards [(hf (q a) p).eventually_const_lt (dist_pos.mpr (hq a))] with i hi heq
    simp only [heq, dist_self, lt_self_iff_false] at hi
  have hsep (a b : Fin k) : ∀ᶠ i in l, a ≠ b →
      α < hyperbolicComparisonAngle (dist (f i p) (f i (q a))) (dist (f i p) (f i (q b)))
        (dist (f i (q a)) (f i (q b))) := by
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h ↦ (h hab).elim
    · have hne' (u : Fin k) := dist_ne_zero.mpr (hq u).symm
      have ht := tendsto_hyperbolicComparisonAngle (hf p (q a)) (hf p (q b))
        (hf (q a) (q b)) (hne' a) (hne' b)
      exact (ht.eventually_const_lt (hangle a b hab)).mono fun _ hi _ ↦ hi
  have hall := Filter.eventually_all.mpr (fun a ↦ Filter.eventually_all.mpr (hsep a))
  obtain ⟨i, hi, hni, hsi⟩ := (hX.and ((Filter.eventually_all.mpr hne).and hall)).exists
  exact hi.card_fin_le hni hsi

/-- Uniform angular packing bounds with a strict separation threshold pass to compact
Gromov–Hausdorff limits. -/
theorem HyperbolicAnglePackingBound.of_tendsto_ghDist
    {ι : Type*} {l : Filter ι} [l.NeBot] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {α : ℝ} {N : ℕ}
    (hX : ∀ᶠ i in l, HyperbolicAnglePackingBound (X i) α N)
    (h : Tendsto (fun i ↦ ghDist (X i) Y) l (𝓝 0)) : HyperbolicAnglePackingBound Y α N := by
  obtain ⟨C, hC, hD⟩ := exists_tendsto_distortion_of_tendsto_ghDist h
  exact of_tendsto_distortion hX hC hD

end TauCeti
