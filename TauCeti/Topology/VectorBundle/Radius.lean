/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Small fibre discs near the zero section

An open neighbourhood of the zero section in a continuous real Riemannian vector bundle
contains discs of a fixed positive radius over a neighbourhood of each base point. The
radius is measured in the fibre metric, rather than in a chosen trivialization. This local
uniformity permits continuous or smooth selection of a radius on the whole base, even when
the bundle is nontrivial and the base is noncompact. Over a compact subset of the base, a single
positive radius works at every point.

The small-radius results use Sébastien Gouëzel's `eventually_norm_trivializationAt_lt` to
compare the fibre norm with coordinates in a bundle chart, without finite-dimensionality.
They hold more generally for any norms on the fibres for which the trivialization at each point is
bounded near that point, such as the operator norm on covectors.
The prescribed-radius result uses compact closed discs in finite-dimensional fibres over
a locally compact Hausdorff base.

Reference: J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 6.24,
the shrinking step in the tubular neighbourhood theorem.

## Main results

* `IsOpen.exists_pos_forall_norm_le_subset_bundle`: fibre discs of one positive radius over a
  neighbourhood of a base point.
* `IsOpen.eventually_forall_norm_le_subset_bundle`: a prescribed closed fibre disc stays in
  an open set as its base point varies nearby.
* `IsCompact.exists_pos_forall_norm_le_subset_bundle`: fibre discs of one positive radius over a
  compact subset of the base.
* `IsOpen.exists_pos_forall_norm_le_subset_bundle_of_eventually_le`,
  `IsCompact.exists_pos_forall_norm_le_subset_bundle_of_eventually_le`: the same for fibre norms
  which are not induced by a Riemannian metric.
-/

public section

open Bundle Filter Set Topology

variable {B F : Type*} [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [∀ b, NormedAddCommGroup (V b)]

section General

variable [∀ b, NormedSpace ℝ (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V]

/-- Let the fibres of a vector bundle carry norms for which the trivialization at `b` is bounded
near `b`. Then an open set containing the zero vector at `b` contains all fibre vectors of
sufficiently small norm, with one positive bound valid throughout a neighbourhood of `b`. -/
theorem IsOpen.exists_pos_forall_norm_le_subset_bundle_of_eventually_le {U : Set (TotalSpace F V)}
    (hU : IsOpen U) {b : B} (hloc : ∃ C, ∀ᶠ y in 𝓝 b, ∀ w : V y,
      ‖(trivializationAt F V b).continuousLinearMapAt ℝ y w‖ ≤ C * ‖w‖)
    (hzero : zeroSection F V b ∈ U) :
    ∃ r > 0, ∀ᶠ y in 𝓝 b, ∀ v : V y, ‖v‖ ≤ r → (⟨y, v⟩ : TotalSpace F V) ∈ U := by
  let e := trivializationAt F V b
  have hb : b ∈ e.baseSet := mem_baseSet_trivializationAt F V b
  have hchart : IsOpen (e '' (e.source ∩ U)) :=
    e.toOpenPartialHomeomorph.isOpen_image_source_inter hU
  have hzerochart : (b, (0 : F)) ∈ e '' (e.source ∩ U) := by
    rw [← e.zeroSection ℝ hb]
    exact mem_image_of_mem e ⟨e.mem_source.mpr hb, hzero⟩
  obtain ⟨A, hA, D, hD, hAD⟩ := mem_nhds_prod_iff.mp (hchart.mem_nhds hzerochart)
  obtain ⟨δ, hδ, hδD⟩ := Metric.mem_nhds_iff.mp hD
  obtain ⟨C, hbound⟩ := hloc
  refine ⟨δ / (|C| + 1), by positivity, ?_⟩
  filter_upwards [hA, e.open_baseSet.mem_nhds hb, hbound] with y hy hybase hybound
  intro v hv
  have hcoord : ‖(e ⟨y, v⟩).2‖ < δ := by
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hybase]
    calc
      ‖e.continuousLinearMapAt ℝ y v‖ ≤ C * ‖v‖ := hybound v
      _ ≤ |C| * (δ / (|C| + 1)) := by gcongr; exact le_abs_self C
      _ < δ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        linarith
  have himage : e ⟨y, v⟩ ∈ e '' (e.source ∩ U) := by
    rw [e.apply_eq_prod_continuousLinearEquivAt ℝ y hybase v]
    exact hAD ⟨hy, hδD (mem_ball_zero_iff.mpr hcoord)⟩
  obtain ⟨p, ⟨hpsource, hpU⟩, hp⟩ := himage
  exact e.injOn hpsource (e.mem_source.mpr hybase) hp ▸ hpU

/-- Let the fibres of a vector bundle carry norms for which the trivialization at each point of a
compact set `K` of the base is bounded near that point. Then an open neighbourhood of the zero
section contains all fibre vectors of norm at most `r`, for one positive `r` valid at every point of
`K`. -/
theorem IsCompact.exists_pos_forall_norm_le_subset_bundle_of_eventually_le {K : Set B}
    (hK : IsCompact K) (hloc : ∀ b ∈ K, ∃ C, ∀ᶠ y in 𝓝 b, ∀ w : V y,
      ‖(trivializationAt F V b).continuousLinearMapAt ℝ y w‖ ≤ C * ‖w‖)
    {U : Set (TotalSpace F V)} (hU : IsOpen U) (hzero : ∀ b ∈ K, zeroSection F V b ∈ U) :
    ∃ r > 0, ∀ b ∈ K, ∀ v : V b, ‖v‖ ≤ r → (⟨b, v⟩ : TotalSpace F V) ∈ U := by
  choose! r hr hdisc using fun b (hb : b ∈ K) ↦
    hU.exists_pos_forall_norm_le_subset_bundle_of_eventually_le (hloc b hb) (hzero b hb)
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover _ hdisc
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact ⟨1, one_pos, fun b hb ↦ by simpa using hKt hb⟩
  refine ⟨t.inf' ht r, (Finset.lt_inf'_iff ht).2 fun b hb ↦ hr b (htK b hb), ?_⟩
  intro b hb v hv
  obtain ⟨c, hct, hbc⟩ := mem_iUnion₂.1 (hKt hb)
  exact hbc v (hv.trans (Finset.inf'_le r hct))

end General

variable [∀ b, InnerProductSpace ℝ (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [IsContinuousRiemannianBundle F V]

variable (F V) in
/-- In a continuous Riemannian bundle the trivialization at `b` is bounded near `b`, in the form
used by `IsOpen.exists_pos_forall_norm_le_subset_bundle_of_eventually_le`. -/
private theorem exists_eventually_norm_continuousLinearMapAt_le (b : B) :
    ∃ C, ∀ᶠ y in 𝓝 b, ∀ w : V y,
      ‖(trivializationAt F V b).continuousLinearMapAt ℝ y w‖ ≤ C * ‖w‖ :=
  (eventually_norm_trivializationAt_lt F V b).imp fun _ h ↦
    h.2.mono fun _ hy ↦ ContinuousLinearMap.le_of_opNorm_le _ hy.le

namespace IsOpen

/-- If an open set contains the closed fibre disc of radius `r` at `b`, it contains the closed
discs of the same radius over a neighbourhood of `b`. -/
theorem eventually_forall_norm_le_subset_bundle [T2Space B] [LocallyCompactSpace B]
    [FiniteDimensional ℝ F] {U : Set (TotalSpace F V)} (hU : IsOpen U) {b : B} {r : ℝ}
    (hb : ∀ v : V b, ‖v‖ ≤ r → (⟨b, v⟩ : TotalSpace F V) ∈ U) :
    ∀ᶠ y in 𝓝 b, ∀ v : V y, ‖v‖ ≤ r → (⟨y, v⟩ : TotalSpace F V) ∈ U := by
  obtain ⟨K, hK, hKb⟩ := exists_compact_mem_nhds b
  let D : Set (TotalSpace F V) := {z | z.proj ∈ K ∧ ‖z.snd‖ ≤ r}
  have hD : IsCompact D := hK.norm_le_bundle r
  have hbad : IsClosed (TotalSpace.proj '' (D ∩ Uᶜ)) :=
    ((hD.inter_right hU.isClosed_compl).image (FiberBundle.continuous_proj F V)).isClosed
  have hgood : b ∈ (TotalSpace.proj '' (D ∩ Uᶜ))ᶜ := by
    rintro ⟨⟨y, v⟩, ⟨⟨_, hv⟩, hnot⟩, rfl⟩
    exact hnot (hb v hv)
  filter_upwards [hKb, hbad.isOpen_compl.mem_nhds hgood] with y hy hyo v hv
  by_contra hnot
  exact hyo ⟨⟨y, v⟩, ⟨⟨hy, hv⟩, hnot⟩, rfl⟩

/-- Near each point of the base, a neighbourhood of the zero section contains all fibre
vectors of sufficiently small norm, with one positive bound valid throughout that neighbourhood.
No compactness or finite-dimensionality is required. -/
theorem exists_pos_forall_norm_le_subset_bundle {U : Set (TotalSpace F V)} (hU : IsOpen U)
    {b : B} (hzero : zeroSection F V b ∈ U) :
    ∃ r > 0, ∀ᶠ y in 𝓝 b, ∀ v : V y, ‖v‖ ≤ r → (⟨y, v⟩ : TotalSpace F V) ∈ U :=
  hU.exists_pos_forall_norm_le_subset_bundle_of_eventually_le
    (exists_eventually_norm_continuousLinearMapAt_le F V b) hzero

end IsOpen

namespace IsCompact

/-- Over a compact set `K` of the base, an open neighbourhood of the zero section contains all
fibre vectors of norm at most `r`, for one positive `r` valid at every point of `K`. -/
theorem exists_pos_forall_norm_le_subset_bundle {K : Set B} (hK : IsCompact K)
    {U : Set (TotalSpace F V)} (hU : IsOpen U) (hzero : ∀ b ∈ K, zeroSection F V b ∈ U) :
    ∃ r > 0, ∀ b ∈ K, ∀ v : V b, ‖v‖ ≤ r → (⟨b, v⟩ : TotalSpace F V) ∈ U :=
  hK.exists_pos_forall_norm_le_subset_bundle_of_eventually_le
    (fun b _ ↦ exists_eventually_norm_continuousLinearMapAt_le F V b) hU hzero

end IsCompact
