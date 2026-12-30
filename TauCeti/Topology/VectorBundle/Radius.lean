/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Topology.VectorBundle.FiberNorm
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.VectorBundle.FiberNorm.ZeroSection
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Small fibre discs near the zero section

An open neighbourhood of the zero section in a continuous real Riemannian vector bundle
contains discs of a fixed positive radius over a neighbourhood of each base point. The
radius is measured in the fibre metric, rather than in a chosen trivialization. This local
uniformity permits continuous or smooth selection of a radius on the whole base, even when
the bundle is nontrivial and the base is noncompact. Over a compact subset of the base, a single
positive radius works at every point. For finite-dimensional fibres this also holds for continuous
fibre norms that do not come from inner products.

All small-radius results reduce to a bound of the fibre coordinates of a bundle chart by the
length of the vector, which makes sense for any lengths of fibre vectors, such as the operator norm
on covectors or a family of seminorms. For Riemannian bundles this bound is Sébastien Gouëzel's
`eventually_norm_trivializationAt_lt`. For a family of seminorms which is a continuous fibre norm
(`TauCeti.IsContinuousFiberNorm`) it is
`TauCeti.IsContinuousFiberNorm.exists_eventually_norm_snd_le`. Neither needs finite-dimensionality.
Fibre norms that are only continuous on the total space (`TauCeti.ContinuousFiberNorm`) form a
continuous fibre norm when the model fibre is finite-dimensional. A radius valid near each point of
a compact set is then uniform over the compact set
(`IsCompact.exists_pos_forall_le_of_eventually`).
The prescribed-radius result uses compact closed discs in finite-dimensional fibres over
a locally compact Hausdorff base.

Reference: J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 6.24,
the shrinking step in the tubular neighbourhood theorem.

## Main results

* `IsOpen.exists_pos_forall_norm_le_subset_bundle`: fibre discs of one positive radius over a
  neighbourhood of a base point.
* `IsOpen.exists_pos_forall_norm_le_subset_bundle_of_continuousFiberNorm`: fibre discs of one
  positive radius over a neighbourhood of a base point, for a continuous fibre norm on a bundle
  with finite-dimensional model fibre.
* `IsOpen.eventually_forall_norm_le_subset_bundle`: a prescribed closed fibre disc stays in
  an open set as its base point varies nearby.
* `IsCompact.exists_pos_forall_le_of_eventually`: a property of fibre vectors holding up to a
  positive length near each point of a compact set holds up to one positive length on all of it.
* `TauCeti.IsContinuousFiberNorm.exists_pos_eventually_forall_le_mem`,
  `TauCeti.IsContinuousFiberNorm.exists_pos_forall_le_mem_of_isCompact`: for a family of seminorms
  which is a continuous fibre norm, a neighbourhood of the zero section contains all vectors of
  length at most some `r > 0`, near a base point and over a compact set of base points.
* `IsCompact.exists_pos_forall_norm_le_subset_bundle`: fibre discs of one positive radius over a
  compact subset of the base.
* `IsCompact.exists_pos_forall_norm_le_subset_bundle_of_continuousFiberNorm`: the same for a
  continuous fibre norm.
* `IsOpen.exists_pos_forall_le_subset_bundle_of_eventually_le`,
  `IsCompact.exists_pos_forall_le_subset_bundle_of_eventually_le`: the same for any nonnegative
  lengths of fibre vectors for which the trivialization at each point is bounded near that point.
-/

public section

open Bundle Filter Set Topology

variable {B : Type*} [TopologicalSpace B]

/-- Let `ℓ` measure the lengths of fibre vectors, for instance by norms or seminorms. A property of
fibre vectors that holds up to a positive length locally on the base holds up to one positive length
over a compact set. -/
theorem IsCompact.exists_pos_forall_le_of_eventually {W : B → Type*} {ℓ : ∀ b, W b → ℝ}
    {K : Set B} (hK : IsCompact K) {P : ∀ b, W b → Prop}
    (h : ∀ b ∈ K, ∃ r > 0, ∀ᶠ y in 𝓝 b, ∀ v : W y, ℓ y v ≤ r → P y v) :
    ∃ r > 0, ∀ b ∈ K, ∀ v : W b, ℓ b v ≤ r → P b v := by
  obtain ⟨⟨r, hr⟩, hK'⟩ := hK.exists_forall_of_forall_exists_eventually (α := Ioi (0 : ℝ))
    (r := (· ≥ ·)) (p := fun r y ↦ ∀ v : W y, ℓ y v ≤ (r : ℝ) → P y v)
    (fun _ _ hab _ hy v hv ↦ hy v (hv.trans hab)) fun b hb ↦ by
      obtain ⟨r, hr, hev⟩ := h b hb
      exact ⟨⟨r, hr⟩, nhdsWithin_le_nhds hev⟩
  exact ⟨r, hr, hK'⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section Length

variable {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V]

/-- Let `ℓ` be nonnegative lengths of the fibre vectors of a vector bundle, for instance norms or
seminorms, for which the trivialization at `b` is bounded near `b`. Then an open set containing the
zero vector at `b` contains all fibre vectors of sufficiently small length, with one positive bound
valid throughout a neighbourhood of `b`. -/
theorem IsOpen.exists_pos_forall_le_subset_bundle_of_eventually_le {U : Set (TotalSpace F V)}
    (hU : IsOpen U) {b : B} {ℓ : ∀ b, V b → ℝ} (hℓ : ∀ b v, 0 ≤ ℓ b v)
    (hloc : ∃ C, ∀ᶠ y in 𝓝 b, ∀ w : V y,
      ‖(trivializationAt F V b).continuousLinearMapAt ℝ y w‖ ≤ C * ℓ y w)
    (hzero : zeroSection F V b ∈ U) :
    ∃ r > 0, ∀ᶠ y in 𝓝 b, ∀ v : V y, ℓ y v ≤ r → (⟨y, v⟩ : TotalSpace F V) ∈ U := by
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
      ‖e.continuousLinearMapAt ℝ y v‖ ≤ C * ℓ y v := hybound v
      _ ≤ |C| * (δ / (|C| + 1)) :=
        mul_le_mul (le_abs_self C) hv (hℓ y v) (abs_nonneg C)
      _ < δ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        linarith
  have himage : e ⟨y, v⟩ ∈ e '' (e.source ∩ U) := by
    rw [e.apply_eq_prod_continuousLinearEquivAt ℝ y hybase v]
    exact hAD ⟨hy, hδD (mem_ball_zero_iff.mpr hcoord)⟩
  obtain ⟨p, ⟨hpsource, hpU⟩, hp⟩ := himage
  exact e.injOn hpsource (e.mem_source.mpr hybase) hp ▸ hpU

/-- Let `ℓ` be nonnegative lengths of the fibre vectors of a vector bundle for which the
trivialization at each point of a compact set `K` of the base is bounded near that point. Then an
open neighbourhood of the zero section contains all fibre vectors of length at most `r`, for one
positive `r` valid at every point of `K`. -/
theorem IsCompact.exists_pos_forall_le_subset_bundle_of_eventually_le {K : Set B}
    (hK : IsCompact K) {ℓ : ∀ b, V b → ℝ} (hℓ : ∀ b v, 0 ≤ ℓ b v)
    (hloc : ∀ b ∈ K, ∃ C, ∀ᶠ y in 𝓝 b, ∀ w : V y,
      ‖(trivializationAt F V b).continuousLinearMapAt ℝ y w‖ ≤ C * ℓ y w)
    {U : Set (TotalSpace F V)} (hU : IsOpen U) (hzero : ∀ b ∈ K, zeroSection F V b ∈ U) :
    ∃ r > 0, ∀ b ∈ K, ∀ v : V b, ℓ b v ≤ r → (⟨b, v⟩ : TotalSpace F V) ∈ U :=
  hK.exists_pos_forall_le_of_eventually fun b hb ↦
    hU.exists_pos_forall_le_subset_bundle_of_eventually_le hℓ (hloc b hb) (hzero b hb)

namespace TauCeti.IsContinuousFiberNorm

variable {ν : ∀ b, Seminorm ℝ (V b)} (hν : IsContinuousFiberNorm F V ν)
include hν

/-- For a continuous fibre norm, whose model fibre may be infinite-dimensional, a neighbourhood of
the zero vector over `b` contains all vectors of length at most some `r > 0` over the base points
near `b`. -/
theorem exists_pos_eventually_forall_le_mem {U : Set (TotalSpace F V)} {b : B}
    (hU : U ∈ 𝓝 (zeroSection F V b)) :
    ∃ r > 0, ∀ᶠ y in 𝓝 b, ∀ v : V y, ν y v ≤ r → (⟨y, v⟩ : TotalSpace F V) ∈ U := by
  have hb : b ∈ (trivializationAt F V b).baseSet := mem_baseSet_trivializationAt F V b
  obtain ⟨C, -, hC⟩ := hν.exists_eventually_norm_snd_le (trivializationAt F V b) hb
  obtain ⟨r, hr, h⟩ := isOpen_interior.exists_pos_forall_le_subset_bundle_of_eventually_le
    (fun y v ↦ apply_nonneg (ν y) v) ⟨C, by
      filter_upwards [hC, (trivializationAt F V b).open_baseSet.mem_nhds hb] with y hy hyb v
      rw [(trivializationAt F V b).continuousLinearMapAt_apply_of_mem ℝ hyb]
      exact hy v⟩ (mem_interior_iff_mem_nhds.2 hU)
  exact ⟨r, hr, h.mono fun y hy v hv ↦ interior_subset (hy v hv)⟩

/-- For a continuous fibre norm and a compact set `K` of base points, a neighbourhood of the zero
section over `K` contains all vectors over `K` of length at most some `r > 0`. -/
theorem exists_pos_forall_le_mem_of_isCompact {U : Set (TotalSpace F V)} {K : Set B}
    (hK : IsCompact K) (hU : ∀ b ∈ K, U ∈ 𝓝 (zeroSection F V b)) :
    ∃ r > 0, ∀ b ∈ K, ∀ v : V b, ν b v ≤ r → (⟨b, v⟩ : TotalSpace F V) ∈ U :=
  hK.exists_pos_forall_le_of_eventually fun b hb ↦
    hν.exists_pos_eventually_forall_le_mem (hU b hb)

end TauCeti.IsContinuousFiberNorm

end Length

variable {V : B → Type*} [∀ b, NormedAddCommGroup (V b)]

section General

variable [∀ b, NormedSpace ℝ (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V]

/-- Near each point of the base, a neighbourhood of the zero section of a vector bundle with
finite-dimensional model fibre and continuous fibre norm contains all fibre vectors of sufficiently
small norm, with one positive bound valid throughout that neighbourhood. The fibre norms need not
come from inner products, and no compactness is required. -/
theorem IsOpen.exists_pos_forall_norm_le_subset_bundle_of_continuousFiberNorm
    [TauCeti.ContinuousFiberNorm F V] [FiniteDimensional ℝ F] {U : Set (TotalSpace F V)}
    (hU : IsOpen U) {b : B} (hzero : zeroSection F V b ∈ U) :
    ∃ r > 0, ∀ᶠ y in 𝓝 b, ∀ v : V y, ‖v‖ ≤ r → (⟨y, v⟩ : TotalSpace F V) ∈ U :=
  (TauCeti.ContinuousFiberNorm.isContinuousFiberNorm_norm F V).exists_pos_eventually_forall_le_mem
    (hU.mem_nhds hzero)

/-- Over a compact set `K` of the base, an open neighbourhood of the zero section of a vector bundle
with finite-dimensional model fibre and continuous fibre norm contains all fibre vectors of norm at
most `r`, for one positive `r` valid at every point of `K`. The fibre norms need not come from inner
products. -/
theorem IsCompact.exists_pos_forall_norm_le_subset_bundle_of_continuousFiberNorm
    [TauCeti.ContinuousFiberNorm F V] [FiniteDimensional ℝ F] {K : Set B} (hK : IsCompact K)
    {U : Set (TotalSpace F V)} (hU : IsOpen U) (hzero : ∀ b ∈ K, zeroSection F V b ∈ U) :
    ∃ r > 0, ∀ b ∈ K, ∀ v : V b, ‖v‖ ≤ r → (⟨b, v⟩ : TotalSpace F V) ∈ U :=
  (TauCeti.ContinuousFiberNorm.isContinuousFiberNorm_norm F V).exists_pos_forall_le_mem_of_isCompact
    hK fun b hb ↦ hU.mem_nhds (hzero b hb)

end General

variable [∀ b, InnerProductSpace ℝ (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [IsContinuousRiemannianBundle F V]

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
  hU.exists_pos_forall_le_subset_bundle_of_eventually_le (fun _ _ ↦ norm_nonneg _)
    (TauCeti.exists_eventually_norm_continuousLinearMapAt_le F V b) hzero

end IsOpen

namespace IsCompact

/-- Over a compact set `K` of the base, an open neighbourhood of the zero section contains all
fibre vectors of norm at most `r`, for one positive `r` valid at every point of `K`. -/
theorem exists_pos_forall_norm_le_subset_bundle {K : Set B} (hK : IsCompact K)
    {U : Set (TotalSpace F V)} (hU : IsOpen U) (hzero : ∀ b ∈ K, zeroSection F V b ∈ U) :
    ∃ r > 0, ∀ b ∈ K, ∀ v : V b, ‖v‖ ≤ r → (⟨b, v⟩ : TotalSpace F V) ∈ U :=
  hK.exists_pos_forall_le_subset_bundle_of_eventually_le (fun _ _ ↦ norm_nonneg _)
    (fun b _ ↦ TauCeti.exists_eventually_norm_continuousLinearMapAt_le F V b) hU hzero

end IsCompact
