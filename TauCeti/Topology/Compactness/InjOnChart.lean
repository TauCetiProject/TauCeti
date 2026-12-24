/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Charts from maps injective on a compact neighbourhood

Let `Ξ : L → Y` be a map into a metric space that is continuous and injective on a compact
neighbourhood `N` of a point `w`, with values in a set `S ⊆ Y` there, and let `S'` be a set whose
closure contains `S`. Suppose that the points `y` of `S'` near `Ξ w` are hit, `Ξ (Λ y) = y`, by
points `Λ y` that converge to `w` as `y` tends to `Ξ w` in `S'`. Then `Ξ` restricts to a
homeomorphism from an open neighbourhood of `w` inside `N` onto `S ∩ B(Ξ w, δ)` for some `δ > 0`
(`TauCeti.exists_homeomorph_inter_ball_of_injOn`). When `0` is in the closure of `S'`, the points
`Λ y` approximate `w` as `y` tends to `0` in `S'`, and `S ∩ B(0, δ)` is a model set `T δ`, then
`Ξ w = 0` and the chart lands in `T δ` (`TauCeti.exists_homeomorph_of_injOn_of_inter_ball_eq`).

Compactness of `N` turns the continuous injection into an embedding of `N`, which keeps the points
of `N` with values near `Ξ w` in the interior of `N`. The image of `N` is closed and contains the
points of `S'` near `Ξ w`, so it contains the points of `S` near `Ξ w` too, which are limits of
those. The half-ball `[0, δ) × B(0, δ)` and the corner balls `[0, δ)^ι × B(0, δ)` of
`TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall` and
`TauCeti.Geometry.Manifold.Corners.CornerBall` are the cases where `S` is a closed half-space or
orthant and `S'` its interior.
-/

public section

open Function Set Topology Filter Metric

namespace TauCeti

variable {L Y : Type*} [TopologicalSpace L] [MetricSpace Y]

/-- **A chart onto `S ∩ B(Ξ w, δ)` from a map injective on a compact neighbourhood.** Let `Ξ` be
continuous and injective on a compact neighbourhood `N` of `w`, with values in `S` on `N`, and let
`S ⊆ closure S'`. If the points `y ∈ S'` near `Ξ w` are values `Ξ (Λ y) = y`, where `Λ y` tends to
`w` as `y` tends to `Ξ w` in `S'`, then `Ξ` maps an open neighbourhood of `w` inside `N`
homeomorphically onto `S ∩ B(Ξ w, δ)` for some `δ > 0`. -/
theorem exists_homeomorph_inter_ball_of_injOn {S S' : Set Y} (hS : S ⊆ closure S') {Ξ : L → Y}
    {w : L} {N : Set L} (hNw : N ∈ 𝓝 w) (hNc : IsCompact N) (hcont : ContinuousOn Ξ N)
    (hinj : InjOn Ξ N) (hmem : ∀ ρ ∈ N, Ξ ρ ∈ S) {Λ : Y → L}
    (hΛ : Tendsto Λ (𝓝[S'] (Ξ w)) (𝓝 w)) (hΞΛ : ∀ᶠ y in 𝓝[S'] (Ξ w), Ξ (Λ y) = y) :
    ∃ (O : Set L) (δ : ℝ) (χ : O ≃ₜ (S ∩ ball (Ξ w) δ : Set Y)),
      IsOpen O ∧ w ∈ O ∧ O ⊆ N ∧ 0 < δ ∧ ∀ ρ, (χ ρ : Y) = Ξ ρ := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 hNc
  have hwN : w ∈ N := mem_of_mem_nhds hNw
  have hemb : IsEmbedding (N.domRestrict Ξ) :=
    (hcont.domRestrict.isClosedEmbedding hinj.injective).isEmbedding
  -- The points of `S'` near `Ξ w` are hit from the interior of `N`.
  obtain ⟨η, hη, hηN⟩ : ∃ η > 0, ∀ y ∈ S', dist y (Ξ w) < η → Λ y ∈ interior N ∧ Ξ (Λ y) = y := by
    have := (hΛ.eventually (interior_mem_nhds.2 hNw)).and hΞΛ
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 this)
    exact ⟨η, hη, fun y hy hyη ↦ h hyη hy⟩
  -- So are those of `S` near `Ξ w`, limits of those of `S'`, since the image of `N` is closed.
  have hfill (y : Y) (hy : y ∈ S) (hyη : dist y (Ξ w) < η) : y ∈ Ξ '' N := by
    refine closure_minimal (fun y' hy' ↦ ?_) (hNc.image_of_continuousOn hcont).isClosed
      (isOpen_ball.inter_closure ⟨mem_ball.2 hyη, hS hy⟩)
    exact ⟨_, interior_subset (hηN y' hy'.2 (mem_ball.1 hy'.1)).1,
      (hηN y' hy'.2 (mem_ball.1 hy'.1)).2⟩
  -- The points of `N` with values near `Ξ w` lie in the interior of `N`, as `Ξ` embeds `N`.
  obtain ⟨η₂, hη₂, hη₂N⟩ : ∃ η₂ > 0, ∀ ρ ∈ N, dist (Ξ ρ) (Ξ w) < η₂ → ρ ∈ interior N := by
    have h : ∀ᶠ ρ : N in 𝓝 ⟨w, hwN⟩, (ρ : L) ∈ interior N :=
      continuous_subtypeVal.continuousAt.eventually_mem (interior_mem_nhds.2 hNw)
    rw [hemb.isInducing.nhds_eq_comap, Filter.eventually_comap] at h
    obtain ⟨η₂, hη₂, h⟩ := Metric.eventually_nhds_iff_ball.1 h
    exact ⟨η₂, hη₂, fun ρ hρ hρη ↦ h _ (mem_ball.2 hρη) ⟨ρ, hρ⟩ rfl⟩
  set δ := min η η₂
  have hδ : 0 < δ := lt_min hη hη₂
  -- The chart: the points of the interior of `N` whose image lies in `B(Ξ w, δ)`.
  set O := interior N ∩ Ξ ⁻¹' ball (Ξ w) δ
  have hOopen : IsOpen O :=
    (hcont.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_ball
  have hmaps (ρ : O) : Ξ ρ ∈ S ∩ ball (Ξ w) δ :=
    ⟨hmem _ (interior_subset ρ.property.1), ρ.property.2⟩
  have hsurj : Surjective fun ρ : O ↦ (⟨Ξ ρ, hmaps ρ⟩ : (S ∩ ball (Ξ w) δ : Set Y)) := by
    rintro ⟨y, hyS, hyδ⟩
    obtain ⟨ρ, hρN, rfl⟩ := hfill y hyS ((mem_ball.1 hyδ).trans_le (min_le_left _ _))
    exact ⟨⟨ρ, hη₂N ρ hρN ((mem_ball.1 hyδ).trans_le (min_le_right _ _)), hyδ⟩, rfl⟩
  have hembO : IsEmbedding fun ρ : O ↦ (⟨Ξ ρ, hmaps ρ⟩ : (S ∩ ball (Ξ w) δ : Set Y)) :=
    (hemb.comp (IsEmbedding.inclusion (s := O) (t := N) fun _ h ↦ interior_subset h.1)).codRestrict
      _ hmaps
  exact ⟨O, δ, hembO.toHomeomorphOfSurjective hsurj, hOopen,
    ⟨mem_interior_iff_mem_nhds.2 hNw, mem_ball_self hδ⟩, fun _ h ↦ interior_subset h.1, hδ,
    fun ρ ↦ congrArg Subtype.val (IsEmbedding.toHomeomorphOfSurjective_apply _ _ ρ)⟩

/-- **A chart onto a model set.** The case of `TauCeti.exists_homeomorph_inter_ball_of_injOn` in
which the points `Λ y` approximate `w` as `y` tends to a point `0` of the closure of `S'`, with the
target retyped along identities `S ∩ B(0, δ) = T δ` for `δ > 0`. Since `S'` accumulates at `0`,
the values `Ξ (Λ y) = y` tend both to `Ξ w` and to `0`, so `Ξ w = 0`. -/
theorem exists_homeomorph_of_injOn_of_inter_ball_eq [Zero Y] {S S' : Set Y} (hS : S ⊆ closure S')
    {T : ℝ → Set Y} (hT : ∀ δ > 0, S ∩ ball 0 δ = T δ) {Ξ : L → Y} {w : L} {N : Set L}
    (hNw : N ∈ 𝓝 w) (hNc : IsCompact N) (hcont : ContinuousOn Ξ N) (hinj : InjOn Ξ N)
    (hmem : ∀ ρ ∈ N, Ξ ρ ∈ S) (h0 : (0 : Y) ∈ closure S') {Λ : Y → L}
    (hΛ : Tendsto Λ (𝓝[S'] 0) (𝓝 w))
    (hΞΛ : ∀ᶠ y in 𝓝[S'] 0, Ξ (Λ y) = y) :
    ∃ (O : Set L) (δ : ℝ) (χ : O ≃ₜ T δ),
      IsOpen O ∧ w ∈ O ∧ O ⊆ N ∧ 0 < δ ∧ ∀ ρ, (χ ρ : Y) = Ξ ρ := by
  -- `Ξ w = 0`: `Ξ (Λ y) = y` tends both to `Ξ w` and to `0`, since `S'` accumulates at `0`.
  have : (𝓝[S'] (0 : Y)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h0
  have hw0 : Ξ w = 0 :=
    tendsto_nhds_unique (((hcont w (mem_of_mem_nhds hNw)).continuousAt hNw).tendsto.comp hΛ)
      ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' (hΞΛ.mono fun _ h ↦ h.symm))
  rw [← hw0] at hΛ hΞΛ
  obtain ⟨O, δ, χ, hO, hwO, hON, hδ, hχ⟩ :=
    exists_homeomorph_inter_ball_of_injOn hS hNw hNc hcont hinj hmem hΛ hΞΛ
  have hset : S ∩ ball (Ξ w) δ = T δ := by
    rw [hw0]
    exact hT δ hδ
  refine ⟨O, δ, χ.trans (Homeomorph.setCongr hset), hO, hwO, hON, hδ, fun ρ ↦ ?_⟩
  rw [Homeomorph.trans_apply, Homeomorph.setCongr_apply]
  exact hχ ρ

end TauCeti
