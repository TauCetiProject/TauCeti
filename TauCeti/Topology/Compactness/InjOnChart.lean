/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Charts from maps injective on a compact neighbourhood

Let `Ξ : L → Y` be a map into a metric space that is continuous and injective on a compact
neighbourhood `N` of a point `w`, with values in a set `S ⊆ Y` there, and let `S'` be a set whose
closure contains `S`. Suppose that the points `y` of `S'` near `Ξ w` are hit, `Ξ (Λ y) = y`, by
points `Λ y` that converge to `w` as `y` tends to `Ξ w` in `S'`. Then `Ξ` restricts to a
homeomorphism from an open neighbourhood of `w` inside `N` onto `S ∩ B(Ξ w, δ)` for some `δ > 0`
(`TauCeti.exists_homeomorph_inter_ball_of_injOn`). When `Ξ w = 0` and `S ∩ B(0, δ)` is a model
set `T δ`, the chart lands in `T δ` (`TauCeti.exists_homeomorph_of_injOn_of_inter_ball_eq`).

Compactness of `N` turns the continuous injection into an embedding of `N`, which keeps the points
of `N` with values near `Ξ w` in the interior of `N`. The image of `N` is closed and contains the
points of `S'` near `Ξ w`, so it contains the points of `S` near `Ξ w` too, which are limits of
those. The half-ball `[0, δ) × B(0, δ)` and the corner balls `[0, δ)^ι × B(0, δ)` of
`TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall` and
`TauCeti.Geometry.Manifold.Corners.CornerBall` are the cases where `S` is a closed half-space or
orthant and `S'` its interior.

Such a map `Ξ` is often obtained by reading a set `G` through a map `Ψ` continuous and injective on
the closure of `G` in a compact neighbourhood of `y`, with values in a closed set `D`, and
composing with the inverse of a homeomorphism `e : P ≃ₜ D` from a parameter set. If every small
parameter is the reading of a point of `G`, then `Ξ = e⁻¹ ∘ Ψ` is continuous and injective on the
closure of `G` near `y`, and the parameters are realized by points of `G` tending to `y`
(`TauCeti.exists_chart_closure_of_reading`).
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

/-- **A chart onto a model set.** The case `Ξ w = 0` of
`TauCeti.exists_homeomorph_inter_ball_of_injOn`, with the target retyped along identities
`S ∩ B(0, δ) = T δ` for `δ > 0`. -/
theorem exists_homeomorph_of_injOn_of_inter_ball_eq [Zero Y] {S S' : Set Y} (hS : S ⊆ closure S')
    {T : ℝ → Set Y} (hT : ∀ δ > 0, S ∩ ball 0 δ = T δ) {Ξ : L → Y} {w : L} {N : Set L}
    (hNw : N ∈ 𝓝 w) (hNc : IsCompact N) (hcont : ContinuousOn Ξ N) (hinj : InjOn Ξ N)
    (hmem : ∀ ρ ∈ N, Ξ ρ ∈ S) (hw0 : Ξ w = 0) {Λ : Y → L} (hΛ : Tendsto Λ (𝓝[S'] 0) (𝓝 w))
    (hΞΛ : ∀ᶠ y in 𝓝[S'] 0, Ξ (Λ y) = y) :
    ∃ (O : Set L) (δ : ℝ) (χ : O ≃ₜ T δ),
      IsOpen O ∧ w ∈ O ∧ O ⊆ N ∧ 0 < δ ∧ ∀ ρ, (χ ρ : Y) = Ξ ρ := by
  rw [← hw0] at hΛ hΞΛ
  obtain ⟨O, δ, χ, hO, hwO, hON, hδ, hχ⟩ :=
    exists_homeomorph_inter_ball_of_injOn hS hNw hNc hcont hinj hmem hΛ hΞΛ
  have hset : S ∩ ball (Ξ w) δ = T δ := by
    rw [hw0]
    exact hT δ hδ
  refine ⟨O, δ, χ.trans (Homeomorph.setCongr hset), hO, hwO, hON, hδ, fun ρ ↦ ?_⟩
  rw [Homeomorph.trans_apply, Homeomorph.setCongr_apply]
  exact hχ ρ

/-- **A chart of a closure from a reading in a closed set.** Let `Ψ` be continuous and injective on
the closure of `G ∪ {y}` in a compact neighbourhood `K` of `y`, and let `e : P ≃ₜ D` be a
homeomorphism onto a closed set with `e z₀ = Ψ y`. If `Ψ` maps the points of `G` near `y` into `D`
and every `s` near `z₀` along a filter `l` is the parameter `e⁻¹ (Ψ m)` of a point `m` of `G` in
`K`, then `y` lies in the closure of `G`, and `Ξ = e⁻¹ ∘ Ψ` is a continuous injective map on the
closure of `G` in an open set `V ∋ y`, as small as we like, and every `s` near `z₀` along `l` is
the value of `Ξ` at a point of `G` tending to `y` as `s` tends to `z₀`. -/
theorem exists_chart_closure_of_reading {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] {G K : Set X} {y : X}
    {Ψ : X → Y} (hK : K ∈ 𝓝 y) (hKc : IsCompact K)
    (hΨ : ContinuousOn Ψ (closure (insert y G) ∩ K)) (hinj : InjOn Ψ (closure (insert y G) ∩ K))
    {P : Set Z} {D : Set Y} (hD : IsClosed D) (e : P ≃ₜ D) (z₀ : P) (hz₀ : (e z₀ : Y) = Ψ y)
    (hGD : ∀ᶠ m in 𝓝 y, m ∈ G → Ψ m ∈ D) {l : Filter Z} [l.NeBot] (hl : l ≤ 𝓝 (z₀ : Z))
    (hreal : ∀ᶠ s in l, ∃ m ∈ G ∩ K, ∃ hs : s ∈ P, Ψ m = e ⟨s, hs⟩) {W : Set X} (hW : W ∈ 𝓝 y) :
    y ∈ closure G ∧ ∃ V ⊆ W, IsOpen V ∧ y ∈ V ∧ ∃ Ξ : X → Z,
      ContinuousOn Ξ (closure G ∩ V) ∧ InjOn Ξ (closure G ∩ V) ∧ Ξ y = z₀ ∧
      (∀ m ∈ closure G ∩ V, ∃ hm : Ψ m ∈ D, Ξ m = e.symm ⟨Ψ m, hm⟩) ∧
      ∃ t : Z → X, Tendsto t l (𝓝 y) ∧ ∀ᶠ s in l, t s ∈ G ∧ Ξ (t s) = s := by
  classical
  have hyC : y ∈ closure (insert y G) ∩ K := ⟨subset_closure (mem_insert y G), mem_of_mem_nhds hK⟩
  have : Nonempty X := ⟨y⟩
  obtain ⟨t, ht⟩ := Filter.skolem.1 hreal
  -- The points with parameter `s` converge to `y` as `s` tends to `z₀`.
  have hlP : map (Subtype.val : P → Z) (comap Subtype.val l) = l := by
    rw [map_comap, Subtype.range_coe, inf_eq_left, le_principal_iff]
    exact ht.mono fun s hs ↦ hs.2.1
  have hlim : Tendsto (fun s ↦ Ψ (t s)) l (𝓝 (Ψ y)) := by
    rw [← hlP, tendsto_map'_iff, ← hz₀]
    have hle : comap (Subtype.val : P → Z) l ≤ 𝓝 z₀ := by
      rw [nhds_subtype_eq_comap]
      exact comap_mono hl
    refine Tendsto.congr' ?_
      (((continuous_subtypeVal.comp e.continuous).tendsto z₀).mono_left hle)
    have h : ∀ᶠ s : P in comap Subtype.val l, t s ∈ G ∩ K ∧ ∃ hs : (s : Z) ∈ P,
      Ψ (t s) = e ⟨s, hs⟩ := tendsto_comap.eventually ht
    exact h.mono fun s hs ↦ hs.2.2.symm
  have hsub : G ∩ K ⊆ closure (insert y G) ∩ K :=
    inter_subset_inter_left _ ((subset_insert y G).trans subset_closure)
  have htlim : Tendsto t l (𝓝 y) := (hKc.inter_left isClosed_closure).tendsto_nhds_of_tendsto_comp
    hΨ hinj (ht.mono fun s hs ↦ hsub hs.1) hyC hlim
  have hy : y ∈ closure G := mem_closure_of_tendsto htlim (ht.mono fun s hs ↦ hs.1.1)
  obtain ⟨V, hVK, hV, hyV⟩ := mem_nhds_iff.1 (inter_mem hW (inter_mem hK hGD))
  have hsub' : closure G ∩ V ⊆ closure (insert y G) ∩ K :=
    inter_subset_inter (closure_mono (subset_insert y G)) fun m hm ↦ (hVK hm).2.1
  -- The reading maps the closure of `G` in `V` into the closed set `D`.
  have hmem : ∀ m ∈ closure G ∩ V, Ψ m ∈ D := fun m hm ↦ by
    have h := ((hΨ.mono hsub') m hm).mono (inter_subset_inter_left V subset_closure)
    exact hD.closure_eq ▸ h.mem_closure (hV.closure_inter hm)
      fun m' hm' ↦ (hVK hm'.2).2.2 hm'.1
  set Ξ : X → Z := fun m ↦ if hm : Ψ m ∈ D then e.symm ⟨Ψ m, hm⟩ else z₀
  have hΞ {m : X} (hm : Ψ m ∈ D) : Ξ m = e.symm ⟨Ψ m, hm⟩ := dite_eq_left hm
  refine ⟨hy, V, fun m hm ↦ (hVK hm).1, hV, hyV, Ξ, ?_, ?_, ?_, fun m hm ↦ ⟨hmem m hm, hΞ _⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous fun m : ↑(closure G ∩ V) ↦ (e.symm ⟨Ψ m, hmem m m.property⟩ : Z) :=
      continuous_subtypeVal.comp (e.symm.continuous.comp
        ((continuousOn_iff_continuous_domRestrict.1 (hΨ.mono hsub')).subtype_mk _))
    exact h.congr fun m ↦ (hΞ (hmem m m.property)).symm
  · intro m hm m' hm' hmm'
    rw [hΞ (hmem m hm), hΞ (hmem m' hm')] at hmm'
    exact hinj (hsub' hm) (hsub' hm')
      (congrArg Subtype.val (e.symm.injective (Subtype.ext hmm')))
  · have h : Ψ y ∈ D := hz₀ ▸ (e z₀).property
    rw [hΞ h]
    exact congrArg Subtype.val (e.symm_apply_eq.2 (Subtype.ext hz₀.symm))
  · refine ⟨t, htlim, ht.mono fun s ⟨hsG, hs, hse⟩ ↦ ⟨hsG.1, ?_⟩⟩
    rw [hΞ (hse ▸ (e _).property)]
    exact congrArg Subtype.val (e.symm_apply_eq.2 (Subtype.ext hse : _ = e ⟨s, hs⟩))

end TauCeti
