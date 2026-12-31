/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.TameDisc.Cover
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.Sphere
import TauCeti.Analysis.Normed.Module.Ball.OpenEmbedding
import TauCeti.Topology.Algebra.Module.AddSMul
import TauCeti.Topology.Frontier
import TauCeti.Topology.JordanCurve.Separation

/-!
# Crosscuts of a disc through the boundary of another disc

Let `D` and `D'` be tame discs in a surface whose frontiers have at most one common point, and
suppose that the frontier of `D'` enters the interior of `D`; for instance, `D'` may lie in the
interior of `D`. Then the frontier of `D'` does not cut `D` into tame discs: if `D'` lies in `D`,
the closure of the piece between the two frontiers is an annulus, pinched if they have a common
point. To subdivide `D` into discs one needs additional arcs. Let `G` be a closed set that contains
the frontier of `D'`, has finite intersection with the frontier of `D`, and can be crossed finitely
often in the sense of `TauCeti.HasFiniteCrossings`. Given such a set, this file constructs a
crosscut `σ` of `D`, an arc in `D` with only its endpoints on the frontier of `D`, that meets `G` in
finitely many points and the frontier of `D'` in at least two points
(`TauCeti.IsTameDisc.exists_crosscut`). In a locally planar space `σ` can itself be crossed finitely
often (`TauCeti.IsTameDisc.hasFiniteCrossings_of_isArcBetween`).

For the construction, note that the frontier of `D` apart from the common point is connected, so it
lies on one side of the frontier of `D'`. Choose a point `q` in the interior of `D` on the other
side. The line through `q` parallel to the imaginary axis divides `D` into two halves. We join `q`
to a point of the frontier of `D` in each of the halves. Both arcs change sides, so both meet
the frontier of `D'`, and they have only `q` in common.

For a finite family of tame discs with finite pairwise intersections of their frontiers, we collect
crosscuts for all pairs of discs for which they are needed
(`TauCeti.IsLocallyPlanar.exists_crosscuts`). They can be chosen to have finite intersections with
further given closed sets, for instance with the boundary curves of a bordered surface, if these
can be crossed finitely often and have finite intersections with each other and with the frontiers
of the discs.
-/

public section

open Metric Set Topology

namespace TauCeti

/-! ### Two halves of the unit disc -/

section Plane

variable {G : Set ℂ} {a q : ℂ} {c : ℝ}

/-- An arc in one half of the unit disc, from a point `a` of the unit circle to a point `q` of the
line that divides the disc. The sign of `c` determines the half. -/
private theorem exists_isArcBetween_half (h : HasFiniteCrossings G) (hG : IsClosed G)
    (hq : q ∈ ball (0 : ℂ) 1) (hqG : q ∉ G)
    (ha : a ∈ sphere (0 : ℂ) 1) (haG : a ∉ G) (hc : 0 < c * (a.re - q.re)) :
    ∃ σ, IsArcBetween a q σ ∧
      σ ⊆ insert a (insert q {z | z ∈ ball (0 : ℂ) 1 ∧ 0 < c * (z.re - q.re)}) ∧
      (σ ∩ G).Finite := by
  set W : Set ℂ := {z | z ∈ ball (0 : ℂ) 1 ∧ 0 < c * (z.re - q.re)}
  have hcont : Continuous fun z : ℂ ↦ c * (z.re - q.re) := by fun_prop
  have hWo : IsOpen W := isOpen_ball.inter (isOpen_lt continuous_const hcont)
  have hWc : IsPreconnected W := by
    have hhalf := convex_halfSpace_gt (𝕜 := ℝ) (f := fun z : ℂ ↦ c * z.re)
      ⟨fun z w ↦ by simp [mul_add], fun t z ↦ by simp; ring⟩ (c * q.re)
    refine ((convex_ball (0 : ℂ) 1).inter (?_ : Convex ℝ {z : ℂ | 0 < c * (z.re - q.re)}))
      |>.isPreconnected
    simpa only [mul_sub, sub_pos] using hhalf
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc
  have ha1 : ‖a‖ = 1 := mem_sphere_zero_iff_norm.1 ha
  -- The ray from `a` towards the centre of the disc, and the ray from `q` orthogonal to the line.
  have hray : ∀ᶠ s : ℝ in 𝓝[>] 0, a + s • -a ∈ W \ G := by
    have h1 := tendsto_add_smul_nhdsWithin_zero (Ioi (0 : ℝ)) a (-a)
      (((isOpen_lt continuous_const hcont).inter hG.isOpen_compl).mem_nhds ⟨hc, haG⟩)
    filter_upwards [h1, Ioo_mem_nhdsGT zero_lt_one] with s hs hs0
    refine ⟨⟨?_, hs.1⟩, hs.2⟩
    have : a + s • -a = (1 - s) • a := by rw [smul_neg, sub_smul, one_smul, sub_eq_add_neg]
    rw [mem_ball_zero_iff, this, norm_smul, ha1, mul_one, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hs0.1, hs0.2]
  have hray' : ∀ᶠ s : ℝ in 𝓝[>] 0, q + s • (c : ℂ) ∈ W \ G := by
    have h1 := tendsto_add_smul_nhdsWithin_zero (Ioi (0 : ℝ)) q (c : ℂ)
      ((isOpen_ball.inter hG.isOpen_compl).mem_nhds ⟨hq, hqG⟩)
    filter_upwards [h1, self_mem_nhdsWithin] with s hs hs0
    refine ⟨⟨hs.1, ?_⟩, hs.2⟩
    have : c * ((q + s • (c : ℂ)).re - q.re) = s * (c * c) := by
      simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.ofReal_re]
      ring
    rw [this]
    exact mul_pos hs0 (mul_self_pos.2 hc0)
  have haq : a ≠ q := fun h ↦ by simp [h] at hc
  exact h.exists_isArcBetween (by simp [Complex.rank_real_complex]) hG hWo hWc haq hray hray'

/-- A crosscut of the unit disc through a given point `q`: two arcs from `q` to the unit circle that
meet only in `q`, and otherwise stay in the open disc. -/
private theorem exists_isArcBetween_isArcBetween (h : HasFiniteCrossings G) (hG : IsClosed G)
    (hfin : (G ∩ sphere 0 1).Finite) (hq : q ∈ ball (0 : ℂ) 1) (hqG : q ∉ G) :
    ∃ a b σ τ, IsArcBetween a q σ ∧ IsArcBetween q b τ ∧ a ∉ G ∧ b ∉ G ∧ σ ∩ τ = {q} ∧
      (σ ∪ τ) ∩ sphere 0 1 = {a, b} ∧ σ ∪ τ ⊆ closedBall 0 1 ∧ ((σ ∪ τ) ∩ G).Finite := by
  have hq1 : |q.re| < 1 := (Complex.abs_re_le_norm q).trans_lt (mem_ball_zero_iff.1 hq)
  obtain ⟨hql, hqr⟩ := abs_lt.1 hq1
  obtain ⟨a, ⟨ha, -, haq⟩, haG⟩ := (infinite_sphere_re_mem_Ioo (c := 0) one_pos hql (by simp)
    (by simpa using hql)).exists_notMem_finite hfin
  obtain ⟨b, ⟨hb, hbq, -⟩, hbG⟩ := (infinite_sphere_re_mem_Ioo (c := 0) one_pos hqr
    (by simpa using hqr) (by simp)).exists_notMem_finite hfin
  replace haG : a ∉ G := fun h ↦ haG ⟨h, ha⟩
  replace hbG : b ∉ G := fun h ↦ hbG ⟨h, hb⟩
  obtain ⟨σ, hσ, hσs, hσG⟩ :=
    exists_isArcBetween_half (c := -1) h hG hq hqG ha haG (by linarith)
  obtain ⟨τ, hτ, hτs, hτG⟩ :=
    exists_isArcBetween_half (c := 1) h hG hq hqG hb hbG (by linarith)
  have hbs : ∀ z ∈ ball (0 : ℂ) 1, z ∉ sphere (0 : ℂ) 1 := fun z hz h ↦
    (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 h)
  have hqs := hbs q hq
  refine ⟨a, b, σ, τ, hσ, hτ.symm, haG, hbG, ?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hσ.right_mem, hτ.right_mem⟩)
    -- The real part distinguishes the two halves.
    have h1 : ∀ z ∈ σ, z = q ∨ z.re < q.re := by
      intro z hz
      rcases hσs hz with rfl | rfl | hz
      exacts [Or.inr haq, Or.inl rfl, Or.inr (by linarith [hz.2])]
    have h2 : ∀ z ∈ τ, z = q ∨ q.re < z.re := by
      intro z hz
      rcases hτs hz with rfl | rfl | hz
      exacts [Or.inr hbq, Or.inl rfl, Or.inr (by linarith [hz.2])]
    rintro z ⟨hzσ, hzτ⟩
    rcases h1 z hzσ with hz | hz
    · exact hz
    · exact (h2 z hzτ).resolve_right hz.not_gt
  · refine Subset.antisymm ?_ (Set.pair_subset ⟨Or.inl hσ.left_mem, ha⟩ ⟨Or.inr hτ.left_mem, hb⟩)
    rintro z ⟨hz | hz, hz1⟩
    · rcases hσs hz with rfl | rfl | hz
      exacts [Or.inl rfl, absurd hz1 hqs, absurd hz1 (hbs z hz.1)]
    · rcases hτs hz with rfl | rfl | hz
      exacts [Or.inr rfl, absurd hz1 hqs, absurd hz1 (hbs z hz.1)]
  · rintro z (hz | hz)
    · rcases hσs hz with rfl | rfl | hz
      exacts [sphere_subset_closedBall ha, ball_subset_closedBall hq, ball_subset_closedBall hz.1]
    · rcases hτs hz with rfl | rfl | hz
      exacts [sphere_subset_closedBall hb, ball_subset_closedBall hq, ball_subset_closedBall hz.1]
  · exact union_inter_distrib_right σ τ G ▸ hσG.union hτG

end Plane

/-! ### Frontiers together with further curves -/

section Family

variable {X : Type*} [TopologicalSpace X] {𝓓 𝒞 : Set (Set X)}

/-- The frontiers of the members of a family together with a family of closed sets are closed. -/
theorem isClosed_of_mem_image_frontier_union (h𝒞 : ∀ σ ∈ 𝒞, IsClosed σ) :
    ∀ A ∈ frontier '' 𝓓 ∪ 𝒞, IsClosed A := by
  rintro _ (⟨D, -, rfl⟩ | hσ)
  exacts [isClosed_frontier, h𝒞 _ hσ]

/-- If the frontiers of the members of a family `𝓓` have finite pairwise intersections, and so have
the members of a family `𝒞`, and if each member of `𝒞` meets each of the frontiers in finitely many
points, then the frontiers and the members of `𝒞` together have finite pairwise intersections. -/
theorem pairwise_finite_inter_image_frontier_union
    (h𝓓 : 𝓓.Pairwise fun D D' ↦ (frontier D ∩ frontier D').Finite)
    (h𝒞 : 𝒞.Pairwise fun σ τ ↦ (σ ∩ τ).Finite)
    (h𝒞𝓓 : ∀ σ ∈ 𝒞, ∀ D ∈ 𝓓, (σ ∩ frontier D).Finite) :
    (frontier '' 𝓓 ∪ 𝒞).Pairwise fun A B ↦ (A ∩ B).Finite := by
  rintro _ (⟨D, hD, rfl⟩ | hσ) _ (⟨D', hD', rfl⟩ | hτ) hne
  · exact h𝓓 hD hD' fun h ↦ hne (h ▸ rfl)
  · exact inter_comm _ (frontier D) ▸ h𝒞𝓓 _ hτ D hD
  · exact h𝒞𝓓 _ hσ D' hD'
  · exact h𝒞 hσ hτ hne

end Family

/-! ### Crosscuts in a surface -/

variable {X : Type*} [TopologicalSpace X] [T2Space X] {D D' G σ : Set X} {a b : X}

/-- A crosscut of a tame disc has only finitely many exceptional points: together with an arc of
the frontier of the disc it is a Jordan curve in a chart, hence the frontier of a tame disc. -/
theorem IsTameDisc.hasFiniteCrossings_of_isArcBetween (hX : IsLocallyPlanar X) (hD : IsTameDisc D)
    (hσ : IsArcBetween a b σ) (hσD : σ ⊆ D) (hσf : σ ∩ frontier D = {a, b}) :
    HasFiniteCrossings σ := by
  obtain ⟨e, he, rfl⟩ := isTameDisc_iff.1 hD
  have hσe : σ ⊆ range e := hσD.trans (image_subset_range _ _)
  obtain ⟨α, β, hα, -, hu, -⟩ := hD.isJordanCurve_frontier.exists_isArcBetween
    (hσf.symm.subset (Or.inl rfl)).2 (hσf.symm.subset (Or.inr rfl)).2 hσ.ne
  have hαf : α ⊆ frontier (e '' closedBall 0 1) := hu ▸ subset_union_left
  have hαe : α ⊆ range e := (hαf.trans hD.frontier_subset).trans (image_subset_range _ _)
  have hJ : IsJordanCurve (σ ∪ α) := by
    refine hσ.isJordanCurve_union hα (Subset.antisymm ?_ ?_)
    · exact hσf ▸ inter_subset_inter_right σ hαf
    · exact Set.pair_subset ⟨hσ.left_mem, hα.left_mem⟩ ⟨hσ.right_mem, hα.right_mem⟩
  have himg : e '' (e ⁻¹' (σ ∪ α)) = σ ∪ α :=
    image_preimage_eq_of_subset (union_subset hσe hαe)
  have hJ' : IsJordanCurve (e ⁻¹' (σ ∪ α)) :=
    .of_image ((he.isEmbedding.isInducing.isCompact_preimage_iff (union_subset hσe hαe)).2
      hJ.isCompact) he.continuous.continuousOn he.injective.injOn (himg.symm ▸ hJ)
  obtain ⟨h₁, h₂⟩ := he.isTameDisc_image_filledHull hJ'
  have h := h₁.hasFiniteCrossings_frontier hX
  rw [h₂, himg] at h
  exact h.mono subset_union_left

/-- If two tame discs `D` and `D'` have frontiers with at most one common point and the frontier of
`D'` meets the interior of `D`, then the rest of the frontier of `D` is separated by the frontier of
`D'` from some nonempty open set `O` in `D`: every connected set that meets both of them meets the
frontier of `D'`. -/
private theorem IsTameDisc.exists_isOpen_forall_inter_nonempty (hD : IsTameDisc D)
    (hD' : IsTameDisc D') (hsub : (frontier D ∩ frontier D').Subsingleton)
    (hne : (frontier D' ∩ interior D).Nonempty) :
    ∃ O : Set X, IsOpen O ∧ O.Nonempty ∧ O ⊆ interior D ∧
      ∀ y ∈ frontier D \ frontier D', ∀ z ∈ O, ∀ τ, IsPreconnected τ → y ∈ τ → z ∈ τ →
        (τ ∩ frontier D').Nonempty := by
  obtain ⟨x, hx', hx⟩ := hne
  -- The frontier of `D` outside `D'` lies on one side of the frontier of `D'`.
  have hS : IsPreconnected (frontier D \ frontier D') := by
    rcases hsub.eq_empty_or_singleton with h | ⟨p, h⟩
    · rw [(disjoint_iff_inter_eq_empty.2 h).sdiff_eq_left]
      exact hD.isJordanCurve_frontier.isConnected.isPreconnected
    · rw [← sdiff_self_inter, h]
      exact (hD.isJordanCurve_frontier.isPathConnected_sdiff_singleton p).isConnected.isPreconnected
  -- There are interior points of `D` on the other side.
  have hside : frontier D \ frontier D' ⊆ interior D' ∨ frontier D \ frontier D' ⊆ D'ᶜ :=
    hS.subset_interior_or_subset_compl disjoint_sdiff_left
  rcases hside with hside | hside
  · refine ⟨interior D ∩ D'ᶜ, isOpen_interior.inter hD'.isClosed.isOpen_compl, ?_,
      inter_subset_left, fun y hy z hz τ hτ hyτ hzτ ↦ ?_⟩
    · have : x ∈ closure D'ᶜ := (frontier_eq_closure_inter_closure (s := D')).subset hx' |>.2
      exact mem_closure_iff.1 this _ isOpen_interior hx
    · exact hτ.inter_frontier_nonempty ⟨y, hyτ, interior_subset (hside hy)⟩ ⟨z, hzτ, hz.2⟩
  · refine ⟨interior D ∩ interior D', isOpen_interior.inter isOpen_interior, ?_,
      inter_subset_left, fun y hy z hz τ hτ hyτ hzτ ↦ ?_⟩
    · have : x ∈ closure (interior D') := hD'.closure_interior.symm ▸ hD'.frontier_subset hx'
      exact mem_closure_iff.1 this _ isOpen_interior hx
    · exact hτ.inter_frontier_nonempty ⟨z, hzτ, interior_subset hz.2⟩ ⟨y, hyτ, hside hy⟩

/-- **A crosscut of a disc through the frontier of another disc.** Let `D` and `D'` be tame discs in
a Hausdorff space whose frontiers have at most one common point, and suppose that the frontier of
`D'` meets the interior of `D`. Let `G` be a closed set that contains the frontier of `D'`, has
finite intersection with the frontier of `D`, and has finitely many exceptional points in the sense
of `TauCeti.HasFiniteCrossings`. Then there is an arc `σ` in `D` that meets the frontier of `D`
exactly in its endpoints, the frontier of `D'` in at least two points, and `G` in finitely many
points. -/
theorem IsTameDisc.exists_crosscut (hD : IsTameDisc D) (hD' : IsTameDisc D')
    (hG : HasFiniteCrossings G) (hGc : IsClosed G) (hD'G : frontier D' ⊆ G)
    (hfin : (G ∩ frontier D).Finite) (hsub : (frontier D ∩ frontier D').Subsingleton)
    (hne : (frontier D' ∩ interior D).Nonempty) :
    ∃ a b σ, IsArcBetween a b σ ∧ σ ∩ frontier D = {a, b} ∧ σ ⊆ D ∧ (σ ∩ G).Finite ∧
      (σ ∩ frontier D').Nontrivial := by
  -- The points of an open set `O` in `D` are on the other side of the frontier of `D'`.
  obtain ⟨O, hOo, hOne, hOD, hO⟩ := hD.exists_isOpen_forall_inter_nonempty hD' hsub hne
  -- Work in the chart of `D`, and choose such a point `q` that is not in `G`.
  obtain ⟨e, he, rfl⟩ := isTameDisc_iff.1 hD
  rw [he.interior_image_closedBall 0 one_ne_zero] at hOD
  rw [he.frontier_image_closedBall 0 one_ne_zero] at hfin hO ⊢
  have hG' : HasFiniteCrossings (e ⁻¹' G) := hG.preimage he
  have hGc' : IsClosed (e ⁻¹' G) := hGc.preimage he.continuous
  obtain ⟨y, hyO⟩ := hOne
  obtain ⟨y, -, rfl⟩ := hOD hyO
  obtain ⟨q, hqO, hqG⟩ := (interior_eq_empty_iff_dense_compl.1 hG'.interior_eq_empty)
    |>.inter_open_nonempty _ (hOo.preimage he.continuous) ⟨y, hyO⟩
  have hq : q ∈ ball (0 : ℂ) 1 := he.injective.mem_set_image.1 (hOD hqO)
  have hfin' : (e ⁻¹' G ∩ sphere 0 1).Finite :=
    (hfin.preimage he.injective.injOn).subset fun z hz ↦ ⟨hz.1, mem_image_of_mem e hz.2⟩
  obtain ⟨a, b, σ, τ, hσ, hτ, haG, hbG, hστ, hs, hball, hfin₂⟩ :=
    exists_isArcBetween_isArcBetween hG' hGc' hfin' hq hqG
  have hab := hσ.union hτ hστ
  refine ⟨e a, e b, e '' (σ ∪ τ), hab.image he.continuous.continuousOn he.injective.injOn, ?_,
    image_mono hball, ?_, ?_⟩
  · rw [← image_inter he.injective, hs, image_pair]
  · rw [← image_inter_preimage]
    exact hfin₂.image e
  -- Both halves of the crosscut change sides.
  have hac : e a ∈ e '' sphere 0 1 := mem_image_of_mem e (hs.symm.subset (Or.inl rfl)).2
  have hbc : e b ∈ e '' sphere 0 1 := mem_image_of_mem e (hs.symm.subset (Or.inr rfl)).2
  obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := hO (e a) ⟨hac, fun h ↦ haG (hD'G h)⟩ (e q) hqO (e '' σ)
    (hσ.isConnected.isPreconnected.image e he.continuous.continuousOn)
    (mem_image_of_mem e hσ.left_mem) (mem_image_of_mem e hσ.right_mem)
  obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := hO (e b) ⟨hbc, fun h ↦ hbG (hD'G h)⟩ (e q) hqO (e '' τ)
    (hτ.isConnected.isPreconnected.image e he.continuous.continuousOn)
    (mem_image_of_mem e hτ.right_mem) (mem_image_of_mem e hτ.left_mem)
  refine ⟨e y, ⟨mem_image_of_mem e (Or.inl hy), hy'⟩, e z, ⟨mem_image_of_mem e (Or.inr hz), hz'⟩,
    fun hyz ↦ ?_⟩
  obtain rfl := he.injective hyz
  obtain rfl : y = q := hστ.subset ⟨hy, hz⟩
  exact hqG (hD'G hy')

/-- One step in the construction of the crosscuts for a family of discs: a crosscut of `D` through
the frontier of `D'` that also meets the previous crosscuts and all frontiers finitely often. -/
private theorem IsLocallyPlanar.exists_crosscut_of_family (hX : IsLocallyPlanar X)
    {𝓓 𝒞 : Set (Set X)} (h𝓓 : 𝓓.Finite) (htame : ∀ D ∈ 𝓓, IsTameDisc D)
    (hpw : 𝓓.Pairwise fun D D' ↦ (frontier D ∩ frontier D').Finite) (hfin : 𝒞.Finite)
    (hcl : ∀ σ ∈ 𝒞, IsClosed σ ∧ HasFiniteCrossings σ)
    (hpw𝒞 : 𝒞.Pairwise fun σ τ ↦ (σ ∩ τ).Finite)
    (h𝒞𝓓 : ∀ σ ∈ 𝒞, ∀ D ∈ 𝓓, (σ ∩ frontier D).Finite) (hD : D ∈ 𝓓) (hD' : D' ∈ 𝓓)
    (hnt : ¬ (frontier D' ∩ frontier D).Nontrivial) (hne : (frontier D' ∩ interior D).Nonempty) :
    ∃ σ, (IsClosed σ ∧ HasFiniteCrossings σ) ∧ (∀ τ ∈ 𝒞, (σ ∩ τ).Finite) ∧
      (∀ E ∈ 𝓓, (σ ∩ frontier E).Finite) ∧
      (∃ a ∈ frontier D, ∃ b ∈ frontier D, IsArcBetween a b σ) ∧ σ ⊆ D ∧
        (σ ∩ frontier D').Nontrivial := by
  have hDD' : D' ≠ D := by
    rintro rfl
    obtain ⟨x, hx, hx'⟩ := hne
    exact disjoint_left.1 disjoint_interior_frontier hx' hx
  -- The new crosscut has to meet all the other curves finitely often.
  let 𝒜 : Set (Set X) := frontier '' (𝓓 \ {D}) ∪ 𝒞
  have h𝒜 : 𝒜.Finite := (h𝓓.sdiff.image _).union hfin
  have h𝒜c : ∀ A ∈ 𝒜, IsClosed A :=
    isClosed_of_mem_image_frontier_union fun σ hσ ↦ (hcl σ hσ).1
  have h𝒜D : (⋃₀ 𝒜 ∩ frontier D).Finite := by
    rw [sUnion_eq_biUnion, iUnion₂_inter]
    refine h𝒜.biUnion ?_
    rintro A (⟨E, hE, rfl⟩ | hA)
    exacts [hpw hE.1 hD hE.2, h𝒞𝓓 A hA D hD]
  have h𝒜f : HasFiniteCrossings (⋃₀ 𝒜) := by
    refine .sUnion h𝒜 hX.hasFiniteCrossings_empty h𝒜c
      (pairwise_finite_inter_image_frontier_union (hpw.mono sdiff_subset) hpw𝒞
        fun σ hσ E hE ↦ h𝒞𝓓 σ hσ E hE.1) ?_
    rintro A (⟨E, hE, rfl⟩ | hA)
    exacts [(htame E hE.1).hasFiniteCrossings_frontier hX, (hcl A hA).2]
  obtain ⟨a, b, σ, hσ, hσf, hσD, hσG, hσn⟩ := (htame D hD).exists_crosscut (htame D' hD') h𝒜f
    (h𝒜.isClosed_sUnion h𝒜c) (subset_sUnion_of_mem (Or.inl ⟨D', ⟨hD', hDD'⟩, rfl⟩)) h𝒜D
    (inter_comm (frontier D') _ ▸ not_nontrivial_iff.1 hnt) hne
  refine ⟨σ, ⟨hσ.isClosed, (htame D hD).hasFiniteCrossings_of_isArcBetween hX hσ hσD hσf⟩,
    fun τ hτ ↦ hσG.subset (inter_subset_inter_right σ (subset_sUnion_of_mem (Or.inr hτ))),
    fun E hE ↦ ?_, ⟨a, (hσf.symm.subset (Or.inl rfl)).2, b, (hσf.symm.subset (Or.inr rfl)).2, hσ⟩,
    hσD, hσn⟩
  by_cases hED : E = D
  · rw [hED, hσf]
    exact toFinite _
  · exact hσG.subset (inter_subset_inter_right _
      (subset_sUnion_of_mem (Or.inl ⟨E, ⟨hE, hED⟩, rfl⟩)))

/-- **Crosscuts for all pairs of discs.** Let `𝓓` be a finite family of tame discs in a surface such
that the frontiers of different discs have finite intersections, and let `𝓑` be a finite family of
closed sets that can be crossed finitely often and have finite intersections with each other and
with the frontiers. Then there is a finite family `𝒞` of closed sets, which have finite
intersections with each other, with the members of `𝓑` and with the frontiers of the discs, and with
the following property. Whenever the frontier of `D' ∈ 𝓓` meets the interior of
`D ∈ 𝓓`, either the frontiers of `D` and `D'` have at least two common points, or some member of `𝒞`
is an arc in `D` with endpoints on the frontier of `D` that meets the frontier of `D'` in at least
two points. -/
theorem IsLocallyPlanar.exists_crosscuts (hX : IsLocallyPlanar X) {𝓓 𝓑 : Set (Set X)}
    (h𝓓 : 𝓓.Finite) (htame : ∀ D ∈ 𝓓, IsTameDisc D)
    (hpw : 𝓓.Pairwise fun D D' ↦ (frontier D ∩ frontier D').Finite) (h𝓑 : 𝓑.Finite)
    (h𝓑c : ∀ B ∈ 𝓑, IsClosed B) (h𝓑f : ∀ B ∈ 𝓑, HasFiniteCrossings B)
    (h𝓑pw : 𝓑.Pairwise fun B B' ↦ (B ∩ B').Finite)
    (h𝓑𝓓 : ∀ B ∈ 𝓑, ∀ D ∈ 𝓓, (B ∩ frontier D).Finite) :
    ∃ 𝒞 : Set (Set X), 𝒞.Finite ∧ (∀ σ ∈ 𝒞, IsClosed σ) ∧
      (𝒞.Pairwise fun σ τ ↦ (σ ∩ τ).Finite) ∧ (∀ σ ∈ 𝒞, ∀ B ∈ 𝓑, (σ ∩ B).Finite) ∧
      (∀ σ ∈ 𝒞, ∀ D ∈ 𝓓, (σ ∩ frontier D).Finite) ∧
      ∀ D ∈ 𝓓, ∀ D' ∈ 𝓓, (frontier D' ∩ interior D).Nonempty →
        (frontier D' ∩ frontier D).Nontrivial ∨
          ∃ σ ∈ 𝒞, (∃ a ∈ frontier D, ∃ b ∈ frontier D, IsArcBetween a b σ) ∧ σ ⊆ D ∧
            (σ ∩ frontier D').Nontrivial := by
  -- Treat the pairs one after the other.
  suffices h : ∀ 𝓟 : Set (Set X × Set X), 𝓟.Finite → 𝓟 ⊆ 𝓓 ×ˢ 𝓓 →
      ∃ 𝒞 : Set (Set X), 𝒞.Finite ∧ (∀ σ ∈ 𝒞, IsClosed σ ∧ HasFiniteCrossings σ) ∧
        (𝒞.Pairwise fun σ τ ↦ (σ ∩ τ).Finite) ∧ (∀ σ ∈ 𝒞, ∀ B ∈ 𝓑, (σ ∩ B).Finite) ∧
        (∀ σ ∈ 𝒞, ∀ D ∈ 𝓓, (σ ∩ frontier D).Finite) ∧
        ∀ P ∈ 𝓟, (frontier P.2 ∩ interior P.1).Nonempty →
          (frontier P.2 ∩ frontier P.1).Nontrivial ∨
            ∃ σ ∈ 𝒞, (∃ a ∈ frontier P.1, ∃ b ∈ frontier P.1, IsArcBetween a b σ) ∧ σ ⊆ P.1 ∧
              (σ ∩ frontier P.2).Nontrivial by
    obtain ⟨𝒞, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h _ (h𝓓.prod h𝓓) subset_rfl
    exact ⟨𝒞, h₁, fun σ hσ ↦ (h₂ σ hσ).1, h₃, h₄, h₅, fun D hD D' hD' ↦ h₆ (D, D') ⟨hD, hD'⟩⟩
  intro 𝓟 h𝓟
  induction 𝓟, h𝓟 using Set.Finite.induction_on with
  | empty => exact fun _ ↦ ⟨∅, finite_empty, by simp, pairwise_empty _, by simp, by simp, by simp⟩
  | @insert P 𝓟 _ _ ih =>
    intro hsub
    obtain ⟨𝒞, hfin, hcl, hpw𝒞, h𝒞𝓑, h𝒞𝓓, hP𝒞⟩ := ih ((subset_insert P 𝓟).trans hsub)
    obtain ⟨D, D'⟩ := P
    obtain ⟨hD, hD'⟩ : D ∈ 𝓓 ∧ D' ∈ 𝓓 := hsub (mem_insert _ 𝓟)
    -- Nothing has to be done unless the frontiers have at most one common point.
    by_cases hcase : (frontier D' ∩ interior D).Nonempty → (frontier D' ∩ frontier D).Nontrivial
    · refine ⟨𝒞, hfin, hcl, hpw𝒞, h𝒞𝓑, h𝒞𝓓, ?_⟩
      rintro Q (rfl | hQ) hQne
      exacts [Or.inl (hcase hQne), hP𝒞 Q hQ hQne]
    obtain ⟨hne, hnt⟩ := Classical.not_imp.1 hcase
    -- The new crosscut also meets the members of `𝓑` finitely often.
    obtain ⟨σ, hσc, hσ𝒞, hσ𝓓, hσ⟩ := hX.exists_crosscut_of_family (𝒞 := 𝓑 ∪ 𝒞) h𝓓 htame hpw
      (h𝓑.union hfin) (fun τ hτ ↦ hτ.elim (fun h ↦ ⟨h𝓑c τ h, h𝓑f τ h⟩) (hcl τ))
      (pairwise_union.2 ⟨h𝓑pw, hpw𝒞, fun B hB τ hτ _ ↦
        ⟨inter_comm τ B ▸ h𝒞𝓑 τ hτ B hB, h𝒞𝓑 τ hτ B hB⟩⟩)
      (fun τ hτ ↦ hτ.elim (h𝓑𝓓 τ) (h𝒞𝓓 τ)) hD hD' hnt hne
    have hσ𝒞' : ∀ τ ∈ 𝒞, (σ ∩ τ).Finite := fun τ hτ ↦ hσ𝒞 τ (Or.inr hτ)
    refine ⟨insert σ 𝒞, hfin.insert σ, ?_, ?_, forall_mem_insert.2
      ⟨fun B hB ↦ hσ𝒞 B (Or.inl hB), h𝒞𝓑⟩, ?_, ?_⟩
    · rintro τ (rfl | hτ)
      exacts [hσc, hcl τ hτ]
    · exact hpw𝒞.insert fun τ hτ _ ↦ ⟨hσ𝒞' τ hτ, inter_comm σ τ ▸ hσ𝒞' τ hτ⟩
    · rintro τ (rfl | hτ)
      exacts [hσ𝓓, h𝒞𝓓 τ hτ]
    · rintro Q (rfl | hQ) hQne
      · exact Or.inr ⟨σ, mem_insert σ 𝒞, hσ⟩
      · refine (hP𝒞 Q hQ hQne).imp_right ?_
        rintro ⟨τ, hτ, h⟩
        exact ⟨τ, mem_insert_of_mem σ hτ, h⟩

end TauCeti
