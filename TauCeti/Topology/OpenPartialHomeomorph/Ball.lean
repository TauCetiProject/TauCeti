/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-!
# Balls of a chart

An open partial homeomorphism `e : M → V` into a pseudometric space pulls the ball of radius `ε`
about `e b` back to the open set `OpenPartialHomeomorph.chartBall e b ε` of `M`, a neighbourhood
of `b` when `b ∈ e.source` and `0 < ε`. When `V` is a seminormed group and the ball lies in the
target of `e`, the map `x ↦ e x - e b` is a homeomorphism of this set with the ball of radius `ε`
about `0` (`OpenPartialHomeomorph.chartBallHomeomorph`). When moreover `V` is a real normed
space and `b ∈ e.source`, straight lines to `e b` contract every map into this set onto the
constant map at `b` (`OpenPartialHomeomorph.chartBallHomotopy`, an instance of
`OpenPartialHomeomorph.starConvexHomotopy` for any star-convex subset of the target), and
scaling `e x - e b` down to `0` contracts the chart ball itself onto `b`
(`OpenPartialHomeomorph.chartBallContraction`), so that, for instance, a local coefficient system
on the chart ball is constant.
-/

public section

open Metric Set

namespace OpenPartialHomeomorph

section PseudoMetricSpace

variable {M V : Type*} [TopologicalSpace M] [PseudoMetricSpace V] (e : OpenPartialHomeomorph M V)

/-- The open set `e.source ∩ e⁻¹(D)`, for the ball `D` about `e b` of radius `ε`. It is a
neighbourhood of `b` when `b ∈ e.source` and `0 < ε` (`OpenPartialHomeomorph.mem_chartBall_self`).
-/
def chartBall (b : M) (ε : ℝ) : Set M :=
  e.source ∩ e ⁻¹' ball (e b) ε

@[simp]
lemma mem_chartBall {b x : M} {ε : ℝ} :
    x ∈ chartBall e b ε ↔ x ∈ e.source ∧ e x ∈ ball (e b) ε :=
  Iff.rfl

@[simp]
lemma isOpen_chartBall (b : M) (ε : ℝ) : IsOpen (chartBall e b ε) :=
  e.isOpen_inter_preimage isOpen_ball

lemma chartBall_subset_source (b : M) (ε : ℝ) : chartBall e b ε ⊆ e.source :=
  inter_subset_left

lemma mem_chartBall_self {b : M} (hb : b ∈ e.source) {ε : ℝ} (hε₀ : 0 < ε) :
    b ∈ chartBall e b ε :=
  ⟨hb, mem_ball_self hε₀⟩

/-- A ball about `e b` inside the target of `e` is the image of the corresponding chart ball. -/
lemma image_chartBall {b : M} {ε : ℝ} (hε : ball (e b) ε ⊆ e.target) :
    e '' chartBall e b ε = ball (e b) ε := by
  rw [chartBall, ← e.symm_image_eq_source_inter_preimage hε]
  exact e.image_symm_image_of_subset_target hε

end PseudoMetricSpace

section SeminormedAddCommGroup

variable {M V : Type*} [TopologicalSpace M] [SeminormedAddCommGroup V]
  (e : OpenPartialHomeomorph M V) {b : M} {ε : ℝ} (hε : ball (e b) ε ⊆ e.target)

include hε in
/-- The chart ball `chartBall e b ε` is homeomorphic to the ball of radius `ε` about `0` through
`x ↦ e x - e b`, when the ball about `e b` lies in the target of `e`. -/
def chartBallHomeomorph : chartBall e b ε ≃ₜ ball (0 : V) ε :=
  (e.transHomeomorph (IsometryEquiv.subRight (e b)).toHomeomorph).homeomorphOfImageSubsetSource
    (e.chartBall_subset_source b ε) <| by
      rw [transHomeomorph_apply, image_comp, image_chartBall e hε]
      simp [IsometryEquiv.image_ball]

@[simp]
lemma coe_chartBallHomeomorph_apply (x : chartBall e b ε) :
    (chartBallHomeomorph e hε x : V) = e x - e b :=
  (rfl)

@[simp]
lemma coe_chartBallHomeomorph_symm_apply (v : ball (0 : V) ε) :
    ((chartBallHomeomorph e hε).symm v : M) = e.symm (v + e b) :=
  (rfl)

/-- The coordinate `x ↦ e x - e b` on `chartBall e b ε` vanishes exactly at `b`. -/
lemma chartBallHomeomorph_eq_zero_iff (hb : b ∈ e.source) (x : chartBall e b ε) :
    (chartBallHomeomorph e hε x : V) = 0 ↔ (x : M) = b := by
  rw [coe_chartBallHomeomorph_apply, sub_eq_zero]
  exact e.injOn.eq_iff (e.chartBall_subset_source b ε x.property) hb

end SeminormedAddCommGroup

section RadialHomeomorph

variable {M V P : Type*} [TopologicalSpace M] [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [PseudoMetricSpace P] [NormedAddTorsor V P] (e : OpenPartialHomeomorph M P) {b : M} {r : ℝ}
  (hr : 0 < r) (hball : ball (e b) r ⊆ e.target)

/-- Radial compression onto the positive-radius coordinate ball `ball (e b) r`, followed by
the inverse chart onto `e.chartBall b r`.

Adapted from [HodgeConjecture, FlattenedSupport](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/FlattenedSupport.lean). -/
noncomputable def chartBallRadialHomeomorph : V ≃ₜ e.chartBall b r :=
  let radial := univBall (e b) r
  (((Homeomorph.setCongr (univBall_source (e b) r)).trans (Homeomorph.Set.univ _)).symm.trans
    radial.toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr (univBall_target (e b) hr)).trans
        (e.homeomorphOfImageSubsetSource (e.chartBall_subset_source b r)
          (e.image_chartBall hball)).symm)

/-- The radial chart-ball homeomorphism is the inverse chart applied to radial compression. -/
@[simp] lemma coe_chartBallRadialHomeomorph_apply (v : V) :
    (chartBallRadialHomeomorph e hr hball v : M) = e.symm (univBall (e b) r v) := by
  unfold chartBallRadialHomeomorph
  rfl

/-- In chart coordinates the radial chart-ball homeomorphism is radial compression. -/
@[simp↓] lemma chartBallRadialHomeomorph_coordinates (v : V) :
    e (chartBallRadialHomeomorph e hr hball v : M) = univBall (e b) r v := by
  rw [coe_chartBallRadialHomeomorph_apply]
  apply e.right_inv
  apply hball
  rw [← univBall_target (e b) hr]
  exact (univBall (e b) r).map_source (by simp)

end RadialHomeomorph

section NormedSpace

variable {X M V : Type*} [TopologicalSpace X] [TopologicalSpace M] [SeminormedAddCommGroup V]
  [NormedSpace ℝ V] (e : OpenPartialHomeomorph M V) {b : M} (hb : b ∈ e.source) {ε : ℝ}
  (hε : ball (e b) ε ⊆ e.target) (hε₀ : 0 < ε)

include hb in
/-- **Maps into a star-convex set of a chart are nullhomotopic.** Let `s ⊆ e.target` be
star-convex about `e b`. A continuous map `g` into the part of the source of `e` lying over `s` is
homotopic to the constant map at `b`, through `(t, x) ↦ e.symm (e b + (1 - t) • (e (g x) - e b))`:
straight lines to `e b` in the chart. -/
def starConvexHomotopy {s : Set V} (hs : StarConvex ℝ (e b) s) (hse : s ⊆ e.target)
    {g : C(X, M)} (hg : ∀ x, g x ∈ e.source ∧ e (g x) ∈ s) :
    g.Homotopy (ContinuousMap.const X b) where
  toFun z := e.symm (e b + (1 - (z.1 : ℝ)) • (e (g z.2) - e b))
  continuous_toFun := by
    have heg : Continuous fun x ↦ e (g x) :=
      e.continuousOn.comp_continuous g.continuous fun x ↦ (hg x).1
    refine e.continuousOn_symm.comp_continuous (continuous_const.add
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
        ((heg.comp continuous_snd).sub continuous_const))) fun z ↦ hse ?_
    exact hs.add_smul_sub_mem (hg z.2).2 (unitInterval.one_sub_nonneg z.1)
      (unitInterval.one_sub_le_one z.1)
  map_zero_left x := by simp [e.left_inv (hg x).1]
  map_one_left x := by simp [e.left_inv hb]

@[simp]
lemma starConvexHomotopy_apply {s : Set V} (hs : StarConvex ℝ (e b) s) (hse : s ⊆ e.target)
    {g : C(X, M)} (hg : ∀ x, g x ∈ e.source ∧ e (g x) ∈ s) (z : unitInterval × X) :
    starConvexHomotopy e hb hs hse hg z = e.symm (e b + (1 - (z.1 : ℝ)) • (e (g z.2) - e b)) :=
  (rfl)

include hb hε in
/-- **Maps into a chart ball are nullhomotopic.** A continuous map `g` into the chart ball
`chartBall e b ε`, for a ball about `e b` inside the target of `e`, is homotopic to the constant
map at `b`, through `(t, x) ↦ e.symm (e b + (1 - t) • (e (g x) - e b))`: straight lines to `e b`
in the chart. This is `OpenPartialHomeomorph.starConvexHomotopy` for the ball. -/
def chartBallHomotopy {g : C(X, M)} (hg : ∀ x, g x ∈ chartBall e b ε) :
    g.Homotopy (ContinuousMap.const X b) :=
  starConvexHomotopy e hb (s := ball (e b) ε) (by
    rcases lt_or_ge 0 ε with hε₀ | hε₀
    · exact (convex_ball _ _).starConvex (mem_ball_self hε₀)
    · rw [ball_eq_empty.2 hε₀]
      exact starConvex_empty _) hε hg

@[simp]
lemma chartBallHomotopy_apply {g : C(X, M)} (hg : ∀ x, g x ∈ chartBall e b ε)
    (z : unitInterval × X) :
    chartBallHomotopy e hb hε hg z = e.symm (e b + (1 - (z.1 : ℝ)) • (e (g z.2) - e b)) :=
  (rfl)

include hb in
/-- **The straight-line contraction of a chart ball onto its centre.** At time `t` it sends `x` to
the point of the chart ball read as `(1 - t) • (e x - e b)` through
`OpenPartialHomeomorph.chartBallHomeomorph`, so it starts at the identity and ends at the constant
map at `b`. -/
def chartBallContraction :
    (ContinuousMap.id (chartBall e b ε)).Homotopy
      (ContinuousMap.const (chartBall e b ε) ⟨b, e.mem_chartBall_self hb hε₀⟩) where
  toFun tx := (chartBallHomeomorph e hε).symm
    ⟨(1 - (tx.1 : ℝ)) • (chartBallHomeomorph e hε tx.2 : V),
      balanced_ball_zero.smul_mem
        (by
          rw [Real.norm_of_nonneg (sub_nonneg.2 tx.1.property.2)]
          exact sub_le_self _ tx.1.property.1)
        (chartBallHomeomorph e hε tx.2).property⟩
  continuous_toFun := (chartBallHomeomorph e hε).symm.continuous.comp <|
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (continuous_subtypeVal.comp ((chartBallHomeomorph e hε).continuous.comp
        continuous_snd))).subtype_mk _
  map_zero_left x := Subtype.ext <| by simp [e.left_inv (e.chartBall_subset_source b ε x.property)]
  map_one_left x := Subtype.ext <| by simp [e.left_inv hb]

@[simp]
lemma coe_chartBallContraction_apply (t : unitInterval) (x : chartBall e b ε) :
    (chartBallContraction e hb hε hε₀ (t, x) : M) = e.symm ((1 - (t : ℝ)) • (e x - e b) + e b) :=
  (rfl)

end NormedSpace

end OpenPartialHomeomorph
