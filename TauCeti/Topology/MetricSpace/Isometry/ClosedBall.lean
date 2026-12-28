/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Topology.Compactness.Compact

/-!
# Isometries from cofinal closed balls

An isometry preserving the centers of each of a cofinal family of closed balls gives an
isometry of the ambient metric spaces if one space is proper. The isometries of the balls
need not agree on overlaps.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Section 5.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Metric
open scoped Topology

namespace TauCeti

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {x : X} {y : Y}
  {R : ℕ → ℝ}

/-- Extend the ball isometry by the mark for arguments outside its domain. -/
private noncomputable abbrev extendBallIsometry
    (e : ∀ i, closedBall x (R i) ≃ᵢ closedBall y (R i)) (i : ℕ) (a : X) : Y :=
  Function.extend Subtype.val (fun z ↦ (e i z : Y)) (fun _ ↦ y) a

private theorem exists_tendsto_extendBallIsometry [ProperSpace Y]
    (hR₀ : ∀ i, 0 ≤ R i) (hR : Tendsto R atTop atTop)
    (e : ∀ i, closedBall x (R i) ≃ᵢ closedBall y (R i))
    (he : ∀ i, e i ⟨x, mem_closedBall_self (hR₀ i)⟩ = ⟨y, mem_closedBall_self (hR₀ i)⟩)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (a : X) :
    ∃ b, Tendsto (fun i ↦ extendBallIsometry e i a) (U : Filter ℕ) (𝓝 b) := by
  have hmem : ∀ᶠ i in (U : Filter ℕ), extendBallIsometry e i a ∈ closedBall y (dist a x) := by
    filter_upwards [hU (hR.eventually_ge_atTop (dist a x))] with i hi
    let a' : closedBall x (R i) := ⟨a, mem_closedBall.mpr hi⟩
    rw [extendBallIsometry, Subtype.val_injective.extend_apply _ _ a', mem_closedBall]
    have hdist := (e i).dist_eq a' ⟨x, mem_closedBall_self (hR₀ i)⟩
    exact le_of_eq (by simpa only [he i, Subtype.dist_eq] using hdist)
  obtain ⟨b, _, hb⟩ := (isCompact_closedBall y (dist a x)).exists_tendsto_of_eventually_mem hmem
  exact ⟨b, hb⟩

private theorem dist_extendBallIsometry_eq_dist_symm_eventually
    (hR : Tendsto R atTop atTop) (e : ∀ i, closedBall x (R i) ≃ᵢ closedBall y (R i))
    (a : X) (b : Y) : ∀ᶠ i in atTop,
      dist (extendBallIsometry e i a) b =
        dist a (extendBallIsometry (fun j ↦ (e j).symm) i b) := by
  filter_upwards [hR.eventually_ge_atTop (dist a x),
    hR.eventually_ge_atTop (dist b y)] with i ha hb
  let a' : closedBall x (R i) := ⟨a, mem_closedBall.mpr ha⟩
  let b' : closedBall y (R i) := ⟨b, mem_closedBall.mpr hb⟩
  unfold extendBallIsometry
  rw [Subtype.val_injective.extend_apply _ _ a', Subtype.val_injective.extend_apply _ _ b']
  simpa only [IsometryEquiv.apply_symm_apply, Subtype.dist_eq] using
    (e i).dist_eq a' ((e i).symm b')

/-- Metric spaces are isometric by a center-preserving map if their closed balls at cofinal
radii are isometric by center-preserving maps and the target space is proper. No compatibility
of the ball maps is required. -/
theorem exists_isometryEquiv_of_cofinal_closedBall_isometryEquiv [ProperSpace Y]
    (hR₀ : ∀ i, 0 ≤ R i) (hR : Tendsto R atTop atTop)
    (h : ∀ i, ∃ e : closedBall x (R i) ≃ᵢ closedBall y (R i),
      e ⟨x, mem_closedBall_self (hR₀ i)⟩ = ⟨y, mem_closedBall_self (hR₀ i)⟩) :
    ∃ e : X ≃ᵢ Y, e x = y := by
  choose e he using h
  let : ProperSpace X := ProperSpace.of_seq_closedBall hR (.of_forall fun i ↦
    isCompact_iff_compactSpace.mpr (e i).symm.toHomeomorph.compactSpace)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  choose f hf using exists_tendsto_extendBallIsometry hR₀ hR e he U hU
  have he' (i : ℕ) : (e i).symm ⟨y, mem_closedBall_self (hR₀ i)⟩ =
      ⟨x, mem_closedBall_self (hR₀ i)⟩ := by rw [← he i, IsometryEquiv.symm_apply_apply]
  choose g hg using exists_tendsto_extendBallIsometry hR₀ hR (fun i ↦ (e i).symm) he' U hU
  have hfg (a : X) (b : Y) : dist (f a) b = dist a (g b) := by
    have hd : ∀ᶠ i in (U : Filter ℕ), dist a (extendBallIsometry (fun j ↦ (e j).symm) i b) =
        dist (extendBallIsometry e i a) b := by
      filter_upwards [hU (dist_extendBallIsometry_eq_dist_symm_eventually hR e a b)] with i hi
      exact hi.symm
    exact tendsto_nhds_unique ((hf a).dist tendsto_const_nhds)
      ((tendsto_const_nhds.dist (hg b)).congr' hd)
  have hgf (a : X) : g (f a) = a :=
    (dist_eq_zero.mp ((hfg a (f a)).symm.trans (dist_self _))).symm
  have hisom : Isometry f := Isometry.of_dist_eq fun a b ↦ by rw [hfg, hgf]
  have hright (b : Y) : f (g b) = b := dist_eq_zero.mp ((hfg (g b) b).trans (dist_self _))
  have hmark (i : ℕ) : extendBallIsometry e i x = y := by
    let x' : closedBall x (R i) := ⟨x, mem_closedBall_self (hR₀ i)⟩
    rw [extendBallIsometry, Subtype.val_injective.extend_apply _ _ x', he i]
  have hfx : f x = y := tendsto_nhds_unique (hf x)
    (tendsto_const_nhds.congr' (.of_forall fun i ↦ (hmark i).symm))
  exact ⟨IsometryEquiv.mk' f g hright hisom, hfx⟩

end TauCeti
