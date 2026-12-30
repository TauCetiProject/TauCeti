/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.Equicontinuity
public import TauCeti.Topology.PathSpace.Moore
import TauCeti.Topology.UniformSpace.Equicontinuity

/-!
# Equicontinuous families of Moore paths

Let `p : Z → MoorePath X` be a family of Moore paths in a uniform space, for instance the evaluation
of a compactified moduli space of trajectories into paths. To prove that `p` is continuous one has
to control `p z t` jointly in `z` and `t`. If the family is equicontinuous in the time, it is enough
that the lengths are continuous and that, for a dense set of times `t`, the points `p z t` depend
continuously on `z` (`TauCeti.MoorePath.continuous_of_equicontinuous`).

Uniform equicontinuity can be checked on the times strictly between `0` and the length
(`TauCeti.MoorePath.uniformEquicontinuous_of_forall_Ioo`), where a path parametrized by a level
function is given by the trajectory itself, and it passes to concatenations
(`TauCeti.MoorePath.uniformEquicontinuous_trans`), such as the paths of broken trajectories.

## Main results

* `TauCeti.MoorePath.continuous_of_equicontinuous`: an equicontinuous family of Moore paths is
  continuous as soon as its lengths and its points at a dense set of times are.
* `TauCeti.MoorePath.uniformEquicontinuous_of_forall_Ioo`: uniform equicontinuity only has to be
  checked at interior times.
* `TauCeti.MoorePath.uniformEquicontinuous_trans`: concatenations of uniformly equicontinuous
  families are uniformly equicontinuous.
-/

public section

open Filter Set Topology Uniformity
open scoped NNReal

namespace TauCeti.MoorePath

variable {ι X Z : Type*} [UniformSpace X]

/-- **Equicontinuous families of Moore paths are continuous if they are pointwise continuous at a
dense set of times.** Let `p z` be Moore paths in a uniform space, equicontinuous in the time, whose
lengths depend continuously on `z`. If the points `p z t` depend continuously on `z` for all `t` in
a dense set of times, then `p` is continuous. -/
theorem continuous_of_equicontinuous [TopologicalSpace Z] {p : Z → MoorePath X}
    (hlen : Continuous fun z ↦ (p z).length) (hp : Equicontinuous fun z ↦ ⇑(p z))
    (hdense : Dense {t | Continuous fun z ↦ p z t}) : Continuous p := by
  -- The times at which the points are continuous at `z₀` form a closed set.
  have hc (t : ℝ≥0) : Continuous fun z ↦ p z t := continuous_iff_continuousAt.2 fun z₀ ↦
    closure_minimal (s := {t | Continuous fun z ↦ p z t}) (fun _ hs ↦ hs.tendsto z₀)
      (hp.isClosed_setOfPred_tendsto (p z₀).continuous) (hdense t)
  refine continuous_iff.2 ⟨hlen, continuousOn_univ.1 ?_⟩
  rw [← univ_prod_univ]
  exact Equicontinuous.continuousOn_uncurry (hp.comp _) fun t ↦ (hc t).continuousOn

private theorem dist_min_min_le (s t L : ℝ≥0) : dist (min s L) (min t L) ≤ dist s t := by
  simpa [NNReal.dist_eq] using abs_min_sub_min_le_max (s : ℝ) L t L

private theorem dist_tsub_tsub_le (s t L : ℝ≥0) : dist (s - L) (t - L) ≤ dist s t := by
  simpa [NNReal.dist_eq, NNReal.coe_sub_def] using abs_max_sub_max_le_max ((s : ℝ) - L) 0 (t - L) 0

/-- **Uniform equicontinuity of Moore paths is checked at interior times.** If for every entourage
`U` there is `δ > 0` such that `(p i s, p i t) ∈ U` for all `i` and all times `s` and `t` strictly
between `0` and the length of `p i` with `|s - t| < δ`, then the Moore paths `p i` are uniformly
equicontinuous. -/
theorem uniformEquicontinuous_of_forall_Ioo {p : ι → MoorePath X}
    (h : ∀ U ∈ 𝓤 X, ∃ δ > 0, ∀ i, ∀ s ∈ Ioo 0 (p i).length, ∀ t ∈ Ioo 0 (p i).length,
      dist s t < δ → (p i s, p i t) ∈ U) : UniformEquicontinuous fun i ↦ ⇑(p i) := by
  refine uniformity_hasBasis_closed.uniformEquicontinuous_iff_right.2 fun U ⟨hU, hUc⟩ ↦ ?_
  obtain ⟨δ, hδ, hδU⟩ := h U hU
  filter_upwards [Metric.dist_mem_uniformity hδ] with ⟨s, t⟩ hst i
  -- Both times may be stopped at the length `L`, and then moved towards `L / 2` by a homothety.
  rw [← apply_min_length, ← (p i).apply_min_length t]
  set L := (p i).length
  rcases eq_or_ne L 0 with hL | hL
  · simp only [hL, min_zero]
    exact mem_uniformity_of_eq hU rfl
  have hL' : (0 : ℝ) < L := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hL)
  let m (r : ℝ) (a : ℝ≥0) : ℝ := (1 - r) * min a L + r * (L / 2)
  have hlim (a : ℝ≥0) : Tendsto (fun r ↦ p i (m r a).toNNReal) (𝓝[>] 0) (𝓝 (p i (min a L))) := by
    have hc : Continuous fun r ↦ p i (m r a).toNNReal := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [m, ← NNReal.coe_min] using this
  refine hUc.mem_of_tendsto ((hlim s).prodMk_nhds (hlim t)) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
  have hm (a : ℝ≥0) : m r a ∈ Ioo (0 : ℝ) L := by
    have h₀ : (0 : ℝ) ≤ (min a L : ℝ≥0) := NNReal.coe_nonneg _
    have h₁ : ((min a L : ℝ≥0) : ℝ) ≤ L := NNReal.coe_le_coe.2 (min_le_right _ _)
    constructor <;> simp only [m] <;> nlinarith [hr.1, hr.2]
  have hm' (a : ℝ≥0) : (m r a).toNNReal ∈ Ioo 0 L :=
    ⟨Real.toNNReal_pos.2 (hm a).1, Real.toNNReal_lt_iff_lt_coe (hm a).1.le |>.2 (hm a).2⟩
  refine hδU i _ (hm' s) _ (hm' t) ?_
  refine lt_of_le_of_lt ?_ ((dist_min_min_le s t L).trans_lt hst)
  rw [NNReal.dist_eq, NNReal.dist_eq, Real.coe_toNNReal _ (hm s).1.le,
    Real.coe_toNNReal _ (hm t).1.le, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
    abs_of_pos (sub_pos.2 hr.2)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hr.1])

/-- **Concatenations of uniformly equicontinuous families of Moore paths are uniformly
equicontinuous.** -/
theorem uniformEquicontinuous_trans {p q : ι → MoorePath X}
    (h : ∀ i, (p i).target = (q i).source) (hp : UniformEquicontinuous fun i ↦ ⇑(p i))
    (hq : UniformEquicontinuous fun i ↦ ⇑(q i)) :
    UniformEquicontinuous fun i ↦ ⇑((p i).trans (q i) (h i)) := by
  intro U hU
  obtain ⟨V, hV, hVU⟩ := comp_mem_uniformity_sets hU
  obtain ⟨δ, hδ, hpδ⟩ := Metric.mem_uniformity_dist.1 (hp V hV)
  obtain ⟨ε, hε, hqε⟩ := Metric.mem_uniformity_dist.1 (hq V hV)
  filter_upwards [Metric.dist_mem_uniformity (lt_min hδ hε)] with ⟨s, t⟩ hst i
  set L := (p i).length
  -- The first paths are close at the times stopped at `L`, the second ones after the time `L`.
  have h₁ : (p i (min s L), p i (min t L)) ∈ V :=
    hpδ ((dist_min_min_le s t L).trans_lt (lt_min_iff.1 hst).1) i
  have h₂ : (q i (s - L), q i (t - L)) ∈ V :=
    hqε ((dist_tsub_tsub_le s t L).trans_lt (lt_min_iff.1 hst).2) i
  have hL : p i L = q i 0 := by rw [← target_def, h, source_def]
  refine hVU ?_
  rcases le_total s L with hs | hs <;> rcases le_total t L with ht | ht
  · rw [trans_apply_of_le _ _ _ hs, trans_apply_of_le _ _ _ ht]
    exact ⟨p i t, by simpa only [min_eq_left hs, min_eq_left ht] using h₁, refl_mem_uniformity hV⟩
  · rw [trans_apply_of_le _ _ _ hs, trans_apply_of_length_le _ _ _ ht]
    rw [min_eq_left hs, min_eq_right ht] at h₁
    rw [tsub_eq_zero_of_le hs, ← hL] at h₂
    exact ⟨p i L, h₁, h₂⟩
  · rw [trans_apply_of_length_le _ _ _ hs, trans_apply_of_le _ _ _ ht]
    rw [min_eq_right hs, min_eq_left ht] at h₁
    rw [tsub_eq_zero_of_le ht, ← hL] at h₂
    exact ⟨p i L, h₂, h₁⟩
  · rw [trans_apply_of_length_le _ _ _ hs, trans_apply_of_length_le _ _ _ ht]
    exact ⟨_, h₂, refl_mem_uniformity hV⟩

end TauCeti.MoorePath
