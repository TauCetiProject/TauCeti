/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import TauCeti.Topology.MetricSpace.AsymptoticCone.Topology
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Isometric Euclidean charts of the asymptotic cone

An isometric Euclidean chart expresses the cone radius as distance to a fixed center.
The chart sends each sphere about that center, restricted to the chart source, onto
the corresponding cone radius level in its target.

## References

* B. Kleiner and J. Lott, [Notes on Perelman's papers](https://arxiv.org/abs/math/0605667),
  Theorem 41.2, Case 2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Filter Set
open scoped NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem sub_one_mul_norm_sub_center_sq (x a b : E) (ρ r : ℝ)
    (hr : r - 1 ≠ 0) (hab : ‖b - a‖ ^ 2 = (r - 1) ^ 2 * ρ ^ 2) :
    (r - 1) * ‖x - (a + (-1 / (r - 1)) • (b - a))‖ ^ 2 =
      r * ‖x - a‖ ^ 2 - ‖x - b‖ ^ 2 + r * (r - 1) * ρ ^ 2 := by
  have hdiff : (b - a) - (x - a) = b - x := by abel
  have hcenter : (x - a) - (-1 / (r - 1)) • (b - a) =
      x - (a + (-1 / (r - 1)) • (b - a)) := by abel
  have h := mul_norm_sq_add_mul_norm_sub_sq (a := r) (b := -1)
    (by simpa only [sub_eq_add_neg] using hr) (b - a) (x - a)
  rw [← sub_eq_add_neg, hdiff, norm_sub_rev b x, hcenter, hab] at h
  have hconst : r * (-1) / (r - 1) * ((r - 1) ^ 2 * ρ ^ 2) =
      -(r * (r - 1) * ρ ^ 2) := by
    field_simp
  rw [hconst] at h
  linarith only [h]

variable {X : Type*} [MetricSpace X] {p : X} (hc : RayComparison p)

local notation "Cone" => AsymptoticCone p hc

private theorem exists_asymptoticConeRadius_eq_norm_sub_of_dilation_mem
    (F : OpenPartialHomeomorph E Cone)
    (hF : ∀ x ∈ F.source, ∀ y ∈ F.source, dist (F x) (F y) = dist x y)
    (z : Cone) (hz : z ∈ F.target) {r : ℝ≥0} (hr : r ≠ 1)
    (hzr : asymptoticConeDilation hc r z ∈ F.target) :
    ∃ c : E, ∀ x ∈ F.source, (asymptoticConeRadius hc (F x) : ℝ) = ‖x - c‖ := by
  let a := F.symm z
  let b := F.symm (asymptoticConeDilation hc r z)
  have hr' : (r : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hr (NNReal.coe_injective h)
  have hdist {x : E} (hx : x ∈ F.source) {y : Cone} (hy : y ∈ F.target) :
      dist (F x) y = ‖x - F.symm y‖ := by
    rw [← dist_eq_norm, ← hF x hx _ (F.map_target hy), F.right_inv hy]
  have hab : ‖b - a‖ ^ 2 = ((r : ℝ) - 1) ^ 2 * (asymptoticConeRadius hc z : ℝ) ^ 2 := by
    rw [← hdist (F.map_target hzr) hz, F.right_inv hzr]
    have hd := dist_asymptoticConeDilation_same_point hc r 1 z
    rw [asymptoticConeDilation_one, NNReal.coe_one] at hd
    rw [hd, mul_pow, sq_abs]
  refine ⟨a + (-1 / ((r : ℝ) - 1)) • (b - a), fun x hx ↦ ?_⟩
  have h := sub_one_mul_asymptoticConeRadius_sq hc z r (F x)
  rw [hdist hx hz, hdist hx hzr] at h
  have hcomplete := sub_one_mul_norm_sub_center_sq x a b _ _ hr' hab
  have hsq := mul_left_cancel₀ hr' (h.trans hcomplete.symm)
  exact (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp hsq

/-- A distance-preserving Euclidean chart represents the cone radius as distance to a fixed
Euclidean center, including charts whose source is empty or whose target consists of the vertex. -/
theorem exists_asymptoticConeRadius_eq_norm_sub
    (F : OpenPartialHomeomorph E Cone)
    (hF : ∀ x ∈ F.source, ∀ y ∈ F.source, dist (F x) (F y) = dist x y) :
    ∃ c : E, ∀ x ∈ F.source, (asymptoticConeRadius hc (F x) : ℝ) = ‖x - c‖ := by
  by_cases ht : ∃ z ∈ F.target, 0 < asymptoticConeRadius hc z
  · obtain ⟨z, hz, _⟩ := ht
    have hD : Continuous (fun r : ℝ≥0 ↦ asymptoticConeDilation hc r z) :=
      (continuous_asymptoticConeDilation hc).comp (continuous_id.prodMk continuous_const)
    have h₁ : asymptoticConeDilation hc (1 : ℝ≥0) z ∈ F.target := by
      simpa only [asymptoticConeDilation_one] using hz
    have hmem : ∀ᶠ r in 𝓝[≠] (1 : ℝ≥0), asymptoticConeDilation hc r z ∈ F.target :=
      ((hD.tendsto 1).eventually (F.open_target.mem_nhds h₁)).filter_mono nhdsWithin_le_nhds
    obtain ⟨r, hr, hrF⟩ := (eventually_mem_nhdsWithin.and hmem).exists
    exact exists_asymptoticConeRadius_eq_norm_sub_of_dilation_mem hc F hF z hz
      (mem_compl_singleton_iff.mp hr) hrF
  · by_cases hn : F.target.Nonempty
    · obtain ⟨z, hz⟩ := hn
      obtain ⟨⟨_, l⟩, _⟩ := surjective_asymptoticConeProjection hc z
      have : Nonempty (AsymptoticLink p hc) := ⟨l⟩
      have hz₀ : asymptoticConeRadius hc z = 0 :=
        le_antisymm (le_of_not_gt fun h ↦ ht ⟨z, hz, h⟩) zero_le
      have hv := (asymptoticConeRadius_eq_zero_iff hc z).mp hz₀
      refine ⟨F.symm z, fun x hx ↦ ?_⟩
      rw [← dist_eq_norm, ← hF x hx _ (F.map_target hz),
        F.right_inv hz, hv, dist_asymptoticConeVertex]
    · exact ⟨0, fun x hx ↦ (hn ⟨F x, F.map_source hx⟩).elim⟩

/-- A distance-preserving Euclidean chart sends the part of each sphere in its source
onto the corresponding radius level in its target. One center works at every radius. -/
theorem exists_image_source_inter_sphere_eq_target_inter_radius
    (F : OpenPartialHomeomorph E Cone)
    (hF : ∀ x ∈ F.source, ∀ y ∈ F.source, dist (F x) (F y) = dist x y) :
    ∃ c : E, ∀ ρ : ℝ≥0, F '' (F.source ∩ Metric.sphere c (ρ : ℝ)) =
      F.target ∩ {y | asymptoticConeRadius hc y = ρ} := by
  obtain ⟨c, hc'⟩ := exists_asymptoticConeRadius_eq_norm_sub hc F hF
  refine ⟨c, fun ρ ↦ ?_⟩
  have hImage : F.IsImage (Metric.sphere c (ρ : ℝ)) {y | asymptoticConeRadius hc y = ρ} := by
    intro x hx
    rw [mem_ofPred_eq, Metric.mem_sphere, dist_eq_norm, ← hc' x hx]
    exact NNReal.coe_injective.eq_iff.symm
  exact hImage.image_eq

end TauCeti
