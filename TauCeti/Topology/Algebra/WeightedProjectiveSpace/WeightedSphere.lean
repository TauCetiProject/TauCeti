/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.Algebra.WeightedProjectiveSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Positive real scalings onto a weighted sphere

Let `W : ι → ℕ` be a finite family of positive weights. For a vector `v : ι → ℂ` and `t : ℝ`,
`TauCeti.scaledWeightedNormSq W v t` is the weighted norm `∑ i, W i (t ^ W i)² |v_i|²` of the
weighted scaling of `v` by the real number `t`. For a nonzero vector it is strictly increasing in
`t ≥ 0`, vanishes at `0` and is unbounded, so for every `b > 0` exactly one `t > 0` puts the
weighted scaling of `v` on the weighted sphere `∑ i, W i |z_i|² = b`
(`TauCeti.existsUnique_pos_scaledWeightedNormSq_eq`). This scaling
(`TauCeti.weightedSphereScale`) depends continuously on `v`
(`TauCeti.continuous_weightedSphereScale`). Every weighted line of `ℂ^ι` therefore meets the
weighted sphere, in an orbit of the circle acting with the weights `W`, which is how complex
weighted projective spaces arise as symplectic quotients.

## Main definitions

* `TauCeti.scaledWeightedNormSq W v t`: the weighted norm of the weighted scaling of `v` by `t`.
* `TauCeti.weightedSphereScale hW hb v`: the positive real scaling of a nonzero vector `v` onto
  the weighted sphere `∑ i, W i |z_i|² = b`.

## Main results

* `TauCeti.existsUnique_pos_scaledWeightedNormSq_eq`: each nonzero vector has exactly one positive
  real scaling on each weighted sphere.
* `TauCeti.continuous_weightedSphereScale`: that scaling depends continuously on the vector.
* `TauCeti.scaledWeightedNormSq_weightedScale`: a weighted scaling by `c` changes the real scaling
  parameter by `‖c‖`.
-/

public section

open Set Filter Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] {W : ι → ℕ} {b : ℝ}

/-- The weighted norm `∑ i, W i (t ^ W i)² |v_i|²` of the weighted scaling of `v : ι → ℂ` by the
real number `t`. -/
noncomputable def scaledWeightedNormSq (W : ι → ℕ) (v : ι → ℂ) (t : ℝ) : ℝ :=
  ∑ i, (W i : ℝ) * (t ^ W i) ^ 2 * ‖v i‖ ^ 2

theorem scaledWeightedNormSq_def (W : ι → ℕ) (v : ι → ℂ) (t : ℝ) :
    scaledWeightedNormSq W v t = ∑ i, (W i : ℝ) * (t ^ W i) ^ 2 * ‖v i‖ ^ 2 := by
  rw [scaledWeightedNormSq]

private theorem continuous_scaledWeightedNormSq_left (t : ℝ) :
    Continuous fun v : ι → ℂ ↦ scaledWeightedNormSq W v t := by
  simp only [scaledWeightedNormSq_def]
  fun_prop

private theorem continuous_scaledWeightedNormSq_right (v : ι → ℂ) :
    Continuous (scaledWeightedNormSq W v) := by
  simp only [funext (scaledWeightedNormSq_def W v)]
  fun_prop

@[simp]
theorem scaledWeightedNormSq_zero (v : ι → ℂ) : scaledWeightedNormSq W v 0 = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases eq_or_ne (W i) 0 with h | h <;> simp [h]

/-- If `v` has a nonzero coordinate of positive weight, the weighted norm of its real scaling by
`t` is strictly increasing in `t ≥ 0`. -/
theorem strictMonoOn_scaledWeightedNormSq {v : ι → ℂ} {i : ι} (hW : W i ≠ 0) (hi : v i ≠ 0) :
    StrictMonoOn (scaledWeightedNormSq W v) (Ici 0) := by
  intro r hr s _ hrs
  have hr : 0 ≤ r := hr
  rw [scaledWeightedNormSq_def, scaledWeightedNormSq_def]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · have := pow_nonneg hr (W j)
    gcongr
  have hpow : r ^ W i < s ^ W i := pow_lt_pow_left₀ hrs hr hW
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hpow (pow_nonneg hr _) two_ne_zero) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hW)))
    (pow_pos (norm_pos_iff.2 hi) 2)

/-- For positive weights and a nonzero vector, the weighted norm of its real scaling by `t` is
strictly increasing in `t ≥ 0`. -/
theorem strictMonoOn_scaledWeightedNormSq_of_ne_zero (hW : ∀ i, W i ≠ 0) {v : ι → ℂ}
    (hv : v ≠ 0) : StrictMonoOn (scaledWeightedNormSq W v) (Ici 0) :=
  have hi := (Function.ne_iff.1 hv).choose_spec
  strictMonoOn_scaledWeightedNormSq (hW _) hi

/-- For `t ≥ 1` the weighted norm of the real scaling of `v` by `t` is at least `t²` times the
weighted norm of `v`. -/
private theorem mul_scaledWeightedNormSq_one_le (v : ι → ℂ) {t : ℝ} (ht : 1 ≤ t) :
    t ^ 2 * scaledWeightedNormSq W v 1 ≤ scaledWeightedNormSq W v t := by
  rw [scaledWeightedNormSq_def, scaledWeightedNormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases eq_or_ne (W i) 0 with hW | hW
  · simp [hW]
  have h : t ≤ t ^ W i := le_self_pow₀ ht hW
  simp only [one_pow, mul_one]
  have : t ^ 2 ≤ (t ^ W i) ^ 2 := by gcongr
  nlinarith [sq_nonneg ‖v i‖, (Nat.cast_nonneg (W i) : (0 : ℝ) ≤ _),
    mul_nonneg (Nat.cast_nonneg (W i) : (0 : ℝ) ≤ _) (sq_nonneg ‖v i‖)]

private theorem scaledWeightedNormSq_one_pos (hW : ∀ i, W i ≠ 0) {v : ι → ℂ} (hv : v ≠ 0) :
    0 < scaledWeightedNormSq W v 1 := by
  rw [← scaledWeightedNormSq_zero v]
  exact strictMonoOn_scaledWeightedNormSq_of_ne_zero hW hv (mem_Ici.2 le_rfl)
    (mem_Ici.2 zero_le_one) one_pos

/-- **Each nonzero vector has exactly one positive real scaling on a weighted sphere.** For a
finite family of positive weights `W`, a nonzero vector `v : ι → ℂ` and `b > 0`, there is exactly
one `t > 0` with `∑ i, W i (t ^ W i)² |v_i|² = b`. -/
theorem existsUnique_pos_scaledWeightedNormSq_eq (hW : ∀ i, W i ≠ 0) (hb : 0 < b)
    {v : ι → ℂ} (hv : v ≠ 0) :
    ∃! t : ℝ, 0 < t ∧ scaledWeightedNormSq W v t = b := by
  have hS := scaledWeightedNormSq_one_pos hW hv
  -- Scaling by `R = max 1 (b / S)` overshoots the sphere, since `R² S ≥ R S ≥ b`.
  set R := max 1 (b / scaledWeightedNormSq W v 1)
  have hR : 1 ≤ R := le_max_left _ _
  have hRS : b ≤ scaledWeightedNormSq W v R := by
    refine le_trans ?_ (mul_scaledWeightedNormSq_one_le v hR)
    have h1 : b / scaledWeightedNormSq W v 1 * scaledWeightedNormSq W v 1 ≤
        R * scaledWeightedNormSq W v 1 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hS.le
    rw [div_mul_cancel₀ _ hS.ne'] at h1
    nlinarith
  obtain ⟨t, ⟨ht₀, -⟩, ht⟩ := intermediate_value_Icc (zero_le_one.trans hR)
    (continuous_scaledWeightedNormSq_right v).continuousOn
    ⟨by rw [scaledWeightedNormSq_zero]; exact hb.le, hRS⟩
  have htpos : 0 < t := by
    refine ht₀.lt_of_ne fun h ↦ ?_
    rw [← h, scaledWeightedNormSq_zero] at ht
    linarith
  refine ⟨t, ⟨htpos, ht⟩, fun t' ⟨ht', ht'eq⟩ ↦ ?_⟩
  exact (strictMonoOn_scaledWeightedNormSq_of_ne_zero hW hv).injOn ht'.le htpos.le
    (ht'eq.trans ht.symm)

/-- The weighted norm of a weighted scaling of `v` by `c` is that of the real scaling of `v` by
`‖c‖`. -/
theorem scaledWeightedNormSq_weightedScale (c : ℂˣ) (v : ι → ℂ) (t : ℝ) :
    scaledWeightedNormSq W (weightedScale W c v) t = scaledWeightedNormSq W v (t * ‖(c : ℂ)‖) := by
  rw [scaledWeightedNormSq_def, scaledWeightedNormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedScale_apply, norm_mul, norm_pow]
  ring

/-- The positive real scaling of a nonzero vector `v` onto the weighted sphere
`∑ i, W i |z_i|² = b`: the unique `t > 0` with `∑ i, W i (t ^ W i)² |v_i|² = b`. -/
noncomputable def weightedSphereScale (hW : ∀ i, W i ≠ 0) (hb : 0 < b)
    (v : {v : ι → ℂ // v ≠ 0}) : ℝ :=
  (existsUnique_pos_scaledWeightedNormSq_eq hW hb v.property).exists.choose

theorem weightedSphereScale_pos (hW : ∀ i, W i ≠ 0) (hb : 0 < b) (v : {v : ι → ℂ // v ≠ 0}) :
    0 < weightedSphereScale hW hb v :=
  (existsUnique_pos_scaledWeightedNormSq_eq hW hb v.property).exists.choose_spec.1

@[simp]
theorem scaledWeightedNormSq_weightedSphereScale (hW : ∀ i, W i ≠ 0) (hb : 0 < b)
    (v : {v : ι → ℂ // v ≠ 0}) : scaledWeightedNormSq W v (weightedSphereScale hW hb v) = b :=
  (existsUnique_pos_scaledWeightedNormSq_eq hW hb v.property).exists.choose_spec.2

/-- The positive real scaling onto the weighted sphere is the only positive solution of its
defining equation. -/
theorem weightedSphereScale_eq (hW : ∀ i, W i ≠ 0) (hb : 0 < b) (v : {v : ι → ℂ // v ≠ 0})
    {t : ℝ} (ht : 0 < t) (htv : scaledWeightedNormSq W v t = b) :
    weightedSphereScale hW hb v = t :=
  (existsUnique_pos_scaledWeightedNormSq_eq hW hb v.property).unique
    ⟨weightedSphereScale_pos hW hb v, scaledWeightedNormSq_weightedSphereScale hW hb v⟩ ⟨ht, htv⟩

/-- The positive real scaling onto the weighted sphere depends continuously on the vector: it is
the root of a family of strictly increasing functions depending continuously on the vector. -/
theorem continuous_weightedSphereScale (hW : ∀ i, W i ≠ 0) (hb : 0 < b) :
    Continuous (weightedSphereScale (ι := ι) hW hb) := by
  refine continuous_iff_continuousAt.2 fun v₀ ↦ tendsto_order.2 ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · -- Below the root of `v₀` the weighted norm is less than `b`, and stays so nearby.
    rcases lt_or_ge l 0 with hl₀ | hl₀
    · exact Eventually.of_forall fun v ↦ hl₀.trans (weightedSphereScale_pos hW hb v)
    have hlt : scaledWeightedNormSq W v₀ l < b := by
      rw [← scaledWeightedNormSq_weightedSphereScale hW hb v₀]
      exact strictMonoOn_scaledWeightedNormSq_of_ne_zero hW v₀.property hl₀
        (weightedSphereScale_pos hW hb v₀).le hl
    filter_upwards [((continuous_scaledWeightedNormSq_left l).comp continuous_subtypeVal)
      |>.continuousAt.eventually (gt_mem_nhds hlt)] with v hv
    by_contra! hle
    have := (strictMonoOn_scaledWeightedNormSq_of_ne_zero hW v.property).monotoneOn
      (weightedSphereScale_pos hW hb v).le hl₀ hle
    rw [scaledWeightedNormSq_weightedSphereScale] at this
    exact (this.trans_lt hv).false
  · -- Above the root of `v₀` the weighted norm is greater than `b`, and stays so nearby.
    have hu₀ : 0 ≤ u := (weightedSphereScale_pos hW hb v₀).le.trans hu.le
    have hgt : b < scaledWeightedNormSq W v₀ u := by
      rw [← scaledWeightedNormSq_weightedSphereScale hW hb v₀]
      exact strictMonoOn_scaledWeightedNormSq_of_ne_zero hW v₀.property
        (weightedSphereScale_pos hW hb v₀).le hu₀ hu
    filter_upwards [((continuous_scaledWeightedNormSq_left u).comp continuous_subtypeVal)
      |>.continuousAt.eventually (lt_mem_nhds hgt)] with v hv
    by_contra! hle
    have := (strictMonoOn_scaledWeightedNormSq_of_ne_zero hW v.property).monotoneOn hu₀
      (weightedSphereScale_pos hW hb v).le hle
    rw [scaledWeightedNormSq_weightedSphereScale] at this
    exact (hv.trans_le this).false

end TauCeti
