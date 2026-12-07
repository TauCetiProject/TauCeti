/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.LocallyConvex.WeakOperatorTopology
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Unilateral shifts on null sequences

On `C₀(ℕ, E)`, the right shift prepends a zero and the left shift drops the first coordinate.
At every power the left shift is a left inverse to the right shift. Composing in the other
order gives the coordinate projection onto the tail.

The powers of the left shift and the tail projections converge strongly to zero. For real and
complex scalar sequences, the powers of the right shift converge weakly to zero in the operator
topology by the series pairing of `ZeroAtInftyContinuousMap.dualEquiv`. The product that equals
the identity thus gives a counterexample to joint weak operator continuity of composition.

The coordinate API follows the conventions of the unilateral shifts on `lp` in
`TauCeti.Analysis.Normed.Lp.Shift`.
-/

public section

open ContinuousLinearMap Filter Set Topology
open scoped ZeroAtInfty

namespace ZeroAtInftyContinuousMap

section Shifts

variable (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- The unilateral right shift inserts zero at the start of a null sequence. -/
noncomputable def rightShift : C₀(ℕ, E) →L[𝕜] C₀(ℕ, E) :=
  LinearMap.mkContinuous
    { toFun := cons 0
      map_add' f g := by simpa only [zero_add] using cons_add (0 : E) 0 f g
      map_smul' a f := by simpa only [RingHom.id_apply, smul_zero] using cons_smul a (0 : E) f }
    1 fun f ↦ by simp

/-- The unilateral left shift drops the first coordinate of a null sequence. -/
noncomputable def leftShift : C₀(ℕ, E) →L[𝕜] C₀(ℕ, E) :=
  let succ : CocompactMap ℕ ℕ :=
    ⟨⟨Nat.succ, continuous_of_discreteTopology⟩,
      by simpa only [cocompact_eq_atTop] using tendsto_add_atTop_nat 1⟩
  (compLinearMap (R := 𝕜) succ).mkContinuous 1 fun f ↦ by
    simp only [one_mul]
    exact (norm_le (norm_nonneg f)).2 fun n ↦ norm_coe_le_norm f (n + 1)

variable {𝕜 E}

/-- The right shift inserts zero in coordinate zero. -/
@[simp]
theorem rightShift_apply_zero (f : C₀(ℕ, E)) : rightShift 𝕜 E f 0 = 0 := by
  exact cons_apply_zero 0 f

/-- The right shift places coordinate `n` in coordinate `n + 1`. -/
@[simp]
theorem rightShift_apply_succ (f : C₀(ℕ, E)) (n : ℕ) :
    rightShift 𝕜 E f (n + 1) = f n := by
  exact cons_apply_succ 0 f n

/-- The left shift reads coordinate `n + 1` at coordinate `n`. -/
@[simp]
theorem leftShift_apply (f : C₀(ℕ, E)) (n : ℕ) :
    leftShift 𝕜 E f n = f (n + 1) := (rfl)

variable (𝕜 E)

/-- The powers of the left shift undo the corresponding powers of the right shift. -/
@[simp]
theorem leftShift_pow_mul_rightShift_pow (m : ℕ) :
    leftShift 𝕜 E ^ m * rightShift 𝕜 E ^ m = 1 :=
  pow_mul_pow_eq_one m (by ext f n; simp)

variable {𝕜 E}

/-- The `m`-th left-shift power reads coordinate `n + m` at coordinate `n`. -/
@[simp]
theorem leftShift_pow_apply (m : ℕ) (f : C₀(ℕ, E)) (n : ℕ) :
    (leftShift 𝕜 E ^ m) f n = f (n + m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      leftShift_apply, ih, Nat.add_right_comm, Nat.add_assoc]

/-- The `m`-th right-shift power vanishes in the first `m` coordinates. -/
theorem rightShift_pow_apply_of_lt {m n : ℕ} (hn : n < m) (f : C₀(ℕ, E)) :
    (rightShift 𝕜 E ^ m) f n = 0 := by
  induction m generalizing n with
  | zero => exact (Nat.not_lt_zero n hn).elim
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    cases n with
    | zero => simp
    | succ n => exact (rightShift_apply_succ _ _).trans (ih (Nat.lt_of_succ_lt_succ hn))

/-- The `m`-th right-shift power places coordinate `n` in coordinate `n + m`. -/
@[simp]
theorem rightShift_pow_apply_add (m n : ℕ) (f : C₀(ℕ, E)) :
    (rightShift 𝕜 E ^ m) f (n + m) = f n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ← Nat.add_assoc, rightShift_apply_succ, ih]

/-- Every power of the right shift preserves the supremum norm. -/
@[simp]
theorem norm_rightShift_pow_apply (m : ℕ) (f : C₀(ℕ, E)) :
    ‖(rightShift 𝕜 E ^ m) f‖ = ‖f‖ := by
  have h (g : C₀(ℕ, E)) : ‖rightShift 𝕜 E g‖ = ‖g‖ := by
    simp [rightShift]
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, h, ih]

variable (𝕜 E)

/-- Right shift after left shift is the projection onto the coordinates at or above `m`. -/
theorem rightShift_pow_mul_leftShift_pow (m : ℕ) :
    rightShift 𝕜 E ^ m * leftShift 𝕜 E ^ m = indicatorCLM 𝕜 (Ici m) := by
  ext f n
  by_cases hn : m ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp
  · simp [hn, rightShift_pow_apply_of_lt (Nat.lt_of_not_ge hn)]

variable {𝕜 E}

/-- For each null sequence, the shifted tails tend to zero in supremum norm. -/
theorem tendsto_leftShift_pow_apply (f : C₀(ℕ, E)) :
    Tendsto (fun n : ℕ ↦ (leftShift 𝕜 E ^ n) f) atTop (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  have h := NormedAddGroup.tendsto_nhds_zero.mp
    (cocompact_eq_atTop (α := ℕ) ▸ zero_at_infty f) _ (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N] with n hn
  refine ((norm_le (half_pos hε).le).2 fun i ↦ ?_).trans_lt (half_lt_self hε)
  rw [leftShift_pow_apply]
  exact (hN (i + n) (hn.trans (Nat.le_add_left n i))).le

variable (𝕜 E)

/-- The powers of the left shift tend to zero in the strong operator topology. -/
theorem tendsto_sot_leftShift_pow :
    Tendsto (fun n : ℕ ↦ toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) _ _ (leftShift 𝕜 E ^ n))
      atTop (𝓝 0) := by
  apply PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2
  intro f
  simp only [_root_.zero_apply]
  -- The transport to the pointwise topology leaves evaluation unchanged.
  exact tendsto_leftShift_pow_apply (𝕜 := 𝕜) f

/-- The tail projections given by the two shift powers tend to zero strongly. -/
theorem tendsto_sot_rightShift_pow_mul_leftShift_pow :
    Tendsto (fun n : ℕ ↦ toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) _ _
      (rightShift 𝕜 E ^ n * leftShift 𝕜 E ^ n)) atTop (𝓝 0) := by
  apply PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2
  intro f
  simp only [_root_.zero_apply]
  have hnorm (n : ℕ) :
      ‖(rightShift 𝕜 E ^ n * leftShift 𝕜 E ^ n) f‖ = ‖(leftShift 𝕜 E ^ n) f‖ := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, norm_rightShift_pow_apply]
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  filter_upwards [NormedAddGroup.tendsto_nhds_zero.1 (tendsto_leftShift_pow_apply (𝕜 := 𝕜) f)
    ε hε] with n hn
  exact (hnorm n).trans_lt hn

/-- The backward shift powers are weak-operator null, by their strong operator convergence. -/
theorem tendsto_wot_leftShift_pow :
    Tendsto (fun n : ℕ ↦ ContinuousLinearMapWOT.ofCLM (leftShift 𝕜 E ^ n)) atTop (𝓝 0) := by
  have h := ContinuousLinearMapWOT.tendsto_ofCLM_of_tendsto_toPointwiseConvergenceCLM
    (T := (0 : C₀(ℕ, E) →L[𝕜] C₀(ℕ, E)))
    (by simpa only [map_zero] using tendsto_sot_leftShift_pow 𝕜 E)
  simpa only [ContinuousLinearMapWOT.ofCLM_zero] using h

end Shifts

open ContinuousLinearMapWOT

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The forward shift powers are weak-operator null. After pairing with a dual vector in
`ℓ¹`, each term eventually vanishes and the sequence norm bounds the terms uniformly. -/
theorem tendsto_wot_rightShift_pow :
    Tendsto (fun n : ℕ ↦ ofCLM (rightShift 𝕜 𝕜 ^ n)) atTop (𝓝 0) := by
  apply tendsto_iff_forall_dual_apply_tendsto.2
  intro f φ
  obtain ⟨a, rfl⟩ := (dualEquiv 𝕜 ℕ).surjective φ
  simp only [ofCLM_apply, ContinuousLinearMapWOT.zero_apply, map_zero, dualEquiv_apply]
  have ha : Summable fun i : ℕ ↦ ‖a i‖ := by
    simpa using (lp.memℓp a).summable (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)
  simpa only [tsum_zero] using
    tendsto_tsum_of_dominated_convergence
      (f := fun n i : ℕ ↦ a i * (rightShift 𝕜 𝕜 ^ n) f i)
      (g := fun _ : ℕ ↦ (0 : 𝕜)) (ha.mul_right ‖f‖)
      (fun i ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_gt_atTop i] with n hn
        rw [rightShift_pow_apply_of_lt hn, mul_zero])
      (Eventually.of_forall fun n i ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          ((norm_coe_le_norm ((rightShift 𝕜 𝕜 ^ n) f) i).trans_eq (norm_rightShift_pow_apply n f))
          (norm_nonneg _))

end ZeroAtInftyContinuousMap
