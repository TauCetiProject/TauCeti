/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual
public import TauCeti.Analysis.LocallyConvex.WeakOperatorTopology
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# Unilateral shifts on null sequences

On `C₀(ℕ, E)` the right shift inserts a zero and the left shift drops the first coordinate.
Their powers illustrate the failure of joint sequential continuity of multiplication in the
weak operator topology for nonzero normed spaces over ℝ or ℂ. Both sequences are
weak-operator null, yet the
left powers times the right powers give the identity. In reverse order the products are
strongly null tail projections.

The forward powers even send each functional to zero in dual norm by precomposition.
The exact norm is the tail of the series in `norm_eq_tsum_norm_comp_singleCLM`, the
vector-valued version of the duality between null and absolutely summable sequences.
The operator conventions follow `lp.rightShift` and `lp.leftShift`.
-/

public section

noncomputable section

open Filter Topology ContinuousLinearMap
open scoped ZeroAtInfty

namespace ZeroAtInftyContinuousMap

section Shifts

variable (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- The forward shift inserts a zero at the head of a null sequence. -/
def rightShift : C₀(ℕ, E) →L[𝕜] C₀(ℕ, E) :=
  LinearIsometry.toContinuousLinearMap
    { toFun := cons 0
      map_add' := fun f g ↦ by simpa using cons_add (0 : E) 0 f g
      map_smul' := fun c f ↦ by simpa using cons_smul c (0 : E) f
      norm_map' := fun f ↦ by simp }

/-- The backward shift deletes the head of a null sequence. -/
def leftShift : C₀(ℕ, E) →L[𝕜] C₀(ℕ, E) :=
  let s : CocompactMap ℕ ℕ :=
    { toFun := Nat.succ
      continuous_toFun := continuous_of_discreteTopology
      cocompact_tendsto' := by
        rw [cocompact_eq_atTop]
        exact tendsto_add_atTop_nat 1 }
  (compLinearMap (R := 𝕜) (δ := E) s).mkContinuous 1 fun f ↦ by
    rw [one_mul]
    exact (norm_le (norm_nonneg _)).mpr fun i ↦ norm_coe_le_norm f (s i)

variable {E}

theorem rightShift_apply (f : C₀(ℕ, E)) : rightShift 𝕜 E f = cons 0 f := (rfl)

@[simp]
theorem rightShift_apply_zero (f : C₀(ℕ, E)) : rightShift 𝕜 E f 0 = 0 := by
  simp [rightShift_apply]

@[simp]
theorem rightShift_apply_succ (f : C₀(ℕ, E)) (i : ℕ) :
    rightShift 𝕜 E f (i + 1) = f i := by
  simp [rightShift_apply]

@[simp]
theorem leftShift_apply (f : C₀(ℕ, E)) (i : ℕ) :
    leftShift 𝕜 E f i = f (i + 1) := (rfl)

@[simp]
theorem norm_rightShift_apply (f : C₀(ℕ, E)) : ‖rightShift 𝕜 E f‖ = ‖f‖ := by
  simp [rightShift_apply]

/-- The right shift preserves distances. -/
theorem isometry_rightShift : Isometry (rightShift 𝕜 E) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_rightShift_apply 𝕜)

/-- Dropping the head cannot increase the sup norm. -/
theorem norm_leftShift_apply_le (f : C₀(ℕ, E)) : ‖leftShift 𝕜 E f‖ ≤ ‖f‖ :=
  (norm_le (norm_nonneg _)).mpr fun i ↦ by
    rw [leftShift_apply]
    exact norm_coe_le_norm _ _

@[simp]
theorem leftShift_rightShift (f : C₀(ℕ, E)) : leftShift 𝕜 E (rightShift 𝕜 E f) = f := by
  ext i
  simp

@[simp]
theorem leftShift_mul_rightShift : leftShift 𝕜 E * rightShift 𝕜 E = 1 := by
  ext f
  simp [mul_apply_eq_comp]

/-- Backward powers undo forward powers of the same order. -/
@[simp]
theorem leftShift_pow_mul_rightShift_pow (m : ℕ) :
    leftShift 𝕜 E ^ m * rightShift 𝕜 E ^ m = 1 :=
  pow_mul_pow_eq_one m (leftShift_mul_rightShift 𝕜)

@[simp]
theorem norm_rightShift_pow_apply (m : ℕ) (f : C₀(ℕ, E)) :
    ‖(rightShift 𝕜 E ^ m) f‖ = ‖f‖ := by
  rw [FunLike.coe_pow_eq_iterate]
  exact congrFun (Function.iterate_invariant (funext (norm_rightShift_apply (E := E) 𝕜)) m) f

@[simp]
theorem leftShift_pow_apply (m : ℕ) (f : C₀(ℕ, E)) (i : ℕ) :
    (leftShift 𝕜 E ^ m) f i = f (i + m) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih => simp [pow_succ, mul_apply_eq_comp, ih, add_assoc]

/-- A forward power fills its initial segment with zeros. -/
theorem rightShift_pow_apply_of_lt {i m : ℕ} (hi : i < m) (f : C₀(ℕ, E)) :
    (rightShift 𝕜 E ^ m) f i = 0 := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => simp [pow_succ', mul_apply_eq_comp]
    | succ i => simp [pow_succ', mul_apply_eq_comp, ih (Nat.succ_lt_succ_iff.mp hi)]

@[simp]
theorem rightShift_pow_apply_add (m : ℕ) (f : C₀(ℕ, E)) (i : ℕ) :
    (rightShift 𝕜 E ^ m) f (i + m) = f i := by
  simpa only [mul_apply_eq_comp, leftShift_pow_apply, one_apply_eq_self] using
    congr($(leftShift_pow_mul_rightShift_pow (E := E) 𝕜 m) f i)

/-- A forward power inserts `m` zeros before the original sequence. -/
theorem rightShift_pow_apply (m : ℕ) (f : C₀(ℕ, E)) (i : ℕ) :
    (rightShift 𝕜 E ^ m) f i = if i < m then 0 else f (i - m) := by
  split
  · exact rightShift_pow_apply_of_lt 𝕜 ‹i < m› f
  · simpa only [Nat.sub_add_cancel (by omega : m ≤ i)] using
      rightShift_pow_apply_add 𝕜 m f (i - m)

@[simp]
theorem rightShift_single (i : ℕ) (x : E) :
    rightShift 𝕜 E (single i x) = single (i + 1) x := by
  ext j
  cases j <;> simp [single_apply]

@[simp]
theorem leftShift_single_zero (x : E) : leftShift 𝕜 E (single 0 x) = 0 := by
  ext j
  simp [single_apply]

@[simp]
theorem leftShift_single_succ (i : ℕ) (x : E) :
    leftShift 𝕜 E (single (i + 1) x) = single i x := by
  rw [← rightShift_single 𝕜, leftShift_rightShift]

/-- Forward powers translate a coordinate vector by the exponent. -/
@[simp]
theorem rightShift_pow_single (m i : ℕ) (x : E) :
    (rightShift 𝕜 E ^ m) (single i x) = single (i + m) x := by
  induction m with
  | zero => simp
  | succ m ih => simp [pow_succ', mul_apply_eq_comp, ih, add_assoc]

/-- The product in the other order projects onto the coordinates from `m` onwards. -/
theorem rightShift_pow_mul_leftShift_pow (m : ℕ) :
    rightShift 𝕜 E ^ m * leftShift 𝕜 E ^ m = indicatorCLM 𝕜 (Set.Ici m) := by
  ext f i
  rw [mul_apply_eq_comp, rightShift_pow_apply, coe_indicatorCLM]
  split
  · exact (Set.indicator_of_notMem (not_le.mpr ‹i < m› : i ∉ Set.Ici m) f).symm
  · have hi := le_of_not_gt ‹¬i < m›
    rw [leftShift_pow_apply, Nat.sub_add_cancel hi, Set.indicator_of_mem (Set.mem_Ici.mpr hi)]

/-- The tail projections tend strongly to zero. -/
theorem tendsto_sot_rightShift_pow_mul_leftShift_pow :
    Tendsto (fun m : ℕ ↦ toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) C₀(ℕ, E) C₀(ℕ, E)
      (rightShift 𝕜 E ^ m * leftShift 𝕜 E ^ m)) atTop (𝓝 0) := by
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr fun f ↦ ?_
  simp only [toPointwiseConvergenceCLM_apply_apply, rightShift_pow_mul_leftShift_pow,
    _root_.zero_apply]
  exact tendsto_indicatorCLM_zero 𝕜 (s := Set.Ici) (fun i ↦ by
    simpa using eventually_gt_atTop i) f

/-- The backward powers converge to zero in the strong operator topology. -/
theorem tendsto_sot_leftShift_pow :
    Tendsto (fun m : ℕ ↦ toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) C₀(ℕ, E) C₀(ℕ, E)
      (leftShift 𝕜 E ^ m)) atTop (𝓝 0) := by
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr fun f ↦ ?_
  have h := PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp
    (tendsto_sot_rightShift_pow_mul_leftShift_pow (E := E) 𝕜) f
  simp only [toPointwiseConvergenceCLM_apply_apply, _root_.zero_apply] at h ⊢
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  simpa only [mul_apply_eq_comp, norm_rightShift_pow_apply] using h

/-- The backward powers converge to zero in the weak operator topology. -/
theorem tendsto_wot_leftShift_pow :
    Tendsto (fun m : ℕ ↦ ContinuousLinearMapWOT.ofCLM (leftShift 𝕜 E ^ m)) atTop (𝓝 0) := by
  simpa only [ContinuousLinearMapWOT.ofCLM_zero] using
    ContinuousLinearMapWOT.tendsto_ofCLM_of_tendsto_toPointwiseConvergenceCLM
      (T := 0) (f := fun m : ℕ ↦ leftShift 𝕜 E ^ m) (by
        rw [map_zero]
        exact tendsto_sot_leftShift_pow 𝕜)

end Shifts

section Dual

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Precomposing a functional with the forward shift to power `m` drops the first `m`
terms of its dual norm series. -/
theorem norm_comp_rightShift_pow (φ : StrongDual 𝕜 C₀(ℕ, E)) (m : ℕ) :
    ‖φ.comp (rightShift 𝕜 E ^ m)‖ = ∑' i, ‖φ.comp (singleCLM 𝕜 (i + m))‖ := by
  rw [norm_eq_tsum_norm_comp_singleCLM]
  refine tsum_congr fun i ↦ congrArg norm ?_
  ext x
  simp

/-- The transposes of the forward powers send every functional to zero in norm. -/
theorem tendsto_comp_rightShift_pow (φ : StrongDual 𝕜 C₀(ℕ, E)) :
    Tendsto (fun m : ℕ ↦ φ.comp (rightShift 𝕜 E ^ m)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_comp_rightShift_pow]
  exact tendsto_sum_nat_add fun i ↦ ‖φ.comp (singleCLM 𝕜 i)‖

/-- The forward powers converge to zero in the weak operator topology. -/
theorem tendsto_wot_rightShift_pow :
    Tendsto (fun m : ℕ ↦ ContinuousLinearMapWOT.ofCLM (rightShift 𝕜 E ^ m)) atTop (𝓝 0) := by
  refine ContinuousLinearMapWOT.tendsto_iff_forall_dual_apply_tendsto.mpr fun f φ ↦ ?_
  simpa only [Function.comp_def, apply_apply, comp_apply, ContinuousLinearMapWOT.ofCLM_apply,
    ContinuousLinearMapWOT.zero_apply, zero_apply, map_zero] using
    ((ContinuousLinearMap.apply 𝕜 𝕜 f).continuous.tendsto _).comp (tendsto_comp_rightShift_pow φ)

end Dual

/-- On a nonzero normed space the product of the backward and forward powers does
not converge weakly to zero, although both factors do. -/
theorem not_tendsto_wot_leftShift_pow_mul_rightShift_pow {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] :
    ¬ Tendsto (fun m : ℕ ↦ ContinuousLinearMapWOT.ofCLM
      (leftShift 𝕜 E ^ m * rightShift 𝕜 E ^ m)) atTop (𝓝 0) := by
  intro h
  simp only [leftShift_pow_mul_rightShift_pow] at h
  have heq := tendsto_nhds_unique h tendsto_const_nhds
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact hx (by simpa using congr($(heq.symm) (single 0 x) 0))

end ZeroAtInftyContinuousMap
