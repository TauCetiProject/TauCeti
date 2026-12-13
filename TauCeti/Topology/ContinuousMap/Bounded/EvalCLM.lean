/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# The norm of a weighted sum of point evaluations

For distinct points `x i` of a T₃.₅ space `Y` and real weights `w i`, the continuous linear
functional `g ↦ ∑ i, w i * g (x i)` on the bounded continuous functions `Y →ᵇ ℝ` has norm
`∑ i, |w i|`. For the lower bound, a bounded continuous function of norm at most `1` takes the
value `sign (w i)` at `x i`.

## Main statements

* `BoundedContinuousFunction.exists_norm_le_one_forall_apply_eq`: at finitely many distinct points
  of a T₃.₅ space, a bounded continuous function of norm at most `1` takes any prescribed values
  in `[-1, 1]`.
* `BoundedContinuousFunction.sum_smul_evalCLM_apply`: the value of `∑ i, w i • evalCLM 𝕜 (x i)`
  at `g` is `∑ i, w i • g (x i)`.
* `BoundedContinuousFunction.norm_sum_smul_evalCLM`: the norm of `∑ i, w i • evalCLM ℝ (x i)`
  is `∑ i, |w i|` for injective `x`.
* `BoundedContinuousFunction.exists_sum_abs_le_of_forall_bounded`: a family of such functionals,
  each at distinct points, that is bounded at every `g` has bounded sums `∑ i, |w n i|` (by the
  Banach–Steinhaus theorem).
-/

public section

open Set

namespace BoundedContinuousFunction

variable {ι Y : Type*} [TopologicalSpace Y]

/-- A weighted sum of point evaluations sends `g` to the weighted sum of its values. -/
theorem sum_smul_evalCLM_apply {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] [Fintype ι] (x : ι → Y) (w : ι → 𝕜) (g : Y →ᵇ E) :
    (∑ i, w i • evalCLM 𝕜 (x i) : (Y →ᵇ E) →L[𝕜] E) g = ∑ i, w i • g (x i) := by
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, evalCLM_apply]

variable [T35Space Y]

/-- At finitely many distinct points `x i` of a T₃.₅ space, a bounded continuous real function of
norm at most `1` takes prescribed values `v i ∈ [-1, 1]`. -/
theorem exists_norm_le_one_forall_apply_eq [Finite ι] {x : ι → Y} (hx : Function.Injective x)
    {v : ι → ℝ} (hv : ∀ i, v i ∈ Icc (-1 : ℝ) 1) : ∃ g : Y →ᵇ ℝ, ‖g‖ ≤ 1 ∧ ∀ i, g (x i) = v i := by
  have := Fintype.ofFinite ι
  -- For each `i`, a function `f i` into `[0, 1]` vanishes at `x i` and is `1` at the other points.
  have hK (i : ι) : IsClosed (x '' {j | j ≠ i}) := ((Set.toFinite _).image x).isClosed
  have hxK (i : ι) : x i ∉ x '' {j | j ≠ i} := fun ⟨j, hj, hji⟩ ↦ hj (hx hji)
  choose f hfc hf0 hf1 using fun i ↦
    CompletelyRegularSpace.completely_regular (x i) _ (hK i) (hxK i)
  -- The sum `∑ i, v i * (1 - f i y)` interpolates `v`; clamp it to `[-1, 1]`.
  let h (y : Y) : ℝ := ∑ i, v i * (1 - f i y)
  have hhc : Continuous h := by fun_prop
  have hh (j : ι) : h (x j) = v j := by
    refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_) (by simp)).trans ?_
    · simp [hf1 i ⟨j, Ne.symm hij, rfl⟩]
    · simp [hf0 j]
  have hG (y : Y) : max (-1) (min 1 (h y)) ∈ Icc (-1 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let g : Y →ᵇ ℝ := mkOfBound ⟨fun y ↦ max (-1) (min 1 (h y)), by fun_prop⟩ 2 fun y z ↦ by
    simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [(hG y).1, (hG y).2, (hG z).1, (hG z).2]
  refine ⟨g, (norm_le zero_le_one).2 fun y ↦ abs_le.2 (hG y), fun i ↦ ?_⟩
  simp only [g, mkOfBound_coe, ContinuousMap.coe_mk, hh, min_eq_right (hv i).2,
    max_eq_right (hv i).1]

/-- The norm of a weighted sum of point evaluations at distinct points of a T₃.₅ space is the sum
of the absolute values of the weights. -/
theorem norm_sum_smul_evalCLM [Fintype ι] {x : ι → Y} (hx : Function.Injective x) (w : ι → ℝ) :
    ‖(∑ i, w i • evalCLM ℝ (x i) : (Y →ᵇ ℝ) →L[ℝ] ℝ)‖ = ∑ i, |w i| := by
  set Q : (Y →ᵇ ℝ) →L[ℝ] ℝ := ∑ i, w i • evalCLM ℝ (x i)
  have happly (g : Y →ᵇ ℝ) : Q g = ∑ i, w i * g (x i) := by
    simp only [Q, sum_smul_evalCLM_apply, smul_eq_mul]
  refine le_antisymm (Q.opNorm_le_bound (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) fun g ↦ ?_) ?_
  · rw [happly, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm (x i)) (abs_nonneg _)
  · -- Test `Q` on a function of norm at most `1` that is `sign (w i)` at `x i`.
    obtain ⟨g, hg1, hg⟩ := exists_norm_le_one_forall_apply_eq hx
      (v := fun i ↦ (SignType.sign (w i) : ℝ)) fun i ↦ by
        rcases lt_trichotomy (w i) 0 with h | h | h <;> simp [h]
    calc ∑ i, |w i| = Q g := by simp only [happly, hg, self_mul_sign]
      _ ≤ ‖Q g‖ := Real.le_norm_self _
      _ ≤ ‖Q‖ * ‖g‖ := Q.le_opNorm g
      _ ≤ ‖Q‖ := mul_le_of_le_one_right (norm_nonneg Q) hg1

/-- **Uniform boundedness for weighted sums of point evaluations.** If a family of weighted sums
of point evaluations, each at distinct points of a T₃.₅ space, is bounded at every bounded
continuous function `g`, then the sums `∑ i, |w n i|` of the absolute values of the weights are
bounded. -/
theorem exists_sum_abs_le_of_forall_bounded {κ : Type*} {ν : κ → Type*} [∀ n, Fintype (ν n)]
    {x : (n : κ) → ν n → Y} {w : (n : κ) → ν n → ℝ} (hx : ∀ n, Function.Injective (x n))
    (h : ∀ g : Y →ᵇ ℝ, ∃ C, ∀ n, |∑ i, w n i * g (x n i)| ≤ C) :
    ∃ C, ∀ n, ∑ i, |w n i| ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus
    (g := fun n ↦ (∑ i, w n i • evalCLM ℝ (x n i) : (Y →ᵇ ℝ) →L[ℝ] ℝ)) fun g ↦ by
      simpa only [sum_smul_evalCLM_apply, smul_eq_mul, Real.norm_eq_abs] using h g
  exact ⟨C, fun n ↦ (norm_sum_smul_evalCLM (hx n) (w n)).ge.trans (hC n)⟩

end BoundedContinuousFunction
