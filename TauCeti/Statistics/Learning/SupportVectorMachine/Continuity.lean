/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Risk.Surrogate
public import TauCeti.Statistics.Learning.SupportVectorMachine.Basic

/-!
# Continuity and measurability of the kernel support vector machine

Let `H` be a real reproducing-kernel Hilbert space of functions on `X`, with scalar kernel
`K(x, y) = RKHS.kernel H x y 1` and kernel sections `K(·, x) = RKHS.kerFun H x 1`. For `λ > 0`,
the support vector machine `svm H λ S` of a sample `S : ι → X × Bool` depends Hölder
continuously on the sample points, as long as the labels are kept fixed. For a continuous kernel
this makes the machine a continuous function of the sample (the labels carrying the discrete
topology), and so, on a second-countable space, a measurable function of the sample and of the
point where it is evaluated. This measurability is what is needed to take expectations of the
risks of the machine over random samples, as in stability bounds and oracle inequalities.

## Main results

* `TauCeti.mul_sqrt_mul_norm_svm_sub_sq_le`: for samples `S`, `S'` of size `n` with the same
  labels, `λ^(3/2) ‖svm H λ S - svm H λ S'‖² ≤ n⁻¹ ∑ᵢ ‖K(·, xᵢ) - K(·, x'ᵢ)‖` (with `√λ = 0` for
  `λ ≤ 0`).
* `TauCeti.continuous_svm`: for a continuous kernel and `λ > 0`, `S ↦ svm H λ S` is continuous.
* `TauCeti.measurable_svm_apply`: for a continuous kernel on a second-countable space and
  `λ > 0`, `(S, x) ↦ svm H λ S x` is measurable, and so is the hinge loss
  `(S, z) ↦ max(0, 1 - labelSign z.2 * svm H λ S z.1)`
  (`TauCeti.measurable_max_zero_one_sub_labelSign_mul_svm`).
* `TauCeti.measurable_classificationError_signClassifier_svm`: under an s-finite law, the
  misclassification risk of the sign classifier of the machine is a measurable function of the
  sample. Since every element of `H` is then continuous, this risk is at most the hinge risk of
  the machine, by `TauCeti.ofReal_classificationError_signClassifier_le_surrogateRisk_hingeLoss`.

The Hölder bound comes from the quadratic growth of the two objectives at their minimizers:
added, the growth terms give `2λ ‖h - h'‖²` on one side, while the regularization terms cancel
and the hinge terms differ by at most `‖g‖ n⁻¹ ∑ᵢ ‖K(·, xᵢ) - K(·, x'ᵢ)‖` at every `g`, since
the hinge is `1`-Lipschitz and `g(x) = ⟪g, K(·, x)⟫`; finally `‖svm H λ S‖ ≤ λ^(-1/2)`.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
  MIT Press, 2018, Prop 14.4, p. 338, for the argument by strong convexity of both objectives,
  and Lemma 14.7, p. 341, for the bound on the norm of the machine.
-/

public section

open Finset Set Filter Topology

namespace TauCeti

variable {X H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [Fintype ι] {lam : ℝ}

/-- For two samples with the same labels, the objectives of the support vector machine differ at
`g` by at most `‖g‖ n⁻¹ ∑ᵢ ‖K(·, xᵢ) - K(·, x'ᵢ)‖`. -/
private theorem abs_svmObjective_sub_svmObjective_le (lam : ℝ) {S S' : ι → X × Bool}
    (hlab : ∀ i, (S i).2 = (S' i).2) (g : H) :
    |svmObjective H lam S g - svmObjective H lam S' g| ≤
      ‖g‖ * ((∑ i, ‖RKHS.kerFun H (S i).1 1 - RKHS.kerFun H (S' i).1 1‖) /
        Fintype.card ι) := by
  -- The regularization terms cancel, leaving an average of differences of hinge terms.
  have e : svmObjective H lam S g - svmObjective H lam S' g =
      (∑ i, (max 0 (1 - labelSign (S i).2 * g (S i).1) -
        max 0 (1 - labelSign (S' i).2 * g (S' i).1))) / Fintype.card ι := by
    simp only [svmObjective_def, Finset.sum_sub_distrib]
    ring
  -- Each hinge difference is bounded by `‖g‖ ‖K(·, xᵢ) - K(·, x'ᵢ)‖`.
  have hterm (i : ι) : |max 0 (1 - labelSign (S i).2 * g (S i).1) -
      max 0 (1 - labelSign (S' i).2 * g (S' i).1)| ≤
        ‖g‖ * ‖RKHS.kerFun H (S i).1 1 - RKHS.kerFun H (S' i).1 1‖ := by
    rw [hlab i, max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have hg : g (S i).1 - g (S' i).1 =
        inner ℝ g (RKHS.kerFun H (S i).1 1 - RKHS.kerFun H (S' i).1 1) := by
      simp [inner_sub_right, RKHS.inner_kerFun]
    calc |1 - labelSign (S' i).2 * g (S i).1 - (1 - labelSign (S' i).2 * g (S' i).1)|
        = |g (S i).1 - g (S' i).1| := by
          rw [show 1 - labelSign (S' i).2 * g (S i).1 - (1 - labelSign (S' i).2 * g (S' i).1) =
            -(labelSign (S' i).2 * (g (S i).1 - g (S' i).1)) by ring]
          simp [abs_mul, abs_labelSign]
      _ ≤ _ := hg ▸ abs_real_inner_le_norm _ _
  rw [e, abs_div, Nat.abs_cast, mul_div_assoc', Finset.mul_sum]
  gcongr
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)

/-- **Hölder continuity of the machine in the sample points.** For two samples `S`, `S'` of size
`n` with the same labels, `λ √λ ‖svm H λ S - svm H λ S'‖² ≤ n⁻¹ ∑ᵢ ‖K(·, xᵢ) - K(·, x'ᵢ)‖`. The
bound has content for `λ > 0`; for `λ ≤ 0` its left side is `0`, as `√λ = 0`. -/
theorem mul_sqrt_mul_norm_svm_sub_sq_le {S S' : ι → X × Bool}
    (hlab : ∀ i, (S i).2 = (S' i).2) :
    lam * √lam * ‖svm H lam S - svm H lam S'‖ ^ 2 ≤
      (∑ i, ‖RKHS.kerFun H (S i).1 1 - RKHS.kerFun H (S' i).1 1‖) / Fintype.card ι := by
  set T := (∑ i, ‖RKHS.kerFun H (S i).1 1 - RKHS.kerFun H (S' i).1 1‖) / Fintype.card ι
  rcases le_or_gt lam 0 with hlam | hlam
  · -- For `λ ≤ 0` the left side vanishes, as `√λ = 0`.
    rw [Real.sqrt_eq_zero'.2 hlam, mul_zero, zero_mul]
    positivity
  have g1 := svmObjective_svm_add_mul_norm_sub_sq_le hlam S (svm H lam S')
  have g2 := svmObjective_svm_add_mul_norm_sub_sq_le hlam S' (svm H lam S)
  have a1 := (abs_le.1 (abs_svmObjective_sub_svmObjective_le lam hlab (svm H lam S'))).2
  have a2 := (abs_le.1 (abs_svmObjective_sub_svmObjective_le lam hlab (svm H lam S))).1
  rw [norm_sub_rev] at g1
  -- Adding the two growth inequalities, the hinge terms are compared at both machines.
  have key : 2 * lam * ‖svm H lam S - svm H lam S'‖ ^ 2 ≤
      (‖svm H lam S‖ + ‖svm H lam S'‖) * T := by
    linarith
  calc lam * √lam * ‖svm H lam S - svm H lam S'‖ ^ 2
      = √lam * (2 * lam * ‖svm H lam S - svm H lam S'‖ ^ 2) / 2 := by ring
    _ ≤ √lam * ((‖svm H lam S‖ + ‖svm H lam S'‖) * T) / 2 := by gcongr
    _ = (‖svm H lam S‖ * √lam + ‖svm H lam S'‖ * √lam) * T / 2 := by ring
    _ ≤ (1 + 1) * T / 2 := by
        gcongr
        · exact norm_svm_mul_sqrt_le_one S
        · exact norm_svm_mul_sqrt_le_one S'
    _ = T := by ring

variable [TopologicalSpace X]

/-- **Continuity of the machine.** For a continuous kernel and `λ > 0`, the machine depends
continuously on the sample, the labels carrying the discrete topology. -/
theorem continuous_svm (hK : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2)
    (hlam : 0 < lam) : Continuous (svm H lam : (ι → X × Bool) → H) := by
  have hk : Continuous fun x : X ↦ RKHS.kerFun H x 1 :=
    ((RKHS.continuous_kernel_iff_continuous_kerFun H).1 hK).clm_apply continuous_const
  refine continuous_iff_continuousAt.2 fun S₀ ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  -- Near `S₀` the labels are those of `S₀`, so the Hölder bound applies.
  have hlab : ∀ᶠ S in 𝓝 S₀, ∀ i, (S i).2 = (S₀ i).2 :=
    eventually_all.2 fun i ↦
      ((continuous_apply i).snd : Continuous fun S : ι → X × Bool ↦ (S i).2).continuousAt
        |>.preimage_mem_nhds ((isOpen_discrete {(S₀ i).2}).mem_nhds rfl)
  have hT : Tendsto (fun S : ι → X × Bool ↦ √((∑ i, ‖RKHS.kerFun H (S i).1 1 -
      RKHS.kerFun H (S₀ i).1 1‖) / Fintype.card ι / (lam * √lam))) (𝓝 S₀) (𝓝 0) := by
    have : Continuous fun S : ι → X × Bool ↦ √((∑ i, ‖RKHS.kerFun H (S i).1 1 -
        RKHS.kerFun H (S₀ i).1 1‖) / Fintype.card ι / (lam * √lam)) := by
      fun_prop
    simpa using this.tendsto S₀
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hlab.mono fun S hS ↦ ?_) hT
  rw [Real.le_sqrt (norm_nonneg _), le_div_iff₀ (by positivity), mul_comm]
  · exact mul_sqrt_mul_norm_svm_sub_sq_le hS
  · positivity

/-- For a continuous kernel and `λ > 0`, the value `svm H λ S x` of the machine is jointly
continuous in the sample `S` and the point `x`. -/
theorem continuous_svm_apply (hK : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2)
    (hlam : 0 < lam) : Continuous fun p : (ι → X × Bool) × X ↦ svm H lam p.1 p.2 := by
  simpa only [Function.comp_def, RKHS.eval_apply] using
    (((RKHS.continuous_kernel_iff_continuous_eval H).1 hK).comp continuous_snd).clm_apply
      ((continuous_svm hK hlam).comp continuous_fst)

variable [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Measurability of the machine.** For a continuous kernel on a second-countable space with
its Borel σ-algebra (or any finer one) and `λ > 0`, the map `(S, x) ↦ svm H λ S x` on
`(X × Bool)ⁿ × X` is measurable. -/
theorem measurable_svm_apply (hK : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2)
    (hlam : 0 < lam) : Measurable fun p : (ι → X × Bool) × X ↦ svm H lam p.1 p.2 :=
  (continuous_svm_apply hK hlam).measurable

/-- For a continuous kernel on a second-countable space with its Borel σ-algebra (or any finer
one) and `λ > 0`, the hinge loss `(S, z) ↦ max(0, 1 - labelSign z.2 * svm H λ S z.1)` of the
machine is measurable on `(X × Bool)ⁿ × (X × Bool)`. -/
theorem measurable_max_zero_one_sub_labelSign_mul_svm
    (hK : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2) (hlam : 0 < lam) :
    Measurable fun p : (ι → X × Bool) × (X × Bool) ↦
      max 0 (1 - labelSign p.2.2 * svm H lam p.1 p.2.1) := by
  have hs : Continuous fun p : (ι → X × Bool) × (X × Bool) ↦ labelSign p.2.2 :=
    continuous_of_discreteTopology.comp (continuous_snd.comp continuous_snd)
  have hv : Continuous fun p : (ι → X × Bool) × (X × Bool) ↦ svm H lam p.1 p.2.1 :=
    (continuous_svm_apply hK hlam).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  exact (continuous_const.max (continuous_const.sub (hs.mul hv))).measurable

/-- **Measurability of the misclassification risk of the machine.** For a continuous kernel on a
second-countable space with its Borel σ-algebra (or any finer one), `λ > 0` and an s-finite
measure `P` on `X × Bool`, the misclassification risk of the sign classifier of the machine is a
measurable function of the sample. -/
theorem measurable_classificationError_signClassifier_svm
    (hK : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2) (hlam : 0 < lam)
    (P : MeasureTheory.Measure (X × Bool)) [MeasureTheory.SFinite P] :
    Measurable fun S : ι → X × Bool ↦ classificationError P (signClassifier (svm H lam S)) := by
  refine measurable_classificationError P ?_
  have e : Function.uncurry (fun S : ι → X × Bool ↦ signClassifier (svm H lam S)) =
      signClassifier fun p : (ι → X × Bool) × X ↦ svm H lam p.1 p.2 :=
    funext fun p ↦ by simp only [Function.uncurry, signClassifier_apply]
  exact e ▸ (measurable_svm_apply hK hlam).signClassifier

end TauCeti
