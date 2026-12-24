/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.ExponentialFamily.MaximumLikelihood
public import TauCeti.Statistics.Learning.Risk.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Convex.Separation
import TauCeti.MeasureTheory.Measure.Support

/-!
# The logistic likelihood as a natural exponential family

Let `x : κ → E` be finitely many points of a real inner product space `E`. The *logistic base
measure* `TauCeti.logisticBaseMeasure x` is the image of counting measure on `κ → Bool` under
`s ↦ ∑ i, [s i] x i`, where `[s i]` keeps `x i` when `s i` is `true` and drops it otherwise. Its
log partition function is `w ↦ ∑ i, log (1 + exp ⟪w, x i⟫)`, so for a labelled sample
`zᵢ = (xᵢ, bᵢ)` and the observation `t = ∑ i, [bᵢ] xᵢ` the exponential-family log likelihood
`⟪w, t⟫ - logPartition ν id w` is the logistic log-likelihood
`-∑ i, log (1 + exp (-yᵢ ⟪w, xᵢ⟫))`, with `yᵢ = labelSign bᵢ`.

This dictionary turns the existence theorem for maximum likelihood in natural exponential families
(`TauCeti.exists_isMaxOn_logLikelihood_iff_mem_interior_convexHull_support`) into a statement about
the labelled points. The family is minimal exactly when the points span `E`. The support of the
base measure is the finite set of the points `∑ i, [s i] x i`, and its convex hull is the zonotope
`{∑ i, cᵢ xᵢ : c ∈ [0, 1]^κ}`. The observation `t` lies in the interior of this zonotope exactly
when the data *overlap*: no nonzero `u` classifies every point correctly or on the boundary, that
is, with `0 ≤ yᵢ ⟪u, xᵢ⟫` for all `i`. For points that span, the logistic log-likelihood therefore
attains its maximum exactly when the data overlap.

## Main results

* `TauCeti.logPartition_logisticBaseMeasure`: the log partition function is
  `∑ i, log (1 + exp ⟪w, x i⟫)`.
* `TauCeti.inner_sub_logPartition_logisticBaseMeasure`: the exponential-family log likelihood of
  `t = ∑ i, [bᵢ] xᵢ` is the logistic log-likelihood.
* `TauCeti.isMinimalExponentialFamily_logisticBaseMeasure_iff`: minimality is spanning.
* `TauCeti.support_logisticBaseMeasure`, `TauCeti.convexHull_support_logisticBaseMeasure`: the
  support is the set of sums of subfamilies of the points, and its convex hull is the zonotope.
* `TauCeti.mem_interior_convexHull_support_logisticBaseMeasure_iff`: the observation is interior
  exactly when the data overlap; no spanning hypothesis is needed.
* `TauCeti.exists_isMaxOn_logisticLogLikelihood_iff_of_span_eq_top`: for points that span, the
  logistic log-likelihood attains its maximum exactly when the data overlap.

## References

* E. J. Candès and P. Sur, *The phase transition for the existence of the maximum likelihood
  estimate in high-dimensional logistic regression*, arXiv:1804.09753, §1.1, for complete
  separation, overlap and the theorem of Albert and Anderson that the maximum-likelihood estimate
  exists exactly when the data overlap.
-/

public section

noncomputable section

open MeasureTheory Set Real
open scoped RealInnerProductSpace Topology

namespace TauCeti

section Base

variable {κ E : Type*} [Fintype κ] [AddCommMonoid E] [MeasurableSpace E]

/-- The base measure of logistic regression on the points `x : κ → E`: the image of counting
measure on `κ → Bool` under `s ↦ ∑ i, [s i] x i`, where the `i`-th summand is `x i` if `s i` and
`0` otherwise. It is a finite measure whose support is the set of the sums of the subfamilies of
`x` (`TauCeti.support_logisticBaseMeasure`). -/
def logisticBaseMeasure (x : κ → E) : Measure E :=
  (Measure.count : Measure (κ → Bool)).map fun s ↦ ∑ i, cond (s i) (x i) 0

theorem logisticBaseMeasure_def (x : κ → E) :
    logisticBaseMeasure x =
      (Measure.count : Measure (κ → Bool)).map fun s ↦ ∑ i, cond (s i) (x i) 0 :=
  (rfl)

private theorem measurable_sum_cond (x : κ → E) :
    Measurable fun s : κ → Bool ↦ ∑ i, cond (s i) (x i) 0 :=
  measurable_of_finite _

instance (x : κ → E) : IsFiniteMeasure (logisticBaseMeasure x) := by
  rw [logisticBaseMeasure_def]
  infer_instance

instance (x : κ → E) : NeZero (logisticBaseMeasure x) := by
  refine ⟨fun h ↦ ?_⟩
  have h0 := congrArg (· univ) h
  simp only [logisticBaseMeasure_def, Measure.map_apply (measurable_sum_cond x) MeasurableSet.univ,
    preimage_univ, Measure.count_univ] at h0
  simp at h0

variable [TopologicalSpace E] [T1Space E] [BorelSpace E]

/-- The support of the logistic base measure is the finite set of the sums of the subfamilies of
the points. -/
@[simp]
theorem support_logisticBaseMeasure (x : κ → E) :
    (logisticBaseMeasure x).support = range fun s : κ → Bool ↦ ∑ i, cond (s i) (x i) 0 := by
  rw [logisticBaseMeasure_def, Measure.support_map_eq_closure_range _ ?_
    continuous_of_discreteTopology, (finite_range _).isClosed.closure_eq]
  simp [Measure.support_eq_setOf_singleton_ne_zero]

/-- The convex hull of the support of the logistic base measure is the zonotope
`{∑ i, c i • x i : c ∈ [0, 1]^κ}`. -/
theorem convexHull_support_logisticBaseMeasure [Module ℝ E] (x : κ → E) :
    convexHull ℝ (logisticBaseMeasure x).support =
      (fun c : κ → ℝ ↦ ∑ i, c i • x i) '' Icc 0 1 := by
  classical
  -- the support is the image of the vertices of the cube under `c ↦ ∑ i, c i • x i`
  have hv : (range fun s : κ → Bool ↦ ∑ i, cond (s i) (x i) 0) =
      Fintype.linearCombination ℝ x '' univ.pi fun _ ↦ ({0, 1} : Set ℝ) := by
    ext y
    simp only [mem_range, mem_image, mem_univ_pi, mem_insert_iff, mem_singleton_iff,
      Fintype.linearCombination_apply]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨fun i ↦ cond (s i) 1 0, fun i ↦ by cases s i <;> simp,
        Fintype.sum_congr _ _ fun i ↦ by cases h : s i <;> simp [h]⟩
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun i ↦ decide (c i = 1), Fintype.sum_congr _ _ fun i ↦ ?_⟩
      rcases hc i with h | h <;> simp [h]
  rw [support_logisticBaseMeasure, hv, ← LinearMap.image_convexHull, convexHull_pi]
  simp_rw [convexHull_pair, segment_eq_Icc zero_le_one, ← pi_univ_Icc, Pi.zero_apply,
    Pi.one_apply]
  ext y
  simp [Fintype.linearCombination_apply]

end Base

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every exponential weight is integrable against the logistic base measure: its natural
parameter space is the whole space. -/
@[simp]
theorem naturalParameterSpace_logisticBaseMeasure (x : κ → E) :
    naturalParameterSpace (logisticBaseMeasure x) id = univ := by
  rw [logisticBaseMeasure_def, naturalParameterSpace_map (measurable_sum_cond x).aemeasurable]
  exact eq_univ_of_forall fun _ ↦ mem_naturalParameterSpace.2 Integrable.of_finite

/-- The log partition function of the logistic base measure is
`w ↦ ∑ i, log (1 + exp ⟪w, x i⟫)`. -/
@[simp]
theorem logPartition_logisticBaseMeasure (x : κ → E) (w : E) :
    logPartition (logisticBaseMeasure x) id w = ∑ i, log (1 + exp ⟪w, x i⟫) := by
  classical
  rw [logisticBaseMeasure_def, logPartition_map (measurable_sum_cond x).aemeasurable,
    logPartition_def, integral_count, ← log_prod fun i _ ↦ by positivity]
  congr 1
  have h (i : κ) : 1 + exp ⟪w, x i⟫ = ∑ b : Bool, exp (cond b ⟪w, x i⟫ 0) := by
    simp [add_comm]
  simp_rw [h, Fintype.prod_sum, inner_sum, ← exp_sum]
  refine Fintype.sum_congr _ _ fun s ↦ congrArg exp (Fintype.sum_congr _ _ fun i ↦ ?_)
  cases s i <;> simp

/-- **The logistic log-likelihood is an exponential-family log likelihood.** For a labelled sample
`zᵢ = (xᵢ, bᵢ)` and the observation `t = ∑ i, [bᵢ] xᵢ`, the log likelihood
`⟪w, t⟫ - logPartition ν id w` of the logistic base measure `ν` of the points is the logistic
log-likelihood `-∑ i, log (1 + exp (-yᵢ ⟪w, xᵢ⟫))`, with `yᵢ = labelSign bᵢ`. -/
theorem inner_sub_logPartition_logisticBaseMeasure (z : κ → E × Bool) (w : E) :
    ⟪w, ∑ i, cond (z i).2 (z i).1 0⟫ - logPartition (logisticBaseMeasure fun i ↦ (z i).1) id w =
      -∑ i, log (1 + exp (-(labelSign (z i).2 * ⟪w, (z i).1⟫))) := by
  rw [logPartition_logisticBaseMeasure, inner_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  cases (z i).2
  · simp
  · have h : 1 + exp ⟪w, (z i).1⟫ = exp ⟪w, (z i).1⟫ * (1 + exp (-⟪w, (z i).1⟫)) := by
      rw [mul_add, mul_one, ← exp_add, add_neg_cancel, exp_zero, add_comm]
    simp [h, log_mul (exp_pos _).ne' (by positivity : (1 + exp (-⟪w, (z i).1⟫)) ≠ 0)]

/-- The logistic family is minimal exactly when the points span the space. -/
@[simp]
theorem isMinimalExponentialFamily_logisticBaseMeasure_iff (x : κ → E) :
    IsMinimalExponentialFamily (logisticBaseMeasure x) id ↔ Submodule.span ℝ (range x) = ⊤ := by
  classical
  -- a linear functional is a.e. constant exactly when it vanishes at every point `x i`
  have key (u : E) (c : ℝ) : (∀ᵐ y ∂logisticBaseMeasure x, ⟪u, id y⟫ = c) ↔
      c = 0 ∧ ∀ i, ⟪u, x i⟫ = 0 := by
    rw [logisticBaseMeasure_def, ae_map_iff (measurable_sum_cond x).aemeasurable
      (measurableSet_eq_fun (by fun_prop) measurable_const), Measure.ae_count_iff]
    simp only [id_eq, inner_sum]
    refine ⟨fun h ↦ ?_, fun ⟨hc, h⟩ s ↦ ?_⟩
    · have h0 : c = 0 := by simpa using (h fun _ ↦ false).symm
      refine ⟨h0, fun i ↦ ?_⟩
      have hi := h fun j ↦ decide (j = i)
      rwa [Fintype.sum_eq_single i fun j hj ↦ by simp [hj], decide_eq_true rfl, Bool.cond_true,
        h0] at hi
    · rw [hc]
      exact Finset.sum_eq_zero fun i _ ↦ by cases s i <;> simp [h i]
  have : FiniteDimensional ℝ (Submodule.span ℝ (range x)) :=
    FiniteDimensional.span_of_finite ℝ (finite_range x)
  simp only [isMinimalExponentialFamily_iff, key, not_and, not_forall]
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  constructor
  · intro h u hu
    by_contra hu0
    obtain ⟨i, hi⟩ := h u hu0 0 rfl
    exact hi ((Submodule.mem_orthogonal' _ _).1 hu _ (Submodule.subset_span (mem_range_self i)))
  · intro h u hu0 c _
    by_contra! hall
    refine hu0 (h u ((Submodule.isOrtho_span.2 ?_).le (Submodule.mem_span_singleton_self u)))
    rintro _ rfl _ ⟨i, rfl⟩
    exact hall i

omit [MeasurableSpace E] [BorelSpace E] in
/-- At a direction `u` that classifies every point correctly or on the boundary, no point of the
zonotope is higher than the observation `t = ∑ i, [bᵢ] xᵢ`. -/
private theorem inner_sum_smul_le_inner_sum_cond (z : κ → E × Bool) {u : E}
    (hu : ∀ i, 0 ≤ labelSign (z i).2 * ⟪u, (z i).1⟫) {c : κ → ℝ} (hc : c ∈ Icc 0 1) :
    ⟪u, ∑ i, c i • (z i).1⟫ ≤ ⟪u, ∑ i, cond (z i).2 (z i).1 0⟫ := by
  simp only [inner_sum, real_inner_smul_right]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hu := hu i
  have hc0 := hc.1 i
  have hc1 := hc.2 i
  cases hb : (z i).2 <;> simp only [hb, labelSign_false, labelSign_true] at hu ⊢
  · simpa using mul_nonpos_of_nonneg_of_nonpos hc0 (by linarith : ⟪u, (z i).1⟫ ≤ 0)
  · simpa using mul_le_of_le_one_left (by linarith : 0 ≤ ⟪u, (z i).1⟫) hc1

/-- The point `∑ i, [0 < aᵢ] xᵢ` of the zonotope is at least as high as the observation along `u`,
termwise; equality in the `i`-th term says that `u` classifies the `i`-th point correctly or on
the boundary. -/
private theorem overlap_term (b : Bool) (a : ℝ) :
    0 ≤ (if 0 < a then 1 else 0) * a - cond b a 0 ∧
      ((if 0 < a then 1 else 0) * a - cond b a 0 = 0 → 0 ≤ labelSign b * a) := by
  cases b <;> split_ifs with h <;>
    simp only [Bool.cond_true, Bool.cond_false, labelSign_true, labelSign_false] <;>
    constructor <;> intros <;> linarith

omit [Fintype κ] [MeasurableSpace E] [BorelSpace E] in
/-- If the data overlap, the points span the space: a nonzero `u` orthogonal to every point would
have `yᵢ ⟪u, xᵢ⟫ = 0` for all `i`. -/
private theorem span_eq_top_of_overlap [Finite κ] (z : κ → E × Bool)
    (hov : ¬∃ u : E, u ≠ 0 ∧ ∀ i, 0 ≤ labelSign (z i).2 * ⟪u, (z i).1⟫) :
    Submodule.span ℝ (range fun i ↦ (z i).1) = ⊤ := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (range fun i ↦ (z i).1)) :=
    FiniteDimensional.span_of_finite ℝ (finite_range _)
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro u hu
  by_contra hu0
  refine hov ⟨u, hu0, fun i ↦ ?_⟩
  rw [(Submodule.mem_orthogonal' _ _).1 hu _ (Submodule.subset_span (mem_range_self i)), mul_zero]

/-- **The observation is interior exactly under overlap.** The observation `t = ∑ i, [bᵢ] xᵢ` of
a labelled sample `zᵢ = (xᵢ, bᵢ)` lies in the interior of the convex hull of the support of the
logistic base measure exactly when the data overlap: no nonzero `u` has `0 ≤ yᵢ ⟪u, xᵢ⟫` for all
`i`, where `yᵢ = labelSign bᵢ`. No hypothesis on the rank of the points is needed. -/
theorem mem_interior_convexHull_support_logisticBaseMeasure_iff (z : κ → E × Bool) :
    ∑ i, cond (z i).2 (z i).1 0 ∈
        interior (convexHull ℝ (logisticBaseMeasure fun i ↦ (z i).1).support) ↔
      ¬∃ u : E, u ≠ 0 ∧ ∀ i, 0 ≤ labelSign (z i).2 * ⟪u, (z i).1⟫ := by
  rw [convexHull_support_logisticBaseMeasure]
  constructor
  · -- moving the observation a little along `u` stays in the zonotope and raises `⟪u, ·⟫`
    rintro ht ⟨u, hu0, hu⟩
    have hlim : Filter.Tendsto (fun δ : ℝ ↦ ∑ i, cond (z i).2 (z i).1 0 + δ • u) (𝓝[>] 0)
        (𝓝 (∑ i, cond (z i).2 (z i).1 0)) :=
      ((by fun_prop : Continuous fun δ : ℝ ↦ ∑ i, cond (z i).2 (z i).1 0 + δ • u).tendsto' 0 _
        (by simp only [zero_smul, add_zero])).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, ⟨c, hc, hcδ⟩, hδ⟩ :=
      ((hlim.eventually_mem (mem_interior_iff_mem_nhds.1 ht)).and self_mem_nhdsWithin).exists
    have hle := inner_sum_smul_le_inner_sum_cond z hu hc
    rw [show ∑ i, c i • (z i).1 = _ from hcδ, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hle
    have := mul_pos (mem_Ioi.1 hδ) (pow_pos (norm_pos_iff.2 hu0) 2)
    linarith
  · -- a supporting hyperplane at the observation gives a direction classifying every point
    -- correctly or on the boundary
    intro hov
    have : FiniteDimensional ℝ E :=
      Module.finite_def.2 (span_eq_top_of_overlap z hov ▸ Submodule.fg_span (finite_range _))
    by_contra ht
    have hZ : Convex ℝ ((fun c : κ → ℝ ↦ ∑ i, c i • (z i).1) '' Icc 0 1) :=
      convexHull_support_logisticBaseMeasure (fun i ↦ (z i).1) ▸ convex_convexHull ℝ _
    obtain ⟨u, hu0, hu⟩ := hZ.exists_ne_zero_forall_closure_inner_sub_nonpos
      ⟨_, 0, left_mem_Icc.2 zero_le_one, rfl⟩ ht
    refine hov ⟨u, hu0, fun i ↦ ?_⟩
    have hd := hu _ (subset_closure ⟨fun j ↦ if 0 < ⟪(z j).1, u⟫ then 1 else 0,
      ⟨fun j ↦ by dsimp only [Pi.zero_apply]; split_ifs <;> norm_num,
        fun j ↦ by dsimp only [Pi.one_apply]; split_ifs <;> norm_num⟩, rfl⟩)
    have hcond (j : κ) : ⟪cond (z j).2 (z j).1 0, u⟫ = cond (z j).2 ⟪(z j).1, u⟫ 0 := by
      cases (z j).2 <;> simp
    simp only [← Finset.sum_sub_distrib, sum_inner,
      inner_sub_left, real_inner_smul_left, hcond] at hd
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (overlap_term _ _).1).1
      (le_antisymm hd (Finset.sum_nonneg fun j _ ↦ (overlap_term _ _).1)) i (Finset.mem_univ i)
    rw [real_inner_comm]
    exact (overlap_term _ _).2 h0

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Existence of the logistic maximum-likelihood estimate for spanning points.** If the points
`xᵢ` of a labelled sample `zᵢ = (xᵢ, bᵢ)` span `E`, the logistic log-likelihood
`w ↦ -∑ i, log (1 + exp (-yᵢ ⟪w, xᵢ⟫))`, with `yᵢ = labelSign bᵢ`, attains its maximum exactly
when the data overlap: no nonzero `u` has `0 ≤ yᵢ ⟪u, xᵢ⟫` for all `i`. -/
theorem exists_isMaxOn_logisticLogLikelihood_iff_of_span_eq_top (z : κ → E × Bool)
    (hspan : Submodule.span ℝ (range fun i ↦ (z i).1) = ⊤) :
    (∃ w, IsMaxOn (fun w ↦ -∑ i, log (1 + exp (-(labelSign (z i).2 * ⟪w, (z i).1⟫)))) univ w) ↔
      ¬∃ u : E, u ≠ 0 ∧ ∀ i, 0 ≤ labelSign (z i).2 * ⟪u, (z i).1⟫ := by
  have : FiniteDimensional ℝ E := Module.finite_def.2 (hspan ▸ Submodule.fg_span (finite_range _))
  borelize E
  rw [← mem_interior_convexHull_support_logisticBaseMeasure_iff,
    ← exists_isMaxOn_logLikelihood_iff_mem_interior_convexHull_support _ (NeZero.ne _)
      ((isMinimalExponentialFamily_logisticBaseMeasure_iff _).2 hspan) (by simp)]
  simp only [naturalParameterSpace_logisticBaseMeasure, mem_univ, true_and,
    inner_sub_logPartition_logisticBaseMeasure]

end TauCeti
