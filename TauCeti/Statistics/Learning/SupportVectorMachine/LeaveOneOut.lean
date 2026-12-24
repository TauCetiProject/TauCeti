/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Fin.Tuple
public import TauCeti.Statistics.Learning.SupportVectorMachine.Basic
public import TauCeti.Statistics.Learning.SupportVectorMachine.HardMargin
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Data.Fintype.Card.FilterOrder

-- Proof-only: measurability of the inner product and the leave-one-out identity.
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Leave-one-out bounds for support vector machines

This file proves two leave-one-out bounds: the Jaakkola–Haussler inequality for kernel support
vector machines, and the bound on the expected risk of hard-margin solutions by the expected number
of support vectors.

## The Jaakkola–Haussler inequality for kernel machines

Let `H` be a real reproducing-kernel Hilbert space of functions on `X`, with scalar kernel
`K(x, y) = RKHS.kernel H x y 1`, and let `S` be a labelled sample with points `xᵢ` and labels
`yᵢ = ±1`. Holding the weight `C` of each sample point fixed, the support vector machine minimizes
`cObjective H C S h = ‖h‖² / 2 + C ∑ᵢ max(0, 1 - yᵢ h(xᵢ))`. For a sample of size `n`, `λ ≠ 0`
and `C = (2λn)⁻¹` this is `svmObjective H λ S` divided by `2λ`. The fixed weight per point matters
when a point is deleted: the machine retrained on the remaining points keeps the weight `C`.

The dual of `cObjective H C S` is `kernelDual H S` on the box `[0, C]ⁿ`, for every `C`; a dual
maximizer `α` on the box determines the unique minimizer, the kernel expansion `h_α`. Deleting the
point `t` of a sample of size `m + 1` splits the dual objective into the dual objective of the
reduced sample plus a concave quadratic in `α_t`. Comparing two dual maximizers through this
splitting gives the inequality of Jaakkola and Haussler: for every maximizer `α` of the dual on
the box, the machine `h'` trained without `t`, with the same weight per point, satisfies
`y_t ∑_{i ≠ t} αᵢ yᵢ K(x_t, xᵢ) ≤ y_t h'(x_t)`. So the number of points misclassified by the
machine trained without them is at most a count read off a single dual maximizer.

## The leave-one-out bound for hard-margin machines

A labelled point is a pair `z = (x, y) : E × ℝ`, `E` a real inner product space, and the affine
classifier `p = (w, b)` errs on it when `y * (⟪w, x⟫ + b) ≤ 0`, ties counted as errors. For a
measure `D` on labelled points, `TauCeti.misclassRisk D p` is the mass of the points on which `p`
errs. The second part bounds the expected risk of a hard-margin solution (`TauCeti.IsHardMarginSolution`)
computed from `m ≥ 1` independent points by the expected number of support vectors
(`TauCeti.marginSet`) of a solution computed from `m + 1` points, divided by `m + 1`. The bound
does not depend on the dimension of `E`.

The deterministic part concerns one sample of `m + 1 ≥ 2` points. A solution computed without a
point off the margin still classifies that point correctly
(`TauCeti.IsHardMarginSolution.mul_inner_add_pos_of_comp`), so the number of points misclassified
when left out is at most the number of points on the margin. Integrating, the left side becomes
`m + 1` times the expected risk on `m` points, by `TauCeti.sum_lintegral_eval_removeNth`.

The support vectors counted here are all the points on the margin. A multiplier vector may vanish at
some of them, so this count is at least the number of nonzero multipliers, the support vectors of
Mohri, Rostamizadeh and Talwalkar; it does not depend on a choice of multipliers.

The hypothesis `m ≠ 0` cannot be dropped. If `D` is the unit mass at the point `0` with label `1`,
the solution `(0, -1)` of the empty sample has risk `1`, while the solution `(0, 2)` of the
one-point sample has no margin points. Nor can separability of almost every sample of `m + 1`
points: on the other samples nothing is asked of the learning rule, which may return a pair without
margin points there.

## Main definitions

* `TauCeti.misclassRisk D p`: the mass under `D` of the labelled points on which `p` errs.

## Main results

* `TauCeti.kernelDual_insertNth`: the dual objective of a sample of size `m + 1`, split at the
  point `t` into the dual objective of the sample without `t` and a quadratic in `α_t`.
* `TauCeti.kernelDual_eq_kernelDual_subtype_ne`: the same splitting for a sample indexed by any
  finite type, the sample without `t` being indexed by the subtype `{i // i ≠ t}`.
* `TauCeti.labelSign_mul_sum_le_loo_subtype`: the Jaakkola–Haussler leave-one-out inequality for
  a sample indexed by any finite type; `TauCeti.labelSign_mul_sum_le_loo` is its form for samples
  indexed by `Fin (m + 1)`, the point `t` deleted through `Fin.succAbove`.
* `TauCeti.card_filter_loo_nonpos_le_subtype`, `TauCeti.card_filter_loo_nonpos_le`: the number of
  points misclassified, ties counted as errors, by the machine trained without them is at most the
  number of `t` with `y_t ∑_{i ≠ t} αᵢ yᵢ K(x_t, xᵢ) ≤ 0`.
* `TauCeti.measurable_misclassRisk`: the misclassification risk is measurable in the classifier.
* `TauCeti.IsHardMarginSolution.card_filter_nonpos_le_card_marginSet`: the number of points
  misclassified when left out is at most the number of points on the margin.
* `TauCeti.lintegral_misclassRisk_le_of_ae`: the leave-one-out bound for arbitrary real labels, for
  classifiers that are solutions almost everywhere.
* `TauCeti.lintegral_misclassRisk_le`: the leave-one-out bound for labels `±1` and a learning rule
  that solves the hard-margin problem on every feasible sample with such labels.

## References

* T. S. Jaakkola and D. Haussler, *Probabilistic kernel regression models*, Proceedings of the
  Seventh International Workshop on Artificial Intelligence and Statistics (1999), Lemma 1,
  eq. (5), p. 3, and App. A, eq. (30), pp. 6–7. They state the count bound for the classifiers of
  their Def. 1, whose dual maximizer is unique; the inequality here holds for every maximizer and
  every weight `C`.
* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018, §5.2.4, Lemma 5.3 and Theorem 5.4, p. 86.
-/

public section

section KernelLeaveOneOut

open Finset Set

namespace TauCeti

variable {X H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace H] [RKHS ℝ H X ℝ]

section Subtype

variable [Fintype ι]

omit [CompleteSpace H] in
/-- The objective with a fixed weight per sample point does not depend on how the sample is
indexed. -/
@[simp]
theorem cObjective_comp_equiv {κ : Type*} [Fintype κ] (C : ℝ) (S : ι → X × Bool) (e : κ ≃ ι) :
    cObjective H C (S ∘ e) = cObjective H C S := by
  ext h
  simp only [cObjective_def, Function.comp_apply]
  rw [e.sum_comp fun i ↦ max 0 (1 - labelSign (S i).2 * h (S i).1)]

/-- **Deleting a sample point from the dual objective.** For a point `t` of the sample, the dual
objective at `α` is the dual objective of the sample without `t` at the restriction of `α`, plus
`α_t - α_t y_t h(x_t) - α_t² K(x_t, x_t) / 2`, where `h = ∑_{i ≠ t} αᵢ yᵢ K(·, xᵢ)` is the
kernel expansion of the restriction. -/
theorem kernelDual_eq_kernelDual_subtype_ne [DecidableEq ι] (S : ι → X × Bool) (α : ι → ℝ)
    (t : ι) :
    kernelDual H S α = kernelDual H (fun i : {i // i ≠ t} ↦ S i) (fun i ↦ α i) + α t -
      α t * (labelSign (S t).2 *
        kernelExpansion H (fun i : {i // i ≠ t} ↦ S i) (fun i ↦ α i) (S t).1) -
      α t ^ 2 * ‖RKHS.kerFun H (S t).1 1‖ ^ 2 / 2 := by
  -- Zeroing the coordinate `t` of `α` gives the restriction of `α` to the sample without `t`.
  have hexp : kernelExpansion H S (α - Pi.single t (α t)) =
      kernelExpansion H (fun i : {i // i ≠ t} ↦ S i) (fun i ↦ α i) := by
    rw [kernelExpansion_def, kernelExpansion_def, Fintype.sum_eq_add_sum_subtype_ne _ t]
    simp [fun i : {i // i ≠ t} ↦ i.property]
  have hdual : kernelDual H S (α - Pi.single t (α t)) =
      kernelDual H (fun i : {i // i ≠ t} ↦ S i) (fun i ↦ α i) := by
    rw [kernelDual_eq_sum_sub_norm_sq, kernelDual_eq_sum_sub_norm_sq, hexp,
      Fintype.sum_eq_add_sum_subtype_ne _ t]
    simp [fun i : {i // i ≠ t} ↦ i.property]
  rw [← sub_add_cancel α (Pi.single t (α t)), kernelDual_add_single, hdual, hexp]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, sub_add_cancel]
  ring

/-- The dual objective at the extension by `a` at `t` of a dual point `β` of the sample without
`t`. -/
private theorem kernelDual_funSplitAt_symm [DecidableEq ι] (S : ι → X × Bool) (t : ι)
    (β : {i // i ≠ t} → ℝ) (a : ℝ) :
    kernelDual H S ((Equiv.funSplitAt t ℝ).symm (a, β)) =
      kernelDual H (fun i : {i // i ≠ t} ↦ S i) β + a -
        a * (labelSign (S t).2 * kernelExpansion H (fun i : {i // i ≠ t} ↦ S i) β (S t).1) -
        a ^ 2 * ‖RKHS.kerFun H (S t).1 1‖ ^ 2 / 2 := by
  have := (Equiv.funSplitAt t ℝ).apply_symm_apply (a, β)
  rw [Equiv.funSplitAt_apply, Prod.mk.injEq] at this
  rw [kernelDual_eq_kernelDual_subtype_ne S _ t, this.1, this.2]

/-- **The Jaakkola–Haussler leave-one-out inequality.** Let `α` maximize the dual objective of
the sample on the box `[0, C]ⁿ`, and let `h'` minimize the objective with the same weight `C` per
point on the sample without its point `t`. Then
`y_t ∑_{i ≠ t} αᵢ yᵢ K(x_t, xᵢ) ≤ y_t h'(x_t)`. -/
theorem labelSign_mul_sum_le_loo_subtype [DecidableEq ι] (S : ι → X × Bool) {C : ℝ} {α : ι → ℝ}
    (hα : α ∈ Icc (0 : ι → ℝ) fun _ ↦ C) (hmax : IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α)
    (t : ι) {h' : H} (hh' : IsMinOn (cObjective H C fun i : {i // i ≠ t} ↦ S i) univ h') :
    labelSign (S t).2 *
        ∑ i ∈ univ.erase t, α i * labelSign (S i).2 * RKHS.kernel H (S t).1 (S i).1 1 ≤
      labelSign (S t).2 * h' (S t).1 := by
  set S' : {i // i ≠ t} → X × Bool := fun i ↦ S i
  set α' : {i // i ≠ t} → ℝ := fun i ↦ α i
  -- The left side is the margin at `x_t` of the kernel expansion of the restriction of `α`.
  have hsum : ∑ i ∈ univ.erase t, α i * labelSign (S i).2 * RKHS.kernel H (S t).1 (S i).1 1 =
      kernelExpansion H S' α' (S t).1 := by
    rw [kernelExpansion_apply]
    exact Finset.sum_subtype _ (fun i ↦ by simp) _
  rw [hsum]
  -- Extending a dual point of the reduced sample by a value at `t` stays in the box.
  have hext_mem (β : {i // i ≠ t} → ℝ) (hβ : β ∈ Icc 0 fun _ ↦ C) (a : ℝ) (ha : a ∈ Icc 0 C) :
      (Equiv.funSplitAt t ℝ).symm (a, β) ∈ Icc (0 : ι → ℝ) fun _ ↦ C := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> simp only [Equiv.funSplitAt_symm_apply, Pi.zero_apply] <;>
      split_ifs
    exacts [ha.1, hβ.1 _, ha.2, hβ.2 _]
  have hα' : α' ∈ Icc 0 fun _ ↦ C := ⟨fun i ↦ hα.1 i, fun i ↦ hα.2 i⟩
  have hC : 0 ≤ C := (hα.1 t).trans (hα.2 t)
  have hα_eq := kernelDual_eq_kernelDual_subtype_ne (H := H) S α t
  rcases (hα.1 t).eq_or_lt with h0 | hpos
  · -- If `α_t = 0`, the restriction of `α` maximizes the reduced dual objective, so `h'` is its
    -- kernel expansion and equality holds.
    have hmax' : IsMaxOn (kernelDual H S') (Icc 0 fun _ ↦ C) α' := by
      refine isMaxOn_iff.2 fun β hβ ↦ ?_
      have : kernelDual H S ((Equiv.funSplitAt t ℝ).symm (0, β)) ≤ kernelDual H S α :=
        hmax (hext_mem β hβ 0 ⟨le_rfl, hC⟩)
      rw [kernelDual_funSplitAt_symm, hα_eq, ← h0] at this
      simpa using this
    rw [(isMinOn_cObjective_iff S' hα' hmax').1 hh']
  · -- Otherwise compare `α` with the extension by `α_t` of a maximizer `β` of the reduced dual
    -- objective, whose kernel expansion is `h'`.
    obtain ⟨β, hβ, hβmax⟩ := exists_isMaxOn_kernelDual (H := H) hC S'
    rw [(isMinOn_cObjective_iff S' hβ hβmax).1 hh']
    have h1 : kernelDual H S ((Equiv.funSplitAt t ℝ).symm (α t, β)) ≤ kernelDual H S α :=
      hmax (hext_mem β hβ (α t) ⟨hα.1 t, hα.2 t⟩)
    have h2 : kernelDual H S' α' ≤ kernelDual H S' β := hβmax hα'
    rw [kernelDual_funSplitAt_symm, hα_eq] at h1
    refine le_of_mul_le_mul_left ?_ hpos
    linarith

/-- **The leave-one-out count.** If `α` maximizes the dual objective of the sample on the box
`[0, C]ⁿ` and, for each sample point `t`, `h' t` minimizes the objective with the same weight `C`
per point on the sample without `t`, then the number of points `t` that `h' t` misclassifies
(ties counted as errors, `y_t (h' t)(x_t) ≤ 0`) is at most the number of `t` with
`y_t ∑_{i ≠ t} αᵢ yᵢ K(x_t, xᵢ) ≤ 0`. -/
theorem card_filter_loo_nonpos_le_subtype [DecidableEq ι] (S : ι → X × Bool) {C : ℝ} {α : ι → ℝ}
    (hα : α ∈ Icc (0 : ι → ℝ) fun _ ↦ C) (hmax : IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α)
    (h' : ι → H) (hh' : ∀ t, IsMinOn (cObjective H C fun i : {i // i ≠ t} ↦ S i) univ (h' t)) :
    #{t | labelSign (S t).2 * h' t (S t).1 ≤ 0} ≤
      #{t | labelSign (S t).2 *
        ∑ i ∈ univ.erase t, α i * labelSign (S i).2 * RKHS.kernel H (S t).1 (S i).1 1 ≤ 0} :=
  card_filter_le_card_filter_of_le (p := fun x : ℝ ↦ x ≤ 0)
    (fun t ↦ labelSign_mul_sum_le_loo_subtype S hα hmax t (hh' t))
    fun _ _ hab hb ↦ hab.trans hb

end Subtype

section LeaveOneOut

variable {m : ℕ}

/-- The kernel expansion of a dual point of a sample of size `m + 1`, split at the point `t`: the
term of `t` plus the kernel expansion of the sample without `t`. -/
theorem kernelExpansion_insertNth (S : Fin (m + 1) → X × Bool) (t : Fin (m + 1)) (a : ℝ)
    (β : Fin m → ℝ) :
    kernelExpansion H S (t.insertNth a β) = (a * labelSign (S t).2) • RKHS.kerFun H (S t).1 1 +
      kernelExpansion H (fun i ↦ S (t.succAbove i)) β := by
  rw [kernelExpansion_def, kernelExpansion_def, Fin.sum_univ_succAbove _ t]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- **Deleting a point from the dual.** The dual objective of a sample of size `m + 1` at the
dual point `(β, a)`, with `a` the coordinate of the point `t`, is the dual objective of the sample
without `t` at `β`, plus `a - a y_t h_β(x_t) - a² K(x_t, x_t) / 2`, where `h_β` is the kernel
expansion of `β` on the sample without `t`. -/
theorem kernelDual_insertNth (S : Fin (m + 1) → X × Bool) (t : Fin (m + 1)) (a : ℝ)
    (β : Fin m → ℝ) :
    kernelDual H S (t.insertNth a β) = kernelDual H (fun i ↦ S (t.succAbove i)) β + a -
      a * (labelSign (S t).2 * kernelExpansion H (fun i ↦ S (t.succAbove i)) β (S t).1) -
        a ^ 2 * ‖RKHS.kerFun H (S t).1 1‖ ^ 2 / 2 := by
  rw [kernelDual_eq_sum_sub_norm_sq, kernelDual_eq_sum_sub_norm_sq, kernelExpansion_insertNth,
    Fin.sum_univ_succAbove _ t, norm_add_sq_real, real_inner_smul_left, RKHS.kerFun_inner,
    norm_smul]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Real.inner_apply,
    Real.norm_eq_abs, abs_mul, abs_labelSign, mul_one, mul_pow, sq_abs]
  ring

/-- **The Jaakkola–Haussler leave-one-out inequality.** Let `α` maximize the dual objective of a
sample `S` of size `m + 1` on the box `[0, C]^(m+1)`, and let `h'` minimize the objective with
weight `C` per point on the sample without its point `t`. Then
`y_t ∑_{i ≠ t} αᵢ yᵢ K(x_t, xᵢ) ≤ y_t h'(x_t)`. -/
theorem labelSign_mul_sum_le_loo (S : Fin (m + 1) → X × Bool) {C : ℝ}
    {α : Fin (m + 1) → ℝ} (hα : α ∈ Icc (0 : Fin (m + 1) → ℝ) fun _ ↦ C)
    (hmax : IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α) (t : Fin (m + 1)) (h' : H)
    (hh' : IsMinOn (cObjective H C fun i ↦ S (t.succAbove i)) univ h') :
    labelSign (S t).2 *
        ∑ i ∈ univ.erase t, α i * labelSign (S i).2 * RKHS.kernel H (S t).1 (S i).1 1 ≤
      labelSign (S t).2 * h' (S t).1 := by
  -- Reindex the sample without `t` from the subtype `{i // i ≠ t}` to `Fin m`.
  refine labelSign_mul_sum_le_loo_subtype S hα hmax t ?_
  have he : (fun i : {i // i ≠ t} ↦ S i) ∘ finSuccAboveEquiv t = fun i ↦ S (t.succAbove i) := by
    ext1 i
    simp [finSuccAboveEquiv_apply]
  rwa [← cObjective_comp_equiv C _ (finSuccAboveEquiv t), he]

/-- **The leave-one-out count.** Let `α` maximize the dual objective of a sample `S` of size
`m + 1` on the box `[0, C]^(m+1)`, and for each `t` let `h' t` minimize the objective with weight
`C` per point on the sample without `t`. The number of points `t` misclassified by `h' t`, ties
counted as errors, is at most the number of `t` with `y_t ∑_{i ≠ t} αᵢ yᵢ K(x_t, xᵢ) ≤ 0`. -/
theorem card_filter_loo_nonpos_le (S : Fin (m + 1) → X × Bool) {C : ℝ}
    {α : Fin (m + 1) → ℝ} (hα : α ∈ Icc (0 : Fin (m + 1) → ℝ) fun _ ↦ C)
    (hmax : IsMaxOn (kernelDual H S) (Icc 0 fun _ ↦ C) α) (h' : Fin (m + 1) → H)
    (hh' : ∀ t, IsMinOn (cObjective H C fun i ↦ S (t.succAbove i)) univ (h' t)) :
    #{t | labelSign (S t).2 * h' t (S t).1 ≤ 0} ≤
      #{t | labelSign (S t).2 *
        ∑ i ∈ univ.erase t, α i * labelSign (S i).2 * RKHS.kernel H (S t).1 (S i).1 1 ≤ 0} :=
  card_filter_le_card_filter_of_le (fun t ↦ labelSign_mul_sum_le_loo S hα hmax t (h' t) (hh' t))
    (p := (· ≤ (0 : ℝ))) antitone_le

end LeaveOneOut

end TauCeti

end KernelLeaveOneOut

section HardMarginLeaveOneOut

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

section Risk

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The misclassification risk of the affine classifier `p = (w, b)` under a measure `D` on
labelled points: the mass of the `(x, y)` with `y * (⟪w, x⟫ + b) ≤ 0`. Ties count as errors. -/
noncomputable def misclassRisk (D : Measure (E × ℝ)) (p : E × ℝ) : ℝ≥0∞ :=
  D {z | z.2 * (⟪p.1, z.1⟫ + p.2) ≤ 0}

/-- The defining formula of the misclassification risk. -/
theorem misclassRisk_def (D : Measure (E × ℝ)) (p : E × ℝ) :
    misclassRisk D p = D {z | z.2 * (⟪p.1, z.1⟫ + p.2) ≤ 0} :=
  (rfl)

/-- Scaling a classifier by a positive number does not change its misclassification risk. -/
@[simp]
theorem misclassRisk_smul_of_pos (D : Measure (E × ℝ)) (p : E × ℝ) {c : ℝ} (hc : 0 < c) :
    misclassRisk D (c • p) = misclassRisk D p := by
  have h (z : E × ℝ) : z.2 * (⟪(c • p).1, z.1⟫ + (c • p).2) =
      c * (z.2 * (⟪p.1, z.1⟫ + p.2)) := by
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]
    ring
  simp only [misclassRisk_def, h, ← not_lt, mul_pos_iff_of_pos_left hc]

/-- The misclassification risk is measurable in the classifier. -/
theorem measurable_misclassRisk [OpensMeasurableSpace E] [SecondCountableTopology E]
    (D : Measure (E × ℝ)) [SFinite D] : Measurable (misclassRisk D) := by
  have hB : MeasurableSet {q : (E × ℝ) × (E × ℝ) | q.2.2 * (⟪q.1.1, q.2.1⟫ + q.1.2) ≤ 0} := by
    refine measurableSet_le ?_ measurable_const
    fun_prop
  -- The section of this set at a classifier `p` is, by definition, the error set of `p`.
  exact measurable_measure_prodMk_left hB

end Risk

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- **The leave-one-out count.** Let `p` be a hard-margin solution of a sample of `m + 1 ≥ 2`
points and, for every `i`, let `q i` be one of the sample without its `i`-th point. Then the number
of `i` such that `q i` misclassifies the `i`-th point is at most the number of points on the margin
of `p`. The labels are arbitrary real numbers. -/
theorem IsHardMarginSolution.card_filter_nonpos_le_card_marginSet (hm : m ≠ 0)
    {x : Fin (m + 1) → E} {y : Fin (m + 1) → ℝ} {p : E × ℝ} (hp : IsHardMarginSolution x y p)
    {q : Fin (m + 1) → E × ℝ}
    (hq : ∀ i, IsHardMarginSolution (x ∘ i.succAbove) (y ∘ i.succAbove) (q i)) :
    ({i | y i * (⟪(q i).1, x i⟫ + (q i).2) ≤ 0} : Finset (Fin (m + 1))).card ≤
      (marginSet x y p).card := by
  have : NeZero m := ⟨hm⟩
  refine Finset.card_le_card fun i hi => by_contra fun him => ?_
  rw [Finset.mem_filter_univ] at hi
  refine hi.not_gt (hp.mul_inner_add_pos_of_comp (fun j hj => ?_) (hq i) i)
  rw [Fin.range_succAbove, mem_compl_singleton_iff]
  rintro rfl
  exact him hj

variable [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]

/-- The leave-one-out bound for a measurable `A`, with the hypothesis on `A` stated for the
subsamples of a sample of `m + 1` points. -/
private theorem lintegral_misclassRisk_le_of_measurable (D : Measure (E × ℝ)) [SigmaFinite D]
    (hm : m ≠ 0) {A : (Fin m → E × ℝ) → E × ℝ} (hAm : Measurable A)
    {A' : (Fin (m + 1) → E × ℝ) → E × ℝ}
    (hA : ∀ᵐ S ∂Measure.pi fun _ : Fin (m + 1) => D, ∀ i : Fin (m + 1),
      IsHardMarginSolution (fun j => (i.removeNth S j).1) (fun j => (i.removeNth S j).2)
        (A (i.removeNth S)))
    (hA' : ∀ᵐ S ∂Measure.pi fun _ : Fin (m + 1) => D,
      IsHardMarginSolution (fun i => (S i).1) (fun i => (S i).2) (A' S)) :
    ∫⁻ S, misclassRisk D (A S) ∂(Measure.pi fun _ : Fin m => D) ≤
      (∫⁻ S, ((marginSet (fun i => (S i).1) (fun i => (S i).2) (A' S)).card : ℝ≥0∞)
        ∂(Measure.pi fun _ : Fin (m + 1) => D)) / (m + 1) := by
  -- The pairs of a labelled point and a sample whose classifier errs on that point.
  let B : Set ((E × ℝ) × (Fin m → E × ℝ)) :=
    {z | z.1.2 * (⟪(A z.2).1, z.1.1⟫ + (A z.2).2) ≤ 0}
  have hB : MeasurableSet B := by
    refine measurableSet_le ?_ measurable_const
    fun_prop
  have hrisk : ∫⁻ S, misclassRisk D (A S) ∂(Measure.pi fun _ : Fin m => D) =
      ∫⁻ z, B.indicator 1 z ∂D.prod (Measure.pi fun _ : Fin m => D) := by
    rw [lintegral_indicator_one hB, Measure.prod_apply_symm hB]
    exact lintegral_congr fun S => misclassRisk_def D (A S)
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm, hrisk,
    ← sum_lintegral_eval_removeNth, ← lintegral_finsetSum]
  · refine lintegral_mono_ae ?_
    filter_upwards [hA, hA'] with S hS hS'
    have hcount := hS'.card_filter_nonpos_le_card_marginSet hm hS
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 hcount)
    simp [B, indicator_apply]
  · intro i _
    simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply] using (measurable_one.indicator hB).comp
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E × ℝ) i).measurable

/-- **The leave-one-out bound**, for arbitrary real labels. Let `D` be a σ-finite measure on
labelled points and `m ≠ 0`. Let `A` be an almost everywhere measurable map giving a hard-margin
solution of almost every feasible sample of `m` points, and `A'` a map, not necessarily measurable,
giving one of almost every sample of `m + 1` points; in particular almost every such sample is
feasible. Then the integral of the misclassification risk of `A` over the samples of `m` points is
at most the integral of the number of margin points of `A'` over the samples of `m + 1` points,
divided by `m + 1`. -/
theorem lintegral_misclassRisk_le_of_ae (D : Measure (E × ℝ)) [SigmaFinite D] (hm : m ≠ 0)
    {A : (Fin m → E × ℝ) → E × ℝ} (hAm : AEMeasurable A (Measure.pi fun _ : Fin m => D))
    {A' : (Fin (m + 1) → E × ℝ) → E × ℝ}
    (hA : ∀ᵐ S ∂Measure.pi fun _ : Fin m => D,
      (hardFeasible (fun i => (S i).1) (fun i => (S i).2)).Nonempty →
        IsHardMarginSolution (fun i => (S i).1) (fun i => (S i).2) (A S))
    (hA' : ∀ᵐ S ∂Measure.pi fun _ : Fin (m + 1) => D,
      IsHardMarginSolution (fun i => (S i).1) (fun i => (S i).2) (A' S)) :
    ∫⁻ S, misclassRisk D (A S) ∂(Measure.pi fun _ : Fin m => D) ≤
      (∫⁻ S, ((marginSet (fun i => (S i).1) (fun i => (S i).2) (A' S)).card : ℝ≥0∞)
        ∂(Measure.pi fun _ : Fin (m + 1) => D)) / (m + 1) := by
  have hmk : ∫⁻ S, misclassRisk D (A S) ∂(Measure.pi fun _ : Fin m => D) =
      ∫⁻ S, misclassRisk D (hAm.mk A S) ∂(Measure.pi fun _ : Fin m => D) :=
    lintegral_congr_ae (hAm.ae_eq_mk.fun_comp (misclassRisk D))
  rw [hmk]
  refine lintegral_misclassRisk_le_of_measurable D hm hAm.measurable_mk ?_ hA'
  -- Removing a point maps null sets to null sets, so almost every sample of `m + 1` points has
  -- only subsamples on which `A` is a solution.
  have hrem (i : Fin (m + 1)) : QuasiMeasurePreserving (fun S => i.removeNth S)
      (Measure.pi fun _ : Fin (m + 1) => D) (Measure.pi fun _ : Fin m => D) := by
    simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply] using Measure.quasiMeasurePreserving_snd.comp
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => D) i).quasiMeasurePreserving
  filter_upwards [hA', ae_all_iff.2 fun i => (hrem i).ae (hA.and hAm.ae_eq_mk)] with S hS hSA i
  rw [← (hSA i).2]
  exact (hSA i).1 ⟨A' S, mem_hardFeasible.2 fun j =>
    mem_hardFeasible.1 hS.mem_hardFeasible (i.succAbove j)⟩

/-- **The leave-one-out bound** for a hard-margin learning rule. Let `D` be a σ-finite measure on
labelled points whose labels are `±1` almost everywhere, let `m ≠ 0`, and suppose that almost every
sample of `m + 1` points is separable. Let `A` give, for every sample size `n`, a map returning a
hard-margin solution of every feasible sample of `n` points with labels `±1`, measurable for
`n = m`. Then the expected misclassification risk of the classifier learned from `m` points is at
most the expected number of support vectors of the one learned from `m + 1` points, divided by
`m + 1`. -/
theorem lintegral_misclassRisk_le (D : Measure (E × ℝ)) [SigmaFinite D]
    (hlab : ∀ᵐ z ∂D, z.2 = 1 ∨ z.2 = -1) (hm : m ≠ 0) (A : (n : ℕ) → (Fin n → E × ℝ) → E × ℝ)
    (hAm : Measurable (A m))
    (hA : ∀ n (S : Fin n → E × ℝ), (∀ i, (S i).2 = 1 ∨ (S i).2 = -1) →
      (hardFeasible (fun i => (S i).1) (fun i => (S i).2)).Nonempty →
        IsHardMarginSolution (fun i => (S i).1) (fun i => (S i).2) (A n S))
    (hsep : ∀ᵐ S ∂Measure.pi fun _ : Fin (m + 1) => D,
      (hardFeasible (fun i => (S i).1) (fun i => (S i).2)).Nonempty) :
    ∫⁻ S, misclassRisk D (A m S) ∂(Measure.pi fun _ : Fin m => D) ≤
      (∫⁻ S, ((marginSet (fun i => (S i).1) (fun i => (S i).2) (A (m + 1) S)).card : ℝ≥0∞)
        ∂(Measure.pi fun _ : Fin (m + 1) => D)) / (m + 1) := by
  have hlabels (n : ℕ) :
      ∀ᵐ S ∂Measure.pi fun _ : Fin n => D, ∀ i, (S i).2 = 1 ∨ (S i).2 = -1 :=
    Measure.ae_pi_of_ae fun _ => hlab
  refine lintegral_misclassRisk_le_of_ae D hm hAm.aemeasurable ((hlabels m).mono (hA m)) ?_
  filter_upwards [hlabels (m + 1), hsep] with S hS hfeas using hA (m + 1) S hS hfeas

end TauCeti

end HardMarginLeaveOneOut
