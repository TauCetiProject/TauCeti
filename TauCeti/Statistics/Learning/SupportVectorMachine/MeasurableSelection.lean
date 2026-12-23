/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Statistics.Learning.SupportVectorMachine.HardMargin

-- Proof-only: continuity of the inner product along filters, and of the square root.
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Real.Sqrt

/-!
# Continuity and a measurable choice of hard-margin solutions

Let `x : ι → E` be a finite family of points of a real inner product space with real labels
`y : ι → ℝ`, and consider the hard-margin problem: minimize `‖w‖` over the pairs `(w, b)` with
`1 ≤ y i * (⟪w, x i⟫ + b)` for every `i` (`TauCeti.hardFeasible`,
`TauCeti.IsHardMarginSolution`). This file shows that its solutions depend continuously on the
points, and deduces that a hard-margin solution can be chosen measurably in the sample. Such a
measurable learning rule is what the expected risk of the hard-margin classifier, and the
leave-one-out bound comparing it with the number of support vectors, are stated for.

The continuity comes from a perturbation argument that needs no compactness, so `E` may have any
dimension. If the points move by at most `ε`, a feasible pair `(w, b)` stays feasible once it is
divided by `1 - ‖w‖ ε` (up to the size of the labels). Applied to a solution for the old points,
this bounds the weight norm of a solution for the new ones from above. Applied to a solution for
the new points, it gives a feasible pair for the old ones, and the parallelogram law at the
midpoint of that pair and the old solution bounds the distance between the two weight vectors.
For labels `±1` with both labels present the offset is then squeezed between the values that the
margin points of the two classes force on it.

For the measurable choice, the samples with labels `±1`, both present, and a feasible problem form
a measurable set, on which the hard-margin solution is unique and, by the above, continuous: the
labels are locally constant there. On a sample with a single label `c` the pair
`(0, ∑ i, y i) = (0, m c)` is a solution, and it depends continuously on the sample.

The leave-one-out bound for hard-margin classifiers is Theorem 5.4 of Mohri, Rostamizadeh and
Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT Press, 2018, p. 86; it integrates the
risk of the learning rule over samples. The continuity of the solution and the measurable choice
are proved here.

## Main results

* `TauCeti.inv_smul_mem_hardFeasible_of_mem_hardFeasible`: feasibility survives moving the points,
  after scaling.
* `TauCeti.IsHardMarginSolution.norm_fst_sub_fst_sq_le`: a feasible pair `q` and a solution `p`
  satisfy `‖q.1 - p.1‖ ^ 2 ≤ 2 * (‖q.1‖ ^ 2 - ‖p.1‖ ^ 2)`.
* `TauCeti.IsHardMarginSolution.tendsto_fst`: for arbitrary real labels, the weight vector of a
  hard-margin solution depends continuously on the points.
* `TauCeti.IsHardMarginSolution.tendsto`: for labels `±1` with both labels present, the
  hard-margin solution depends continuously on the points.
* `TauCeti.isOpen_setOf_hardFeasible_nonempty`: the samples with a feasible hard-margin problem
  form an open set.
* `TauCeti.exists_measurable_isHardMarginSolution`: for a separable space `E` with its Borel
  σ-algebra, some measurable map on the samples returns a hard-margin solution on every sample
  with labels `±1` whose problem is feasible.
-/

public section

open Filter Finset Set Topology
open scoped RealInnerProductSpace

namespace TauCeti

section Seminormed

variable {ι : Type*} {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x x' : ι → E} {y : ι → ℝ} {p p' q : E × ℝ}

/-! ### Moving the points -/

/-- Moving the points from `x` to `x'` lowers the constraint value `y i * (⟪w, x i⟫ + b)` of a
pair `(w, b)` by at most `|y i| * ‖x' i - x i‖ * ‖w‖`. -/
private theorem sub_le_mul_inner_add_of_move (q : E × ℝ) (i : ι) :
    y i * (⟪q.1, x i⟫ + q.2) - |y i| * ‖x' i - x i‖ * ‖q.1‖ ≤ y i * (⟪q.1, x' i⟫ + q.2) := by
  have h : y i * (⟪q.1, x' i⟫ + q.2) = y i * (⟪q.1, x i⟫ + q.2) + y i * ⟪q.1, x' i - x i⟫ := by
    rw [inner_sub_right]
    ring
  have h2 : |y i * ⟪q.1, x' i - x i⟫| ≤ |y i| * ‖x' i - x i‖ * ‖q.1‖ := by
    rw [abs_mul, mul_assoc, mul_comm ‖x' i - x i‖]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  linarith [neg_abs_le (y i * ⟪q.1, x' i - x i⟫)]

/-- If every constraint value of `q` is at least `c > 0`, then `q / c` is feasible. -/
private theorem inv_smul_mem_hardFeasible {c : ℝ} (hc : 0 < c)
    (h : ∀ i, c ≤ y i * (⟪q.1, x i⟫ + q.2)) : c⁻¹ • q ∈ hardFeasible x y := by
  refine mem_hardFeasible.2 fun i => ?_
  have key : y i * (⟪(c⁻¹ • q).1, x i⟫ + (c⁻¹ • q).2) = c⁻¹ * (y i * (⟪q.1, x i⟫ + q.2)) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left]
    ring
  rw [key, ← inv_mul_cancel₀ hc.ne']
  exact mul_le_mul_of_nonneg_left (h i) (inv_nonneg.2 hc.le)

/-- **Feasibility survives moving the points.** If `q = (w, b)` is feasible for the points `x`,
the points `x'` satisfy `|y i| * ‖x' i - x i‖ ≤ η` for every `i`, and `‖w‖ * η < 1`, then
`q / (1 - ‖w‖ * η)` is feasible for the points `x'`. The labels are arbitrary real numbers. -/
theorem inv_smul_mem_hardFeasible_of_mem_hardFeasible (hq : q ∈ hardFeasible x y) {η : ℝ}
    (hη : ∀ i, |y i| * ‖x' i - x i‖ ≤ η) (hlt : ‖q.1‖ * η < 1) :
    (1 - ‖q.1‖ * η)⁻¹ • q ∈ hardFeasible x' y := by
  refine inv_smul_mem_hardFeasible (sub_pos.2 hlt) fun i => ?_
  have h1 := mem_hardFeasible.1 hq i
  have h2 := sub_le_mul_inner_add_of_move (x := x) (x' := x') (y := y) q i
  have h3 := mul_le_mul_of_nonneg_right (hη i) (norm_nonneg q.1)
  linarith

/-- If `q = (w, b)` is feasible for the points `x`, a hard-margin solution `p'` for points `x'`
with `|y i| * ‖x' i - x i‖ ≤ η` for every `i` and `‖w‖ * η < 1` has
`‖p'.1‖ ≤ ‖w‖ / (1 - ‖w‖ * η)`. -/
private theorem IsHardMarginSolution.norm_fst_le_of_move (hp' : IsHardMarginSolution x' y p')
    (hq : q ∈ hardFeasible x y) {η : ℝ} (hη : ∀ i, |y i| * ‖x' i - x i‖ ≤ η)
    (hlt : ‖q.1‖ * η < 1) : ‖p'.1‖ ≤ (1 - ‖q.1‖ * η)⁻¹ * ‖q.1‖ := by
  have h := hp'.norm_le (inv_smul_mem_hardFeasible_of_mem_hardFeasible hq hη hlt)
  rwa [Prod.smul_fst, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (sub_pos.2 hlt).le)] at h

/-- **Quadratic growth at a solution.** If `p` solves the hard-margin problem and `q` is
feasible, then `‖q.1 - p.1‖ ^ 2 ≤ 2 * (‖q.1‖ ^ 2 - ‖p.1‖ ^ 2)`. The labels are arbitrary real
numbers. -/
theorem IsHardMarginSolution.norm_fst_sub_fst_sq_le (hp : IsHardMarginSolution x y p)
    (hq : q ∈ hardFeasible x y) : ‖q.1 - p.1‖ ^ 2 ≤ 2 * (‖q.1‖ ^ 2 - ‖p.1‖ ^ 2) := by
  -- The midpoint of `q` and `p` is feasible, hence no shorter than `p`.
  have hle := hp.norm_le (convex_hardFeasible x y hq hp.mem_hardFeasible (by norm_num : (0 : ℝ) ≤
    1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, ← smul_add, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hle
  have h2 : (2 * ‖p.1‖) ^ 2 ≤ ‖q.1 + p.1‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  linarith [parallelogram_law_with_norm ℝ q.1 p.1]

/-! ### Continuity of the solution -/

/-- The distance between the weight vectors of a solution `p` for the points `x` and of a pair
`p'` feasible for the points `x'`, where `|y i| * ‖x' i - x i‖ ≤ η` for every `i`, in terms of a
bound `U` on `‖p'.1‖` with `U * η < 1`. -/
private theorem IsHardMarginSolution.norm_fst_sub_fst_le_of_move
    (hp : IsHardMarginSolution x y p) (hp' : p' ∈ hardFeasible x' y) {η U : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ i, |y i| * ‖x' i - x i‖ ≤ η) (hU : ‖p'.1‖ ≤ U) (hUη : U * η < 1) :
    ‖p'.1 - p.1‖ ≤ ((1 - U * η)⁻¹ - 1) * U + √(2 * (((1 - U * η)⁻¹ * U) ^ 2 - ‖p.1‖ ^ 2)) := by
  have hAη : ‖p'.1‖ * η ≤ U * η := mul_le_mul_of_nonneg_right hU hη0
  have hwη : 0 ≤ ‖p'.1‖ * η := mul_nonneg (norm_nonneg _) hη0
  -- Rescaled by `t`, the pair `p'` is feasible for the points `x`.
  have hq := inv_smul_mem_hardFeasible_of_mem_hardFeasible hp' (x' := x)
    (fun i => by rw [norm_sub_rev]; exact hη i) (hAη.trans_lt hUη)
  set t := (1 - ‖p'.1‖ * η)⁻¹
  have ht1 : 1 ≤ t := (one_le_inv₀ (by linarith)).2 (by linarith)
  have htT : t ≤ (1 - U * η)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have htn : ‖t • p'.1‖ ≤ (1 - U * η)⁻¹ * U := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul htT hU (norm_nonneg _) (by linarith)
  have hB := hp.norm_fst_sub_fst_sq_le hq
  rw [Prod.smul_fst] at hB
  have h1 : ‖p'.1 - t • p'.1‖ ≤ ((1 - U * η)⁻¹ - 1) * U := by
    rw [← one_smul ℝ p'.1, smul_smul, mul_one, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    exact mul_le_mul (by linarith) hU (norm_nonneg _) (by linarith)
  have h2 : ‖t • p'.1 - p.1‖ ≤ √(2 * (((1 - U * η)⁻¹ * U) ^ 2 - ‖p.1‖ ^ 2)) := by
    refine Real.le_sqrt_of_sq_le (hB.trans ?_)
    have := pow_le_pow_left₀ (norm_nonneg _) htn 2
    linarith
  calc ‖p'.1 - p.1‖ ≤ ‖p'.1 - t • p'.1‖ + ‖t • p'.1 - p.1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add h1 h2

/-! ### Continuity of the solution -/

/-- **Continuity of the weight vector.** For arbitrary real labels `y`, let `p` solve the
hard-margin problem for the points `x`, and let `ps a` solve it for points `xs a` that tend to
`x` along a filter `l`. Then the weight vectors `(ps a).1` tend to `p.1`. -/
theorem IsHardMarginSolution.tendsto_fst [Finite ι] {α : Type*} {l : Filter α}
    {xs : α → ι → E} {ps : α → E × ℝ} (hp : IsHardMarginSolution x y p)
    (hx : Tendsto xs l (𝓝 x)) (hps : ∀ᶠ a in l, IsHardMarginSolution (xs a) y (ps a)) :
    Tendsto (fun a => (ps a).1) l (𝓝 p.1) := by
  have := Fintype.ofFinite ι
  set r := ‖p.1‖
  -- The size `η a` of the move from `x` to `xs a`, weighted by the labels.
  set η : α → ℝ := fun a => ∑ i, |y i| * ‖xs a i - x i‖
  have hη0 : ∀ a, 0 ≤ η a := fun a => sum_nonneg fun i _ => by positivity
  have hηle : ∀ a i, |y i| * ‖xs a i - x i‖ ≤ η a := fun a i =>
    single_le_sum (f := fun i => |y i| * ‖xs a i - x i‖) (fun j _ => by positivity) (mem_univ i)
  have hηt : Tendsto η l (𝓝 0) := by
    have := tendsto_finsetSum (univ : Finset ι) fun i _ =>
      ((tendsto_pi_nhds.1 hx i).sub (tendsto_const_nhds (x := x i))).norm.const_mul |y i|
    simpa using this
  -- `U a` bounds the weight norm of `ps a`; the bound on `‖(ps a).1 - p.1‖` tends to `0`.
  set U : α → ℝ := fun a => (1 - r * η a)⁻¹ * r
  have hUt : Tendsto U l (𝓝 r) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hηt.const_mul r)).inv₀ (by simp)
    simpa using this.mul_const r
  have hTt : Tendsto (fun a => (1 - U a * η a)⁻¹) l (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hUt.mul hηt)).inv₀ (by simp)
  have hg : Tendsto (fun a => ((1 - U a * η a)⁻¹ - 1) * U a +
      √(2 * (((1 - U a * η a)⁻¹ * U a) ^ 2 - r ^ 2))) l (𝓝 0) := by
    have := ((hTt.sub_const 1).mul hUt).add
      ((((hTt.mul hUt).pow 2).sub_const (r ^ 2)).const_mul 2).sqrt
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [hps, (hηt.const_mul r).eventually_lt_const (show r * 0 < 1 by simp),
    (hUt.mul hηt).eventually_lt_const (show r * 0 < 1 by simp)] with a hsol hrη hUη
  exact hp.norm_fst_sub_fst_le_of_move hsol.mem_hardFeasible (hη0 a) (hηle a)
    (hsol.norm_fst_le_of_move hp.mem_hardFeasible (hηle a) hrη) hUη

end Seminormed

section Normed

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : ι → E} {y : ι → ℝ} {p : E × ℝ}

/-- **Continuity of the hard-margin solution.** For labels `±1` with both labels present, let `p`
solve the hard-margin problem for the points `x`, and let `ps a` solve it for points `xs a` that
tend to `x` along a filter `l`. Then `ps a` tends to `p`. -/
theorem IsHardMarginSolution.tendsto [Finite ι] {α : Type*} {l : Filter α}
    {xs : α → ι → E} {ps : α → E × ℝ} (hp : IsHardMarginSolution x y p)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hpos : ∃ i, y i = 1) (hneg : ∃ i, y i = -1)
    (hx : Tendsto xs l (𝓝 x)) (hps : ∀ᶠ a in l, IsHardMarginSolution (xs a) y (ps a)) :
    Tendsto ps l (𝓝 p) := by
  have := Fintype.ofFinite ι
  have hw := hp.tendsto_fst hx hps
  -- Margin points `i` and `j` of `p` labelled `1` and `-1` determine the offset `p.2`.
  obtain ⟨i₀, hi₀⟩ := hpos
  obtain ⟨j₀, hj₀⟩ := hneg
  obtain ⟨i, hi, him⟩ := hp.exists_mem_marginSet hy ⟨i₀, hi₀⟩ ⟨j₀, hj₀⟩ i₀
  obtain ⟨j, hj, hjm⟩ := hp.exists_mem_marginSet hy ⟨i₀, hi₀⟩ ⟨j₀, hj₀⟩ j₀
  rw [hi₀] at hi
  rw [hj₀] at hj
  rw [mem_marginSet, hi] at him
  rw [mem_marginSet, hj] at hjm
  -- Feasibility squeezes the offset of `ps a` between two values that tend to `p.2`.
  have hlo : Tendsto (fun a => 1 - ⟪(ps a).1, xs a i⟫) l (𝓝 p.2) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).sub (hw.inner (tendsto_pi_nhds.1 hx i)) using 2
    linarith
  have hhi : Tendsto (fun a => -1 - ⟪(ps a).1, xs a j⟫) l (𝓝 p.2) := by
    convert (tendsto_const_nhds (x := (-1 : ℝ))).sub (hw.inner (tendsto_pi_nhds.1 hx j)) using 2
    linarith
  have hb : Tendsto (fun a => (ps a).2) l (𝓝 p.2) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
      filter_upwards [hps] with a ha
    · have := TauCeti.mem_hardFeasible.1 ha.mem_hardFeasible i
      rw [hi] at this
      linarith
    · have := TauCeti.mem_hardFeasible.1 ha.mem_hardFeasible j
      rw [hj] at this
      linarith
  exact hw.prodMk_nhds hb

/-! ### A measurable choice of solutions -/

/-- **The feasible samples form an open set.** The samples `S : ι → E × ℝ`, with points
`(S i).1` and labels `(S i).2`, whose hard-margin problem is feasible form an open set. -/
theorem isOpen_setOf_hardFeasible_nonempty [Finite ι] :
    IsOpen {S : ι → E × ℝ | (hardFeasible (fun i => (S i).1) (fun i => (S i).2)).Nonempty} := by
  -- A feasible pair, doubled, satisfies every constraint strictly.
  have h : {S : ι → E × ℝ | (hardFeasible (fun i => (S i).1) (fun i => (S i).2)).Nonempty} =
      ⋃ q : E × ℝ, ⋂ i, {S | 1 < (S i).2 * (⟪q.1, (S i).1⟫ + q.2)} := by
    ext S
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨(2 : ℝ) • q, fun i => ?_⟩
      have := mem_hardFeasible.1 hq i
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left]
      linarith
    · rintro ⟨q, hq⟩
      exact ⟨q, mem_hardFeasible.2 fun i => (hq i).le⟩
  rw [h]
  exact isOpen_iUnion fun q => isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    (by fun_prop)

/-- The samples with labels `±1`, both labels present, and a feasible hard-margin problem. -/
private def twoClassFeasible : Set (ι → E × ℝ) :=
  {S | (∀ i, (S i).2 = 1 ∨ (S i).2 = -1) ∧ (∃ i, (S i).2 = 1) ∧ (∃ i, (S i).2 = -1) ∧
    (hardFeasible (fun i => (S i).1) (fun i => (S i).2)).Nonempty}

open Classical in
/-- Some hard-margin solution of the sample `S`, or `0` if there is none. -/
private noncomputable def someSolution (S : ι → E × ℝ) : E × ℝ :=
  if h : ∃ p, IsHardMarginSolution (fun i => (S i).1) (fun i => (S i).2) p then h.choose else 0

/-- On the samples of `twoClassFeasible`, `someSolution` is a hard-margin solution. -/
private theorem isHardMarginSolution_someSolution [Finite ι] {S : ι → E × ℝ}
    (hS : S ∈ (twoClassFeasible : Set (ι → E × ℝ))) :
    IsHardMarginSolution (fun i => (S i).1) (fun i => (S i).2) (someSolution S) := by
  obtain ⟨hy, hpos, hneg, hfeas⟩ := hS
  have hex := exists_isHardMarginSolution hy hpos hneg
    ((hardFeasible_nonempty_iff hy hpos hneg).1 hfeas)
  rw [someSolution, dite_eq_left hex]
  exact hex.choose_spec

/-- The set `twoClassFeasible` is measurable: closed conditions on the labels, and the open
condition of feasibility. -/
private theorem measurableSet_twoClassFeasible [Finite ι] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] :
    MeasurableSet (twoClassFeasible : Set (ι → E × ℝ)) := by
  have h1 : IsClosed {S : ι → E × ℝ | ∀ i, (S i).2 = 1 ∨ (S i).2 = -1} := by
    simp only [ofPred_forall, ofPred_or]
    exact isClosed_iInter fun i => (isClosed_eq (by fun_prop) continuous_const).union
      (isClosed_eq (by fun_prop) continuous_const)
  have h2 (c : ℝ) : IsClosed {S : ι → E × ℝ | ∃ i, (S i).2 = c} := by
    simp only [ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq (by fun_prop) continuous_const
  simp only [twoClassFeasible, ofPred_and]
  exact h1.measurableSet.inter ((h2 1).measurableSet.inter
    ((h2 (-1)).measurableSet.inter isOpen_setOf_hardFeasible_nonempty.measurableSet))

/-- `someSolution` is continuous on `twoClassFeasible`: there the labels are locally constant
and the solution is unique. -/
private theorem continuousOn_someSolution [Finite ι] :
    ContinuousOn (someSolution (ι := ι) (E := E)) twoClassFeasible := by
  intro S₀ hS₀
  obtain ⟨hy, hpos, hneg, -⟩ := id hS₀
  -- Near `S₀`, the samples of `twoClassFeasible` carry the labels of `S₀`.
  have hlab : ∀ᶠ S in 𝓝[twoClassFeasible] S₀, (fun i => (S i).2) = fun i => (S₀ i).2 := by
    have hnear : ∀ᶠ S in 𝓝 S₀, ∀ i, dist (S i).2 (S₀ i).2 < 1 := eventually_all.2 fun i =>
      Metric.tendsto_nhds.1 (((continuous_apply i).snd).tendsto S₀) 1 one_pos
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with S hS hSG
    funext i
    have h := hS i
    rw [Real.dist_eq] at h
    rcases hSG.1 i with h' | h' <;> rcases hy i with h'' | h'' <;> simp only [h', h''] at h ⊢ <;>
      norm_num at h
  have hsol : ∀ᶠ S in 𝓝[twoClassFeasible] S₀,
      IsHardMarginSolution (fun i => (S i).1) (fun i => (S₀ i).2) (someSolution S) := by
    filter_upwards [hlab, self_mem_nhdsWithin] with S hS hSG
    rw [← hS]
    exact isHardMarginSolution_someSolution hSG
  exact (isHardMarginSolution_someSolution hS₀).tendsto hy hpos hneg
    (((continuous_pi fun i => (continuous_apply i).fst).tendsto S₀).mono_left
      nhdsWithin_le_nhds) hsol

/-- With labels `±1` that are not both present, `(0, ∑ i, y i)` solves the hard-margin problem:
for a single label `c` on `m ≥ 1` points every constraint value is `c * (m * c) = m`. -/
private theorem isHardMarginSolution_zero_sum [Fintype ι] (hy : ∀ i, y i = 1 ∨ y i = -1)
    (h : ¬((∃ i, y i = 1) ∧ ∃ i, y i = -1)) : IsHardMarginSolution x y (0, ∑ i, y i) := by
  refine isHardMarginSolution_iff.2 ⟨mem_hardFeasible.2 fun i => ?_, fun q _ => by simp⟩
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  rcases hy i with hi | hi
  · have hall : ∀ j, y j = 1 := fun j => (hy j).resolve_right fun hj => h ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    simpa [hall] using hcard
  · have hall : ∀ j, y j = -1 := fun j => (hy j).resolve_left fun hj => h ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
    simpa [hall] using hcard

/-- **A measurable choice of hard-margin solutions.** Let `E` be separable, with its Borel
σ-algebra. Some measurable map `A` on the samples `S : ι → E × ℝ`, with points `(S i).1` and
labels `(S i).2`, returns a solution of the hard-margin problem of `S` for every sample with labels
`±1` whose hard-margin problem is feasible. -/
theorem exists_measurable_isHardMarginSolution [Finite ι] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] :
    ∃ A : (ι → E × ℝ) → E × ℝ, Measurable A ∧ ∀ S : ι → E × ℝ,
      (∀ i, (S i).2 = 1 ∨ (S i).2 = -1) →
      (hardFeasible (fun i => (S i).1) (fun i => (S i).2)).Nonempty →
      IsHardMarginSolution (fun i => (S i).1) (fun i => (S i).2) (A S) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨twoClassFeasible.piecewise someSolution fun S => (0, ∑ i, (S i).2), ?_,
    fun S hy hS => ?_⟩
  · exact continuousOn_someSolution.measurable_piecewise (by fun_prop : Continuous fun
      S : ι → E × ℝ => ((0 : E), ∑ i, (S i).2)).continuousOn measurableSet_twoClassFeasible
  · by_cases hG : S ∈ (twoClassFeasible : Set (ι → E × ℝ))
    · rw [piecewise_eq_of_mem _ _ _ hG]
      exact isHardMarginSolution_someSolution hG
    · rw [piecewise_eq_of_notMem _ _ _ hG]
      exact isHardMarginSolution_zero_sum hy fun h => hG ⟨hy, h.1, h.2, hS⟩

end Normed

end TauCeti
