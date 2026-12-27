/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Algebra.Star.Real
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Abel
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Topology.Instances.Matrix

/-!
# Paths and limits of symmetric matrices

The catenation and the reversal of paths of symmetric matrices consist of symmetric matrices
(`Matrix.isSymm_path_trans`, `Matrix.isSymm_path_symm`), and so does the straight-line path between
two symmetric matrices with entries in a real topological vector space
(`Matrix.isSymm_segment`).

For eventually symmetric matrices, finitely many quadratic evaluations determine the limit
(`Matrix.tendsto_of_isSymm_of_tendsto_dotProduct_mulVec_add_sub`). If every quadratic form
converges, the matrices converge without a prescribed limit
(`Matrix.exists_tendsto_of_forall_tendsto_dotProduct_mulVec`). For real matrices with
positive semidefinite increments it suffices that each quadratic form is bounded above
(`Matrix.exists_tendsto_of_posSemidef_succ_sub`).
-/

public section

open scoped unitInterval

namespace Matrix

variable {n : Type*}

/-- The catenation of two paths of symmetric matrices consists of symmetric matrices. -/
theorem isSymm_path_trans {α : Type*} [TopologicalSpace α] {S₀ S₁ S₂ : Matrix n n α}
    {S : Path S₀ S₁} {T : Path S₁ S₂} (hS : ∀ t, (S t).IsSymm) (hT : ∀ t, (T t).IsSymm)
    (t : I) : ((S.trans T) t).IsSymm := by
  rw [Path.trans_apply]
  split_ifs
  exacts [hS _, hT _]

/-- The reversal of a path of symmetric matrices consists of symmetric matrices. -/
theorem isSymm_path_symm {α : Type*} [TopologicalSpace α] {S₀ S₁ : Matrix n n α}
    {S : Path S₀ S₁} (hS : ∀ t, (S t).IsSymm) (t : I) : (S.symm t).IsSymm := by
  rw [Path.symm_apply]
  exact hS _

/-- The matrices along the segment between two symmetric matrices are symmetric. -/
theorem isSymm_segment {α : Type*} [AddCommGroup α] [Module ℝ α] [TopologicalSpace α]
    [ContinuousAdd α] [ContinuousSMul ℝ α] {S₀ S₁ : Matrix n n α} (hS₀ : S₀.IsSymm)
    (hS₁ : S₁.IsSymm) (t : I) : (Path.segment S₀ S₁ t).IsSymm := by
  rw [Path.segment_apply, AffineMap.lineMap_apply_module]
  exact (hS₀.smul _).add (hS₁.smul _)

open Filter Topology in
/-- Recover the limit of eventually symmetric matrices from the limits of their quadratic
forms on the half-sums and half-differences of coordinate vectors. Their difference gives
the corresponding entry even over a noncommutative ring. Only subtraction needs to be continuous. -/
theorem tendsto_of_isSymm_of_tendsto_dotProduct_mulVec_add_sub {α R : Type*}
    [Fintype n] [DecidableEq n] [Ring R] [Invertible (2 : R)] [TopologicalSpace R]
    [ContinuousSub R] {l : Filter α} {V : α → Matrix n n R} {P Q : Matrix n n R}
    (hV : ∀ᶠ k in l, (V k).IsSymm)
    (hp : ∀ i j, let x : n → R := Pi.single i (⅟2) + Pi.single j (⅟2)
      Tendsto (fun k => x ⬝ᵥ V k *ᵥ x) l (𝓝 (P i j)))
    (hq : ∀ i j, let x : n → R := Pi.single i (⅟2) - Pi.single j (⅟2)
      Tendsto (fun k => x ⬝ᵥ V k *ᵥ x) l (𝓝 (Q i j))) :
    Tendsto V l (𝓝 (P - Q)) := by
  refine tendsto_iff_tendsto_apply.mpr fun i j => ((hp i j).sub (hq i j)).congr' ?_
  filter_upwards [hV] with k hk
  rw [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct]
  simp only [dotProduct_add, dotProduct_sub]
  simp only [single_dotProduct, mulVec, dotProduct_single]
  rw [hk.apply i j]
  -- Each cross term has a half on either side of the entry.
  calc
    _ = 2 * (⅟2 * (V k i j * ⅟2)) * 2 := by rw [two_mul, mul_two]; abel
    _ = V k i j := by rw [mul_invOf_cancel_left, invOf_mul_cancel_right]

open Filter Topology in
/-- An eventually symmetric family of matrices converges if all its quadratic forms converge.
The coefficient ring need not be commutative. It suffices that subtraction is continuous
and `2` is a unit. -/
theorem exists_tendsto_of_forall_tendsto_dotProduct_mulVec {α R : Type*} [Fintype n]
    [Ring R] [TopologicalSpace R] [ContinuousSub R] {l : Filter α}
    {V : α → Matrix n n R} (h₂ : IsUnit (2 : R)) (hv : ∀ᶠ j in l, (V j).IsSymm)
    (h : ∀ x : n → R, ∃ c, Tendsto (fun j => x ⬝ᵥ V j *ᵥ x) l (𝓝 c)) :
    ∃ D, Tendsto V l (𝓝 D) := by
  classical
  let := h₂.invertible
  choose c hc using h
  let e (i : n) : n → R := Pi.single i (⅟2)
  refine ⟨_, tendsto_of_isSymm_of_tendsto_dotProduct_mulVec_add_sub
    (P := Matrix.of fun i j => c (e i + e j)) (Q := Matrix.of fun i j => c (e i - e j))
    hv ?_ ?_⟩
  all_goals
    intro i j
    rw [Matrix.of_apply]
    exact hc _

open Filter Topology in
/-- A sequence of real matrices with positive semidefinite increments converges if each
quadratic form is bounded above. The initial matrix need not be symmetric. -/
theorem exists_tendsto_of_posSemidef_succ_sub [Fintype n] {V : ℕ → Matrix n n ℝ}
    (hm : ∀ j, (V (j + 1) - V j).PosSemidef)
    (hb : ∀ x : n → ℝ, BddAbove (Set.range fun j => x ⬝ᵥ V j *ᵥ x)) :
    ∃ D, Tendsto V atTop (𝓝 D) := by
  -- Subtract the initial matrix so that polarization applies to the differences.
  have hv (j : ℕ) : (V j - V 0).PosSemidef := by
    induction j with
    | zero => rw [sub_self]; exact PosSemidef.zero
    | succ j ih =>
      rw [← sub_add_sub_cancel (V (j + 1)) (V j) (V 0)]
      exact (hm j).add ih
  have hq (x : n → ℝ) : ∃ c, Tendsto (fun j => x ⬝ᵥ (V j - V 0) *ᵥ x) atTop (𝓝 c) := by
    have h : Monotone (fun j => x ⬝ᵥ V j *ᵥ x) := by
      refine monotone_nat_of_le_succ fun j => ?_
      simpa only [star_trivial] using (hm j).dotProduct_mulVec_le_of_sub x
    simp only [sub_mulVec, dotProduct_sub]
    exact ⟨_, (tendsto_atTop_ciSup h (hb x)).sub_const (x ⬝ᵥ V 0 *ᵥ x)⟩
  obtain ⟨D, ht⟩ := exists_tendsto_of_forall_tendsto_dotProduct_mulVec
    (V := fun j => V j - V 0) (l := atTop) (by norm_num)
    (Eventually.of_forall fun j => (hv j).isHermitian.isSymm) hq
  exact ⟨D + V 0, by simpa only [sub_add_cancel] using ht.add_const (V 0)⟩

end Matrix
