/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Straight-line paths in a real topological vector space

Mathlib's `Path.segment a b` is the straight-line path from `a` to `b` in a real topological vector
space. This file records that the segments between continuously varying end points form a
continuous family of paths (`Path.segment_continuous_family`), in the form used by Mathlib's
`Path.trans_continuous_family` and `Path.symm_continuous_family`, and that the segment from `a` to
`b` is the concatenation of its two halves (`Path.segment_trans_segment_midpoint`).

It also shows that the space `Path a b` of paths from `a` to `b` is contractible
(`Path.contractibleSpace_of_module`): the straight-line homotopy from a path `γ` to the segment
`Path.segment a b` fixes the end points at all times. For `a = b` this is the contractibility of
the loop space `Ω E a`.

## Main declarations

* `Path.segment_continuous_family`: segments between continuously varying end points form a
  continuous family of paths.
* `Path.segment_trans_segment_midpoint`: the segment from `a` to `b` is the segment from `a` to
  their midpoint followed by the segment from the midpoint to `b`.
* The instance `Path.contractibleSpace_of_module`: the space `Path a b` of paths in a real
  topological vector space is contractible; in particular so is the loop space `Ω E e`.
-/

public section

open scoped unitInterval

namespace Path

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- The segments between continuously varying end points form a continuous family of paths. -/
theorem segment_continuous_family {Y : Type*} [TopologicalSpace Y] {f g : Y → E}
    (hf : Continuous f) (hg : Continuous g) : Continuous ↿fun y => Path.segment (f y) (g y) := by
  -- `↿` of a family of paths is evaluation at the pair, by definition of `Function.HasUncurry`
  change Continuous fun q : Y × I => Path.segment (f q.1) (g q.1) q.2
  simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
  fun_prop

/-- The segment from `a` to `b` is the segment from `a` to their midpoint followed by the segment
from the midpoint to `b`. -/
theorem segment_trans_segment_midpoint (a b : E) :
    (Path.segment a (midpoint ℝ a b)).trans (Path.segment (midpoint ℝ a b) b) =
      Path.segment a b := by
  ext t
  simp only [trans_apply, Path.segment_apply, midpoint, AffineMap.lineMap_apply_module,
    invOf_eq_inv]
  split_ifs <;> module

variable {a b : E}

/-- The paths between two points of a real topological vector space are contractible, through
the straight-line homotopy onto the segment between them, which fixes the end points. For `a = b`
this is the contractibility of the loop space `Ω E a`. -/
instance contractibleSpace_of_module : ContractibleSpace (Path a b) := by
  -- At time `s`, the point `(1 - s) γ + s [a, b]` of the straight line from `γ` to the segment.
  let K : C(I × Path a b, Path a b) :=
    { toFun := fun q =>
        { toFun := fun t => (1 - (q.1 : ℝ)) • q.2 t + (q.1 : ℝ) • Path.segment a b t
          continuous_toFun := by fun_prop
          source' := by simp [← add_smul]
          target' := by simp [← add_smul] }
      continuous_toFun := continuous_uncurry_iff.1 <| by
        -- `↿` of this family of paths is evaluation at the pair, by definition of
        -- `Function.HasUncurry`, and that evaluation is the formula above by definition
        change Continuous fun p : (I × Path a b) × I =>
          (1 - (p.1.1 : ℝ)) • p.1.2 p.2 + (p.1.1 : ℝ) • Path.segment a b p.2
        fun_prop }
  refine (contractible_iff_id_nullhomotopic _).2 ⟨Path.segment a b, ⟨?_⟩⟩
  exact
    { toContinuousMap := K
      map_zero_left := fun γ => Path.ext (funext fun t => by simp [K])
      map_one_left := fun γ => Path.ext (funext fun t => by simp [K]) }

end Path
