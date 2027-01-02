/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Straight-line paths and contractible path spaces

Mathlib's `Path.segment a b` is the straight-line path from `a` to `b` in a real topological vector
space. This file records that the segments between continuously varying end points form a
continuous family of paths (`Path.segment_continuous_family`), in the form used by Mathlib's
`Path.trans_continuous_family` and `Path.symm_continuous_family`, and that the segment from `a` to
`b` is the concatenation of its two halves (`Path.segment_trans_segment_midpoint`).

It also shows that the space `Path a b` of paths between two points of a contractible space is
contractible (`Path.contractibleSpace`). For `a = b` this is the contractibility of the loop space
`Ω X a`. In particular this applies to real topological vector spaces.

## Main declarations

* `Path.segment_continuous_family`: segments between continuously varying end points form a
  continuous family of paths.
* `Path.segment_trans_segment_midpoint`: the segment from `a` to `b` is the segment from `a` to
  their midpoint followed by the segment from the midpoint to `b`.
* The instance `Path.contractibleSpace`: the space `Path a b` of paths in a contractible space is
  contractible; in particular so is the loop space `Ω X a`.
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

/-- **The path spaces of a contractible space are contractible.** Let `H` contract `X` onto `p`.
The path `γ`, that is `t ↦ H (0, γ t)`, is the image of one edge of the square `I × I` under
`(u, v) ↦ H (u, γ v)`. Deform this edge, with its end points fixed, to the path around the three
other edges. On these `u = 1`, `v = 0` or `v = 1`, so the resulting path does not depend on `γ`. -/
instance contractibleSpace {X : Type*} [TopologicalSpace X] [ContractibleSpace X] (a b : X) :
    ContractibleSpace (Path a b) := by
  obtain ⟨p, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic X).1 ‹_›
  -- At time `s` the edge is deformed to `t ↦ (u s t, v s t)`.
  let u (s t : I) : I :=
    Set.projIcc 0 1 zero_le_one (s * min 1 (min (3 * (t : ℝ)) (3 - 3 * (t : ℝ))))
  let v (s t : I) : I :=
    Set.projIcc 0 1 zero_le_one ((1 - s) * t + s * max 0 (min 1 (3 * (t : ℝ) - 1)))
  have hu : Continuous fun q : I × I => u q.1 q.2 := continuous_projIcc.comp (by fun_prop)
  have hv : Continuous fun q : I × I => v q.1 q.2 := continuous_projIcc.comp (by fun_prop)
  have hu₀ (s : I) : u s 0 = 0 := by simp [u]
  have hu₁ (s : I) : u s 1 = 0 := by simp [u]
  have hv₀ (s : I) : v s 0 = 0 := by simp [v]
  have hv₁ (s : I) : v s 1 = 1 := by
    have : (1 : ℝ) ≤ 3 - 1 := by norm_num
    simp [v, this]
  have huv (t : I) : u 1 t = 1 ∨ v 1 t = 0 ∨ v 1 t = 1 := by
    simp only [u, v, Set.Icc.coe_one, one_mul, sub_self, zero_mul, zero_add]
    rcases le_total (t : ℝ) (1 / 3) with h | h
    · refine .inr (.inl (Set.projIcc_of_le_left _ (max_le le_rfl ?_)))
      exact (min_le_right _ _).trans (by linarith)
    rcases le_total (t : ℝ) (2 / 3) with h' | h'
    · refine .inl (Set.projIcc_of_right_le _ (le_min le_rfl (le_min ?_ ?_))) <;> linarith
    · refine .inr (.inr (Set.projIcc_of_right_le _ (le_max_of_le_right (le_min le_rfl ?_))))
      linarith
  let K (q : I × Path a b) : Path a b :=
    { toFun := fun t => H (u q.1 t, q.2 (v q.1 t))
      continuous_toFun := by fun_prop
      source' := by simp [hv₀, hu₀]
      target' := by simp [hv₁, hu₁] }
  have hK : Continuous K := continuous_uncurry_iff.1 <| by
    -- `↿K` is evaluation at the pair, by definition of `Function.HasUncurry`.
    change Continuous fun q : (I × Path a b) × I => H (u q.1.1 q.2, q.1.2 (v q.1.1 q.2))
    fun_prop
  refine (contractible_iff_id_nullhomotopic _).2
    ⟨K (1, (PathConnectedSpace.joined a b).somePath), ⟨?_⟩⟩
  exact
    { toFun := K
      continuous_toFun := hK
      map_zero_left := fun γ => Path.ext (funext fun t => by simp [K, u, v])
      map_one_left := fun γ => Path.ext (funext fun t => by
        rcases huv t with h | h | h <;> simp [K, h]) }

end Path
