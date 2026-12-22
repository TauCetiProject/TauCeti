/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Expanding a continuous linear form along a reproducing family

Let `(eⱼ)` be a finite family of vectors of a topological module `W` over a commutative semiring
`R`, and `(δʲ)` a family of continuous linear forms on `W` which reproduces every vector,
`∑ⱼ δʲ(v) eⱼ = v`; a basis and its coordinate forms are an example, and so is a frame of a vector
bundle with its dual frame at a point where the frame is not cut off. Then every continuous linear
form `L` on `W` is `∑ⱼ L(eⱼ) δʲ`. This is the continuous counterpart, for a general reproducing
family rather than a basis, of Mathlib's `Module.Basis.sum_dual_apply_smul_coord`.

## Main results

* `ContinuousLinearMap.sum_apply_smul_eq_of_forall_sum_smul_eq`: `∑ⱼ L(eⱼ) δʲ = L` when
  `∑ⱼ δʲ(v) eⱼ = v` for every `v`.
-/

public section

namespace ContinuousLinearMap

/-- **Expansion of a continuous linear form along a reproducing family.** If the forms `δʲ` and the
vectors `eⱼ` satisfy `∑ⱼ δʲ(v) eⱼ = v` for every `v`, then every continuous linear form `L` is
`∑ⱼ L(eⱼ) δʲ`. -/
theorem sum_apply_smul_eq_of_forall_sum_smul_eq {R W ι : Type*} [CommSemiring R]
    [TopologicalSpace R] [IsTopologicalSemiring R] [AddCommMonoid W] [Module R W]
    [TopologicalSpace W] [Fintype ι] (L : W →L[R] R) {e : ι → W} {δ : ι → W →L[R] R}
    (h : ∀ v, ∑ j, δ j v • e j = v) :
    ∑ j, L (e j) • δ j = L := by
  refine ext fun v ↦ ?_
  simpa [mul_comm] using congrArg L (h v)

end ContinuousLinearMap
