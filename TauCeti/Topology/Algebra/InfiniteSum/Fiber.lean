/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coset.Fiber
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Sums over fibers of a group homomorphism

Left translation by a point of a fiber transports sums from the kernel to that fiber, with a
scalar factor when the two weights differ by one. The result uses the same convention for
nonsummable families as `tsum`.
-/

public section

/-- If the weight `w` on the fiber through `a` pulls back under left translation to `r` times
`v` on the kernel, its sum is `r` times the sum of `v`. -/
theorem MonoidHom.tsum_fiber_eq_mul_tsum_ker {G H K : Type*} [Group G] [MulOneClass H]
    [DivisionSemiring K] [TopologicalSpace K] [IsTopologicalSemiring K] [T2Space K]
    (f : G →* H) {a : G} {b : H} (ha : f a = b) (w : G → K) (v : f.ker → K) (r : K)
    (hw : ∀ t : f.ker, w (a * t) = r * v t) :
    ∑' x : {x // f x = b}, w x = r * ∑' t : f.ker, v t := by
  calc
    ∑' x : {x // f x = b}, w x = ∑' t : f.ker, w ((f.subtypeFiberEquivKer ha).symm t) :=
      ((f.subtypeFiberEquivKer ha).symm.tsum_eq _).symm
    _ = ∑' t : f.ker, r * v t := tsum_congr fun t ↦ by
      rw [MonoidHom.subtypeFiberEquivKer_symm_apply, hw]
    _ = r * ∑' t : f.ker, v t := tsum_mul_left
