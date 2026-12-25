/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.GroupTheory.FreeGroup.Sphere
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Sums of radial functions on a free group

For a finite type `α`, a function on `FreeGroup α` is radial when it depends only on the word
length `FreeGroup.norm g`. A radial function that vanishes outside a ball has finite support, and
its sum is a weighted sum over the radii, each radius `m` weighted by the size of the sphere
`FreeGroup.sphere m`.

## Main results

* `FreeGroup.tsum_apply_norm`: the sum over the free group of a function of the word length that
  vanishes from radius `N` on is `∑_{m < N} |S_m| F(m)`.
-/

public section

open Finset

namespace FreeGroup

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- **Sums of radial functions.** The sum over the free group of a function of the word length
that vanishes from radius `N` on is the sum over the radii `m < N` of `F m` weighted by the size of
the sphere of radius `m`. -/
theorem tsum_apply_norm {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (F : ℕ → M) {N : ℕ}
    (hF : ∀ m, N ≤ m → F m = 0) :
    ∑' g : FreeGroup α, F (norm g) = ∑ m ∈ range N, #(sphere (α := α) m) • F m := by
  rw [tsum_eq_sum (s := (range N).biUnion sphere) fun g hg ↦ hF _ ?_, sum_biUnion ?_]
  · exact sum_congr rfl fun m _ ↦ by
      rw [← sum_const]
      exact sum_congr rfl fun g hg ↦ by rw [mem_sphere.1 hg]
  · intro m _ m' _ hmm'
    exact disjoint_left.2 fun g h1 h2 ↦ hmm' ((mem_sphere.1 h1).symm.trans (mem_sphere.1 h2))
  · simpa using hg

end FreeGroup
