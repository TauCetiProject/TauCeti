/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.SimpleRing.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Lattice

/-!
# Subspaces of a simple algebra stable under a spanning set

Let `A` be a simple algebra over a commutative ring `K` and `S ⊆ A` a set spanning `A` over `K`.
A `K`-submodule `N` of `A` with `s * a * t ∈ N` for all `s, t ∈ S` and `a ∈ N` is stable under
multiplication by all of `A` on either side, hence a two-sided ideal, and so is `⊥` or `⊤`.

For `A = End_K(V)` and `S` the operators by which a group acts on an absolutely irreducible
representation `V`, this says that a subspace of `V ⊗ V^*` stable under `T ↦ ρ(g₂) ∘ T ∘ ρ(g₁)`
for all `g₁, g₂ ∈ G` is `0` or everything: `V ⊗ V^*` is irreducible under the action of `G × G`
by `T ↦ ρ(g₂) ∘ T ∘ ρ(g₁)⁻¹`.

## Main results

* `IsSimpleRing.eq_bot_or_eq_top_of_mul_mul_mem`: a submodule of a simple algebra stable under
  two-sided multiplication by a spanning set is `⊥` or `⊤`.
-/

public section

namespace IsSimpleRing

variable {K A : Type*} [CommRing K] [Ring A] [Module K A] [IsScalarTower K A A]
  [SMulCommClass K A A]
  [IsSimpleRing A]

/-- **Subspaces of a simple algebra stable under a spanning set.** In a simple `K`-algebra `A`, a
`K`-submodule `N` with `s * a * t ∈ N` for all `a ∈ N` and all `s, t` in a set `S` spanning `A`
over `K` is `⊥` or `⊤`. -/
theorem eq_bot_or_eq_top_of_mul_mul_mem {S : Set A} (hS : Submodule.span K S = ⊤)
    (N : Submodule K A) (hN : ∀ s ∈ S, ∀ t ∈ S, ∀ a ∈ N, s * a * t ∈ N) : N = ⊥ ∨ N = ⊤ := by
  -- First let the left factor range over the span of `S`, then the right factor.
  have hleft (x : A) : ∀ t ∈ S, ∀ a ∈ N, x * a * t ∈ N := by
    induction (hS ▸ Submodule.mem_top : x ∈ Submodule.span K S) using Submodule.span_induction with
    | mem s hs => exact hN s hs
    | zero => simp
    | add x y _ _ hx hy =>
      intro t ht a ha
      rw [add_mul, add_mul]
      exact N.add_mem (hx t ht a ha) (hy t ht a ha)
    | smul c x _ hx =>
      intro t ht a ha
      rw [smul_mul_assoc, smul_mul_assoc]
      exact N.smul_mem c (hx t ht a ha)
  have hmul (x y : A) {a : A} (ha : a ∈ N) : x * a * y ∈ N := by
    induction (hS ▸ Submodule.mem_top : y ∈ Submodule.span K S) using Submodule.span_induction with
    | mem t ht => exact hleft x t ht a ha
    | zero => simp
    | add y z _ _ hy hz =>
      rw [mul_add]
      exact N.add_mem hy hz
    | smul c y _ hy =>
      rw [mul_smul_comm]
      exact N.smul_mem c hy
  let I : TwoSidedIdeal A := .mk' N N.zero_mem N.add_mem N.neg_mem
    (fun {x y} hy ↦ by simpa using hmul x 1 hy) (fun {x y} hx ↦ by simpa using hmul 1 y hx)
  have hI (a : A) : a ∈ I ↔ a ∈ N := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a
  rcases IsSimpleOrder.eq_bot_or_eq_top I with h | h
  · refine Or.inl ((Submodule.eq_bot_iff N).mpr fun a ha ↦ ?_)
    rw [← TwoSidedIdeal.mem_bot, ← h, hI]
    exact ha
  · refine Or.inr (Submodule.eq_top_iff'.mpr fun a ↦ ?_)
    rw [← hI, h]
    exact TwoSidedIdeal.mem_top A

end IsSimpleRing
