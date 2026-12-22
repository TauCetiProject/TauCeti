/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Continuous lifts through exact sequences of groups

Two continuous maps with the same image in the quotient differ by a continuous kernel-valued
map when the kernel homomorphism is a topological embedding. This compares lifts without
requiring a continuous section of the quotient map.
-/

public section

open Topology

variable {X A B C : Type*} [TopologicalSpace X] [MulOneClass A] [TopologicalSpace A] [Group B]
  [TopologicalSpace B] [IsTopologicalGroup B] [MulOneClass C]

/-- **Two continuous lifts differ by a continuous cochain of the kernel**: if `i` is a topological
embedding onto the kernel of `q`, two continuous functions `b, b'` with the same image under `q`
satisfy `b' x = i (m x) * b x` for a continuous `m`. -/
theorem Function.MulExact.exists_continuous_eq_mul {i : A →* B} {q : B →* C}
    (hexact : Function.MulExact i q) (hi : IsEmbedding i) {b b' : X → B}
    (hb : Continuous b) (hb' : Continuous b')
    (hbb' : ∀ x, q (b' x) = q (b x)) : ∃ m : X → A, Continuous m ∧ ∀ x, b' x = i (m x) * b x := by
  have hmem (x : X) : b' x * (b x)⁻¹ ∈ Set.range i := by
    rw [← hexact, map_mul, hbb', ← map_mul, mul_inv_cancel, _root_.map_one]
  choose m hm using hmem
  refine ⟨m, hi.continuous_iff.2 ?_, fun x ↦ by rw [hm, inv_mul_cancel_right]⟩
  exact (hb'.mul hb.inv).congr fun x ↦ (hm x).symm

