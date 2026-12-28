/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Bases
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Positivity

/-!
# Sequences with arbitrarily long runs in every open set

A dense sequence visits every nonempty open set, but may leave it at the next step. In a nonempty
separable space there is also a sequence that stays in every nonempty open set for arbitrarily many
consecutive terms (`TauCeti.exists_seq_forall_isOpen_exists_run`): repeat the terms of a dense
sequence in blocks of growing length, each term being used in infinitely many blocks.

Such a sequence makes the tails of a series small along suitable indices: if the coefficients of a
series depend on the distances `dist x (a j)`, then for every `x` there are arbitrarily long
stretches of small coefficients. The construction of planar sets of zero area containing a segment
in every direction uses this for sequences in `[0, 1]`.
-/

public section

open Set TopologicalSpace

namespace TauCeti

/-- In a nonempty separable space there is a sequence that has, in every nonempty open set `U`,
runs of consecutive terms of every length `L`. -/
theorem exists_seq_forall_isOpen_exists_run (X : Type*) [TopologicalSpace X] [SeparableSpace X]
    [Nonempty X] :
    ∃ a : ℕ → X, ∀ U : Set X, IsOpen U → U.Nonempty → ∀ L : ℕ, ∃ n, ∀ j < L, a (n + j) ∈ U := by
  -- On the block `2 ^ m ≤ j < 2 ^ (m + 1)` the sequence is constant, equal to the term of a dense
  -- sequence whose index is the first component of `m` under the pairing of `ℕ × ℕ` with `ℕ`.
  refine ⟨fun j ↦ denseSeq X (Nat.log 2 j).unpair.1, fun U hU hne L ↦ ?_⟩
  obtain ⟨i, hi⟩ := (denseRange_denseSeq X).exists_mem_open hU hne
  refine ⟨2 ^ Nat.pair i L, fun j hj ↦ ?_⟩
  have hlt : j < 2 ^ Nat.pair i L :=
    hj.trans ((Nat.right_le_pair i L).trans_lt Nat.lt_two_pow_self)
  have hlog : Nat.log 2 (2 ^ Nat.pair i L + j) = Nat.pair i L :=
    (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by positivity⟩)).2 ⟨by omega, by rw [pow_succ]; omega⟩
  simpa [hlog] using hi

end TauCeti
