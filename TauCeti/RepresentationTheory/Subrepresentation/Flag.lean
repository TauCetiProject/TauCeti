/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.RepresentationTheory.Submodule
public import Mathlib.RepresentationTheory.Subrepresentation

/-!
# Subrepresentations as terms of a flag

Let `b` be a finite basis of a representation of a monoid `G` over a semifield `K`. If the image of
`K[G]` contains all operators that are upper triangular for `b`, then the only stable subspaces are
the terms of the flag of `b`. It is enough to ask this for the operators that send one basis vector
to an earlier or equal one and the other basis vectors to `0`, because they span the others.

## Main results

* `Subrepresentation.exists_flag_eq`: every subrepresentation is a term of the flag of `b`.
-/

public section

open Module

/-- **Stable subspaces are terms of a flag.** Let `b` be a basis of a representation such that every
operator sending a basis vector `b i` to an earlier or equal `b j`, and the other basis vectors to
`0`, comes from the monoid algebra. Then every subrepresentation is a term of the flag of `b`. -/
theorem Subrepresentation.exists_flag_eq {K G W : Type*} [Semifield K] [Monoid G] [AddCommMonoid W]
    [Module K W] {n : ℕ} {σ : Representation K G W} {b : Basis (Fin n) K W}
    (hb : ∀ i j, j ≤ i → (b.coord i).smulRight (b j) ∈ σ.asAlgebraHom.range)
    (X : Subrepresentation σ) : ∃ i, b.flag i = X.toSubmodule := by
  have h (i : Fin (n + 1)) (hX : X.toSubmodule ≤ b.flag i) : ∃ i, b.flag i = X.toSubmodule := by
    induction i using Fin.induction with
    | zero => exact ⟨0, (le_bot_iff.mp (by simpa using hX) ▸ by simp)⟩
    | succ i ih =>
      by_cases hXi : X.toSubmodule ≤ b.flag i.castSucc
      · exact ih hXi
      obtain ⟨x, hx, hxi⟩ := not_le_iff_exists_mem_notMem.mp hXi
      rw [b.mem_flag_iff_repr_eq_zero] at hxi
      push Not at hxi
      obtain ⟨l, hil, hl⟩ := hxi
      refine ⟨i.succ, le_antisymm (b.flag_le_iff.mpr fun j hj ↦ ?_) hX⟩
      obtain ⟨a, ha⟩ := (AlgHom.mem_range _).mp
        (hb l j ((Fin.castSucc_lt_succ_iff.mp hj).trans hil))
      refine (X.toSubmodule.smul_mem_iff hl).mp ?_
      have hax := σ.asAlgebraHom_mem_of_forall_mem X.toSubmodule X.apply_mem_toSubmodule x hx a
      rwa [ha] at hax
  exact h (.last n) (by simp)
