/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Span

/-!
# Division modulo a maximal ideal

Modulo a maximal (left) ideal `P`, every element outside `P` generates the whole ring, so every
residue class is a multiple of it (`Ideal.IsMaximal.exists_sub_mul_mem`).
-/

public section

namespace Ideal.IsMaximal

variable {R : Type*} [Ring R] {P : Ideal R}

/-- Modulo a maximal (left) ideal `P`, every residue class is a multiple of the class of any
`s ∉ P`. -/
theorem exists_sub_mul_mem (hP : P.IsMaximal) {s : R} (hs : s ∉ P) (t : R) :
    ∃ a, t - a * s ∈ P := by
  have h : P ⊔ Ideal.span {s} = ⊤ := hP.out.2 _ (lt_iff_le_and_exists_mem_notMem.mpr
    ⟨le_sup_left, s, Submodule.mem_sup_right (Ideal.mem_span_singleton_self s), hs⟩)
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp (h ▸ Submodule.mem_top : t ∈ P ⊔ _)
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hq
  exact ⟨a, by rwa [add_sub_cancel_right]⟩

end Ideal.IsMaximal
