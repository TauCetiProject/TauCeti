/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Limits of selections from a family of submodules

A selection belongs to the given submodule eventually along a filter. Its limit belongs
to every closed submodule that contains the given submodules frequently.
-/

public section

open Filter Set
open scoped Topology

namespace Submodule

variable {R E α : Type*} [Semiring R] [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
  [Module R E] [ContinuousConstSMul R E] {V W : α → Submodule R E} {l : Filter α}

/-- Limits of all convergent choices of vectors in a family of subspaces. -/
noncomputable def selectionLimit (l : Filter α) (V : α → Submodule R E) : Submodule R E where
  carrier := {x | ∃ f : α → E, (∀ᶠ t in l, f t ∈ V t) ∧ Tendsto f l (𝓝 x)}
  zero_mem' := ⟨fun _ ↦ 0, Eventually.of_forall fun t ↦ (V t).zero_mem, tendsto_const_nhds⟩
  add_mem' := by
    rintro x y ⟨f, hf, hx⟩ ⟨g, hg, hy⟩
    exact ⟨fun t ↦ f t + g t, (hf.and hg).mono fun t h ↦ (V t).add_mem h.1 h.2, hx.add hy⟩
  smul_mem' := by
    rintro r x ⟨f, hf, hx⟩
    exact ⟨fun t ↦ r • f t, hf.mono fun t h ↦ (V t).smul_mem r h, hx.const_smul r⟩

theorem mem_selectionLimit_iff {x : E} :
    x ∈ selectionLimit l V ↔ ∃ f : α → E, (∀ᶠ t in l, f t ∈ V t) ∧ Tendsto f l (𝓝 x) :=
  Iff.rfl

theorem selectionLimit_mono (h : ∀ᶠ t in l, W t ≤ V t) :
    selectionLimit l W ≤ selectionLimit l V := by
  rintro x ⟨f, hf, hx⟩
  exact ⟨f, (hf.and h).mono fun _ ht ↦ ht.2 ht.1, hx⟩

theorem selectionLimit_le_of_isClosed {A : Submodule R E} (ha : IsClosed (A : Set E))
    (h : ∃ᶠ t in l, V t ≤ A) : selectionLimit l V ≤ A := by
  rintro x ⟨f, hf, hx⟩
  exact ha.mem_of_frequently_of_tendsto ((h.and_eventually hf).mono fun _ ht ↦ ht.1 ht.2) hx

end Submodule
