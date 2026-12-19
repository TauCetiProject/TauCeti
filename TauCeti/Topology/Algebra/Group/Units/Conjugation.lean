/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Units.Conjugation
public import TauCeti.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Closed kernels of conjugation actions

For a closed subgroup of the units of a topological ring, the condition that
conjugation fixes each element of `V` modulo a closed submodule `W` is closed.
-/

public section

open Set

namespace Subgroup

variable {R A : Type*} [CommRing R] [Ring A] [Module R A] {H : Subgroup Aˣ}
  {V W : Submodule R A} {hW : ∀ g ∈ H, ∀ y ∈ W, g.val * y * ↑(g⁻¹) ∈ W}

/-- The kernel is closed if the ambient subgroup and the submodule `W` are closed. -/
theorem isClosed_conjugationKernel [TopologicalSpace A] [IsTopologicalRing A]
    (hH : IsClosed (H : Set Aˣ)) (hw : IsClosed (W : Set A)) :
    IsClosed (conjugationKernel H V W hW : Set Aˣ) := by
  have he : (conjugationKernel H V W hW : Set Aˣ) = (H : Set Aˣ) ∩
      ⋂ y ∈ V, (fun g : Aˣ ↦ g.val * y * ↑(g⁻¹) - y) ⁻¹' (W : Set A) := by
    ext g
    simp only [mem_inter_iff, mem_iInter, mem_preimage, SetLike.mem_coe,
      mem_conjugationKernel_iff]
  rw [he]
  exact hH.inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    hw.preimage ((Units.continuous_conj_apply _).sub continuous_const))

end Subgroup
