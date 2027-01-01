/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Closed subspaces of finite codimension and maps with dense range

A closed subspace of finite codimension spans the whole space together with any dense subspace
(`Submodule.sup_eq_top_of_dense`). So if it spans the whole space together with the values of a
continuous linear map `T`, then the values of `T` on the range of a continuous linear map with dense
range are enough (`Submodule.sup_range_comp_eq_top_of_denseRange`). In transversality arguments this
replaces a space of smooth perturbations by a Banach space that is dense in it.
-/

public section

namespace Submodule

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  {S : Submodule 𝕜 E}

/-- If a closed subspace `S` of finite codimension and the range of a continuous linear map `T`
together span the whole space, then so do `S` and the range of `T ∘ f`, for every continuous linear
map `f` with dense range. -/
theorem sup_range_comp_eq_top_of_denseRange {X Y : Type*} [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y]
    (hS : IsClosed (S : Set E)) [FiniteDimensional 𝕜 (E ⧸ S)] {T : X →L[𝕜] E} {f : Y →L[𝕜] X}
    (hf : DenseRange f) (hT : S ⊔ T.range = ⊤) : S ⊔ (T.comp f).range = ⊤ := by
  -- The closure of the left-hand side contains `S` and, the range of `f` being dense, that of `T`.
  have hD : Dense ((S ⊔ (T.comp f).range : Submodule 𝕜 E) : Set E) := by
    rw [dense_iff_topologicalClosure_eq_top, ← top_le_iff, ← hT]
    refine sup_le (le_sup_left.trans (le_topologicalClosure _)) ?_
    rintro _ ⟨x, rfl⟩
    exact map_mem_closure T.continuous (hf x) fun _ ⟨q, hq⟩ ↦ hq ▸ mem_sup_right ⟨q, rfl⟩
  rw [← sup_eq_top_of_dense hS hD, ← sup_assoc, sup_idem]

end Submodule
