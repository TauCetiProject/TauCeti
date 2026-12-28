/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Complement
import TauCeti.LinearAlgebra.Submodule.Compl

/-!
# Topological complements in products

If `M = p ⊕ q` and `N = p' ⊕ q'` are topological direct sums, then so is
`M × N = (p × p') ⊕ (q × q')` (`Submodule.IsTopCompl.prod`): the projection of the product is the
product of the projections.
-/

public section

namespace Submodule

variable {R M N : Type*} [Ring R] [TopologicalSpace M] [TopologicalSpace N]
  [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- **Products of topological complements** are topological complements. -/
theorem IsTopCompl.prod {p q : Submodule R M} {p' q' : Submodule R N} (h : p.IsTopCompl q)
    (h' : p'.IsTopCompl q') : (p.prod p').IsTopCompl (q.prod q') := by
  have hc : IsCompl (p.prod p') (q.prod q') := h.isCompl.prod h'.isCompl
  refine ⟨hc, (h.continuous_projection.prodMap h'.continuous_projection).congr fun x ↦ ?_⟩
  -- `x` minus its candidate projection lies in `q × q'`.
  have hp : (p.projection q h.isCompl x.1, p'.projection q' h'.isCompl x.2) ∈ p.prod p' :=
    ⟨projection_apply_mem _ _, projection_apply_mem _ _⟩
  have hq : x - (p.projection q h.isCompl x.1, p'.projection q' h'.isCompl x.2) ∈ q.prod q' :=
    ⟨(projection_apply_eq_zero_iff h.isCompl).1 (by
        simp [projection_apply_of_mem_left h.isCompl (projection_apply_mem h.isCompl x.1)]),
      (projection_apply_eq_zero_iff h'.isCompl).1 (by
        simp [projection_apply_of_mem_left h'.isCompl (projection_apply_mem h'.isCompl x.2)])⟩
  have := projection_apply_of_mem_right hc hq
  rw [map_sub, projection_apply_of_mem_left hc hp, sub_eq_zero] at this
  exact this.symm

end Submodule
