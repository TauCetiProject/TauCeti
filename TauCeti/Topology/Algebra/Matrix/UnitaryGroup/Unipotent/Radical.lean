/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnipotentRadical
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# The subgroup `Matrix.unipotentRadical J A` is closed

Over a Hausdorff topological star ring, `Matrix.unipotentRadical J A` is closed in `GL_n(R)`
(`Matrix.isClosed_unipotentRadical`): it is the closed group `Matrix.unitaryGroupOf J` cut out by
equations between continuous functions of the matrix.

## Attribution

Adapted from `New.isClosed_unipotentRadical` in
`src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean` of [lsernau/grh-lean][grh] at `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC).

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean
-/

public section

namespace Matrix

variable {n m R : Type*} [Fintype n] [DecidableEq n] [Semiring R] [StarRing R]
  {J : Matrix n n R} {A : Matrix n m R}

/-- Over a Hausdorff topological star ring `unipotentRadical J A` is closed in `GL_n(R)`. -/
theorem isClosed_unipotentRadical [TopologicalSpace R] [IsTopologicalSemiring R]
    [ContinuousStar R] [T2Space R] : IsClosed (unipotentRadical J A : Set (GL n R)) := by
  -- It is the closed unitary group cut out by equations between continuous functions.
  have hc : Continuous fun g : GL n R ↦ (g : Matrix n n R) := Units.continuous_val
  have h : (unipotentRadical J A : Set (GL n R)) =
      (unitaryGroupOf J : Set (GL n R)) ∩ {g : GL n R | (g : Matrix n n R) * A = A} ∩
        ⋂ v ∈ {v : n → R | (Aᴴ * J) *ᵥ v = 0}, ⋂ w ∈ {w : n → R | (Aᴴ * J) *ᵥ w = 0},
          {g : GL n R | star w ⬝ᵥ J *ᵥ ((g : Matrix n n R) *ᵥ v) = star w ⬝ᵥ J *ᵥ v} := by
    ext g
    simp only [SetLike.mem_coe, mem_unipotentRadical_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter, and_assoc]
    exact Iff.rfl.and <| Iff.rfl.and
      ⟨fun h v hv w hw ↦ h v w hv hw, fun h v w hv hw ↦ h v hv w hw⟩
  rw [h]
  refine ((isClosed_unitaryGroupOf J).inter (isClosed_eq ?_ continuous_const)).inter <|
    isClosed_biInter fun v _ ↦ isClosed_biInter fun w _ ↦ isClosed_eq ?_ continuous_const
  · exact hc.matrix_mul continuous_const
  · exact continuous_const.dotProduct (continuous_const.matrix_mulVec
      (hc.matrix_mulVec continuous_const))

end Matrix
