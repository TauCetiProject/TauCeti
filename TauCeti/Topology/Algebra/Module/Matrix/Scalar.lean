/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.Matrix

/-!
# The continuous action of a scalar matrix

Over a semiring `R`, the scalar matrix `r • 1` acts on vectors `x : ι → M` with entries in an
`R`-module `M` by multiplication by `r`: `Matrix.smulVecHom (r • 1) M x = r • x`
(`Matrix.smulVecHom_smul_one_apply`). This complements `Matrix.smulVecHom_one`, the case `r = 1`.
For `R = ℤ` and `M = AddCircle p` it identifies the multiplication map `x ↦ r • x` of a torus with
the map induced by an integer matrix.
-/

public section

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] (M : Type*) [AddCommMonoid M]
  [Module R M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul R M]

/-- The scalar matrix `r • 1` acts by multiplication by `r`. For an integer `r` and a torus
`M = AddCircle p`, this is the multiplication map `x ↦ r • x` of the torus. -/
@[simp]
theorem smulVecHom_smul_one_apply (r : R) (x : ι → M) :
    (r • (1 : Matrix ι ι R)).smulVecHom M x = r • x := by
  ext i
  simp [Matrix.one_apply, ite_smul]

end Matrix
