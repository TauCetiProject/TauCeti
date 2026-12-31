/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Semisimple
import TauCeti.Topology.Instances.Matrix

/-!
# Closed conjugacy classes in the general linear group

Over a Hausdorff topological field `K`, the conjugacy class in `GL n K` of an element with
squarefree characteristic polynomial is closed: it consists of all elements with the same
characteristic polynomial.

## Main results

* `Matrix.GeneralLinearGroup.isClosed_conjugatesOf_of_squarefree_charpoly`: an element of `GL n K`
  with squarefree characteristic polynomial has a closed conjugacy class.
-/

public section

open Polynomial

namespace Matrix.GeneralLinearGroup

/-- **Closed conjugacy classes of `GL n K`.** An element of `GL n K` whose characteristic polynomial
is squarefree has a closed conjugacy class, over any Hausdorff topological field `K`. -/
theorem isClosed_conjugatesOf_of_squarefree_charpoly {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] {γ : GL n K}
    (hγ : Squarefree γ.val.charpoly) : IsClosed (conjugatesOf γ) := by
  have hss {g : GL n K} (hg : g.val.charpoly = γ.val.charpoly) :
      Module.End.IsSemisimple g.val.toLin' :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero (hg ▸ hγ) (by
      simpa only [toLin'_apply', charpoly_mulVecLin] using
        LinearMap.aeval_self_charpoly g.val.toLin')
  have hset : conjugatesOf γ = Units.val ⁻¹' {A : Matrix n n K | A.charpoly = γ.val.charpoly} := by
    ext g
    exact ⟨fun h ↦ charpoly_eq_of_isConj (IsConj.units_val_iff.2 h),
      fun h ↦ (isConj_iff_charpoly_eq_of_isSemisimple _ (hss rfl) (hss h)).2 h.symm⟩
  rw [hset]
  exact (isClosed_setOf_charpoly_eq _).preimage Units.continuous_val

end Matrix.GeneralLinearGroup
