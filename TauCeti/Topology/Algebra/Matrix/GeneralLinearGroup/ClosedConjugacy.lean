/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Semisimple
import TauCeti.Topology.Instances.Matrix

/-!
# Closed conjugacy classes in the general linear group

Over a Hausdorff topological field `K`, the conjugacy class in `GL n K` of a semisimple element `γ`
is closed: it consists of the elements with the characteristic polynomial of `γ` that are roots of
the minimal polynomial of `γ`.

## Main results

* `Matrix.GeneralLinearGroup.isClosed_conjugatesOf_of_isSemisimple`: a semisimple element of
  `GL n K` has a closed conjugacy class.
* `Matrix.GeneralLinearGroup.isClosed_conjugatesOf_of_squarefree_charpoly`: so has an element with
  squarefree characteristic polynomial.
-/

public section

open Polynomial

namespace Matrix.GeneralLinearGroup

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [TopologicalSpace K]
  [IsTopologicalRing K] [T2Space K] {γ : GL n K}

/-- **Closed conjugacy classes of `GL n K`.** A semisimple element of `GL n K` has a closed
conjugacy class, over any Hausdorff topological field `K`. -/
theorem isClosed_conjugatesOf_of_isSemisimple (hγ : Module.End.IsSemisimple γ.val.toLin') :
    IsClosed (conjugatesOf γ) := by
  have hset : conjugatesOf γ = Units.val ⁻¹' ({A : Matrix n n K | A.charpoly = γ.val.charpoly} ∩
      {A | aeval A (minpoly K γ.val) = 0}) := by
    ext g
    refine ⟨fun h ↦ ⟨charpoly_eq_of_isConj (IsConj.units_val_iff.2 h), ?_⟩, fun ⟨h, h'⟩ ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := isConj_iff.1 h
      have := aeval_algHom_apply
        (MulSemiringAction.toAlgHom K (Matrix n n K) (ConjAct.toConjAct c)) γ.val (minpoly K γ.val)
      simpa [ConjAct.units_smul_def] using this
    · -- `g` is a root of the squarefree minimal polynomial of `γ`, hence semisimple.
      have hg : Module.End.IsSemisimple g.val.toLin' :=
        Module.End.isSemisimple_of_squarefree_aeval_eq_zero
          (by simpa only [toLin'_apply', minpoly_mulVecLin] using hγ.minpoly_squarefree) (by
            rw [show g.val.toLin' = toLinAlgEquiv' g.val from LinearMap.ext fun v ↦ by simp,
              aeval_algHom_apply]
            exact (congrArg _ h').trans (map_zero _))
      exact (isConj_iff_charpoly_eq_of_isSemisimple _ hγ hg).2 h.symm
  rw [hset]
  exact ((isClosed_setOf_charpoly_eq _).inter
    (isClosed_eq (minpoly K γ.val).continuous_aeval continuous_const)).preimage Units.continuous_val

/-- An element of `GL n K` whose characteristic polynomial is squarefree has a closed conjugacy
class, over any Hausdorff topological field `K`. -/
theorem isClosed_conjugatesOf_of_squarefree_charpoly (hγ : Squarefree γ.val.charpoly) :
    IsClosed (conjugatesOf γ) :=
  isClosed_conjugatesOf_of_isSemisimple <|
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hγ (by
      simpa only [toLin'_apply', charpoly_mulVecLin] using
        LinearMap.aeval_self_charpoly γ.val.toLin')

end Matrix.GeneralLinearGroup
