/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Prod.Inclusion
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# Continuity of the inclusions of `GL n A` and `GL n B` in `GL n (A × B)`

For topological semirings `A` and `B`, the embeddings `x ↦ (x, 1)` and `y ↦ (1, y)` of `GL n A` and
`GL n B` in `GL n (A × B)` are continuous for the units topologies.

## Main results

* `TauCeti.continuous_inlGL`, `TauCeti.continuous_inrGL`: the two embeddings are continuous.
-/

public section

namespace TauCeti

variable {n A B : Type*} [Fintype n] [DecidableEq n] [Semiring A] [TopologicalSpace A] [Semiring B]
  [TopologicalSpace B]

/-- The embedding `x ↦ (x, 1)` of `GL n A` in `GL n (A × B)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_inlGL : Continuous (inlGL (n := n) (A := A) B) :=
  (continuous_prodEquivGL_symm.comp (Continuous.prodMk_left 1)).congr fun x ↦
    (prodEquivGL n A B).symm_apply_eq.2 (prodEquivGL_inlGL x).symm

/-- The embedding `y ↦ (1, y)` of `GL n B` in `GL n (A × B)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_inrGL : Continuous (inrGL (n := n) (B := B) A) :=
  (continuous_prodEquivGL_symm.comp (Continuous.prodMk_right 1)).congr fun y ↦
    (prodEquivGL n A B).symm_apply_eq.2 (prodEquivGL_inrGL y).symm

end TauCeti
