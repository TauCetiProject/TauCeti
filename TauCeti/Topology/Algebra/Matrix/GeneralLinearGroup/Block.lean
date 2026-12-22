/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Topology.Algebra.Group.Units

/-!
# Continuity of block diagonal invertible matrices

The homomorphism `TauCeti.fromBlocksGL : GL m R × GL n R →* GL (m ⊕ n) R`, `(a, b) ↦ diag(a, b)`,
is continuous (`TauCeti.continuous_fromBlocksGL`).
-/

public section

open Matrix

namespace TauCeti

/-- The block diagonal homomorphism `(a, b) ↦ diag(a, b)` is continuous on `GL m R × GL n R`. -/
@[fun_prop]
theorem continuous_fromBlocksGL {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Ring R] [TopologicalSpace R] :
    Continuous (fromBlocksGL : GL m R × GL n R →* GL (m ⊕ n) R) := by
  refine fromBlocksGL.continuous_iff_continuous_val.2 ?_
  simp only [coe_fromBlocksGL]
  exact (Units.continuous_val.comp continuous_fst).matrix_fromBlocks continuous_const
    continuous_const (Units.continuous_val.comp continuous_snd)

end TauCeti
