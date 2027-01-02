/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.CornerRank
public import TauCeti.LinearAlgebra.Matrix.Rank.Continuous
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Topology.LocallyClosed

/-!
# The topology of the Bruhat cells of `GLₙ`

Let `F` be a topological field whose points are closed, and let `B` be the group of upper triangular
matrices in `GLₙ(F)`. For a permutation `w`, the Bruhat cell `B w B` is the set of the `g` with
`Matrix.GeneralLinearGroup.bruhatPerm g = w`. This file proves that it is locally closed.

The cell of `g` is determined by the ranks of the corners of `g`, and each of these ranks is a lower
semicontinuous function of `g` with values in the natural numbers. So the set on which a given rank
has the same value as on `w` is the intersection of a closed set and an open set, and the cell is a
finite intersection of such sets.

## Main results

* `Matrix.GeneralLinearGroup.isLocallyClosed_setOf_bruhatPerm_eq`: the Bruhat cells of `GLₙ(F)` are
  locally closed, over a topological field `F` whose points are closed.
-/

public section

open Matrix TauCeti Set

namespace Matrix.GeneralLinearGroup

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T1Space F] {n : ℕ}

/-- **The Bruhat cells of `GLₙ` are locally closed**, over a topological field whose points are
closed. -/
theorem isLocallyClosed_setOf_bruhatPerm_eq (w : Equiv.Perm (Fin n)) :
    IsLocallyClosed {g : GL (Fin n) F | bruhatPerm g = w} := by
  let r (g : GL (Fin n) F) (i : Fin (n + 1) × Fin (n + 1)) : ℕ :=
    (g : Matrix (Fin n) (Fin n) F).cornerRank i.1 i.2
  have hr (i) : LowerSemicontinuous fun g ↦ r g i :=
    (lowerSemicontinuous_cornerRank (i.1 : ℕ) i.2).comp Units.continuous_val
  have key : {g : GL (Fin n) F | bruhatPerm g = w} =
      ⋂ i, {g | r g i ≤ r (permutationGL w) i} ∩ {g | r (permutationGL w) i ≤ r g i} := by
    ext g
    rw [mem_ofPred_eq, ← bruhatPerm_permutationGL (k := F) w, bruhatPerm_eq_iff_cornerRank_eq,
      bruhatPerm_permutationGL]
    simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq, ← le_antisymm_iff, Prod.forall, r]
  rw [key]
  refine isLocallyClosed_iInter_of_finite fun i ↦
    ((hr i).isClosed_preimage _).isLocallyClosed.inter (IsOpen.isLocallyClosed ?_)
  rcases r (permutationGL w) i with _ | m
  · simp
  · simpa only [Nat.succ_le_iff] using! (hr i).isOpen_preimage m

end Matrix.GeneralLinearGroup
