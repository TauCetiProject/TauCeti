/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.CharacterTable.FixedPointCount
import TauCeti.RepresentationTheory.Charpoly
import TauCeti.RepresentationTheory.OfMulAction.Charpoly

/-!
# Cycle types of equivalent permutation representations

For finite `G`-sets `X` and `Y`, an equivalence of permutation representations over a nontrivial
commutative ring gives equal fixed-point counts as natural numbers. These counts give an
equivalence over `ℚ`, where the characteristic polynomial recovers the full cycle type
(`Representation.Equiv.fullCycleType_toPerm_eq`). This uses no map from the original ring to `ℚ`.
-/

public section

open MulAction

namespace Representation.Equiv

/-- **Equivalent permutation representations have the same full cycle types.** Over a nontrivial
commutative ring, every group element acts on the two finite sets with the same multiset of cycle
lengths, including a part of size one for each fixed point. -/
theorem fullCycleType_toPerm_eq {R G X Y : Type*} [CommRing R] [Nontrivial R] [Group G]
    [MulAction G X] [MulAction G Y] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : (ofMulAction R G X).Equiv (ofMulAction R G Y)) (g : G) :
    (toPerm g : Equiv.Perm X).fullCycleType = (toPerm g : Equiv.Perm Y).fullCycleType := by
  have h := TauCeti.natCard_fixedBy_eq_of_nonempty_equiv_ofMulAction R ⟨e⟩
  obtain ⟨eℚ⟩ := (TauCeti.nonempty_equiv_ofMulAction_iff_forall_natCard_fixedBy_eq ℚ).2 h
  simpa only [charpoly_ofMulAction_eq, Equiv.Perm.charpoly_lmapDomain_eq_iff] using
    eℚ.charpoly_apply_eq g

end Representation.Equiv
