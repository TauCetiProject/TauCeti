/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerBasis
public import Mathlib.RingTheory.Invariant.Defs
import TauCeti.RingTheory.Invariant.Basic

/-!
# Power bases over invariant rings

For an algebra with a power basis over its invariants, the rank gives a lower bound on
the size of the acting group. This can certify faithfulness of a substitution group even
over rings with zero divisors.
-/

public section

open Polynomial

/-- If every invariant is a scalar, a power basis has at most as many elements as the
acting finite group. No compatibility of the action with scalar multiplication is needed. -/
theorem PowerBasis.dim_le_natCard_of_isInvariant {R S : Type*} [CommRing R] [Nontrivial R]
    [CommRing S] [Algebra R S] (pb : PowerBasis R S) (G : Type*) [Group G] [Finite G]
    [MulSemiringAction G S] [Algebra.IsInvariant R S G] : pb.dim ≤ Nat.card G := by
  let := Fintype.ofFinite G
  -- Descend the orbit polynomial as in Mathlib's Algebra.IsInvariant.isIntegral,
  -- retaining its degree to compare with the power basis.
  obtain ⟨p, hp, hd, hm⟩ := lifts_and_natDegree_eq_and_monic
    (Algebra.IsInvariant.charpoly_mem_lifts R S G pb.gen)
    (MulSemiringAction.monic_charpoly G pb.gen)
  have hroot : aeval pb.gen p = 0 := by
    rw [← eval_map_algebraMap, hp, MulSemiringAction.eval_charpoly]
  refine (pb.dim_le_natDegree_of_root hm.ne_zero hroot).trans ?_
  rw [hd, Nat.card_eq_fintype_card]
  rcases subsingleton_or_nontrivial S with h | h
  · simp [Subsingleton.elim (MulSemiringAction.charpoly G pb.gen) 0]
  · exact (TauCeti.MulSemiringAction.natDegree_charpoly _).le
