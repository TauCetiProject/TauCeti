/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Polygon
public import TauCeti.RepresentationTheory.Symmetric.Stable.CycleIndex.Basic
import TauCeti.Data.ZMod.Count
import TauCeti.GroupTheory.SpecificGroups.Cyclic.OrderCount
import TauCeti.RepresentationTheory.Symmetric.Stable.CycleIndex.Cyclic

/-!
# The cycle index of a dihedral group

The dihedral group of order `2n` acts on the `n` vertices of a regular polygon, numbered by
`ZMod n`. This file computes the cycle index `Z` of the action from Burnside's formula. The
rotations contribute the terms of the cyclic group. For odd `n` each of the `n` reflections fixes
one vertex and exchanges the others in pairs, so

`2n Z = ∑_{d ∣ n} φ(d) p_d ^ (n / d) + n p_1 p_2 ^ ((n - 1) / 2)`.

For even `n` half of the reflections fix two opposite vertices and the other half fix none, so

`2n Z = ∑_{d ∣ n} φ(d) p_d ^ (n / d) + (n / 2) (p_1 ^ 2 p_2 ^ (n / 2 - 1) + p_2 ^ (n / 2))`.

By Pólya's theorem these count the bracelets with `n` beads, the colourings of the vertices up to
rotation and reflection.

## Main results

* `TauCeti.two_mul_smul_of_mulActionCycleIndex_dihedralGroup_of_odd` and
  `TauCeti.two_mul_smul_of_mulActionCycleIndex_dihedralGroup_of_even`: the cycle index of
  `DihedralGroup n` acting on `ZMod n`, for odd and for even `n`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 7, for the cycle index of a permutation group.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, §7.24.
-/

public section

open scoped Nat -- for the notation `φ`

namespace TauCeti

open DihedralGroup Finset _root_.MulAction SymmetricFunction

variable (R : Type*) [CommSemiring R] {n : ℕ} [NeZero n]

/-- Burnside's formula for the dihedral group, with the rotations summed by their order. -/
private theorem two_mul_smul_of_mulActionCycleIndex_dihedralGroup :
    (2 * n) • (DirectSum.of _ _ (mulActionCycleIndex R (DihedralGroup n) (ZMod n)) :
        SymmetricFunction R) =
      ∑ d ∈ n.divisors, φ d • psumOrZero R d ^ (n / d) +
        ∑ i : ZMod n,
          ((toPerm (sr i) : Equiv.Perm (ZMod n)).fullCycleType.map (psumOrZero R)).prod := by
  have h := natCard_smul_of_mulActionCycleIndex R (DihedralGroup n) (ZMod n)
  rw [nat_card, ← equivSum.symm.sum_comp, Fintype.sum_sum_type] at h
  simp only [equivSum_symm_apply] at h
  rw [h]
  congr 1
  simp only [fullCycleType_toPerm_r, Multiset.map_replicate, Multiset.prod_replicate]
  rw [IsAddCyclic.sum_comp_addOrderOf fun d ↦ psumOrZero R d ^ (n / d), ZMod.card]

/-- **The cycle index of the dihedral group of a polygon with an odd number `n` of vertices**:
`2n • Z = ∑_{d ∣ n} φ(d) • p_d ^ (n / d) + n • (p_1 p_2 ^ ((n - 1) / 2))`. In the statement
`(n - 1) / 2` is written `n / 2`, the same natural number. -/
theorem two_mul_smul_of_mulActionCycleIndex_dihedralGroup_of_odd (hn : Odd n) :
    (2 * n) • (DirectSum.of _ _ (mulActionCycleIndex R (DihedralGroup n) (ZMod n)) :
        SymmetricFunction R) =
      ∑ d ∈ n.divisors, φ d • psumOrZero R d ^ (n / d) +
        n • (psumOrZero R 1 * psumOrZero R 2 ^ (n / 2)) := by
  simp only [two_mul_smul_of_mulActionCycleIndex_dihedralGroup, fullCycleType_toPerm_sr_of_odd hn,
    Multiset.map_cons, Multiset.prod_cons, Multiset.map_replicate, Multiset.prod_replicate,
    sum_const, card_univ, ZMod.card]

/-- **The cycle index of the dihedral group of a polygon with an even number `n` of vertices**:
`2n • Z = ∑_{d ∣ n} φ(d) • p_d ^ (n / d) + (n / 2) • (p_1 ^ 2 p_2 ^ (n / 2 - 1) + p_2 ^ (n / 2))`. -/
theorem two_mul_smul_of_mulActionCycleIndex_dihedralGroup_of_even (hn : Even n) :
    (2 * n) • (DirectSum.of _ _ (mulActionCycleIndex R (DihedralGroup n) (ZMod n)) :
        SymmetricFunction R) =
      ∑ d ∈ n.divisors, φ d • psumOrZero R d ^ (n / d) +
        (n / 2) • (psumOrZero R 1 ^ 2 * psumOrZero R 2 ^ (n / 2 - 1) +
          psumOrZero R 2 ^ (n / 2)) := by
  classical
  have hodd : #{i : ZMod n | ¬Even i} = n / 2 := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (ZMod n))) (Even ·)
    rw [ZMod.card_filter_even hn, card_univ, ZMod.card] at h
    have := hn.two_dvd
    omega
  rw [two_mul_smul_of_mulActionCycleIndex_dihedralGroup]
  simp only [fullCycleType_toPerm_sr_of_even hn, apply_ite (Multiset.map (psumOrZero R)),
    apply_ite Multiset.prod, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate]
  rw [sum_ite, sum_const, sum_const, ZMod.card_filter_even hn, hodd, ← smul_add]

end TauCeti
