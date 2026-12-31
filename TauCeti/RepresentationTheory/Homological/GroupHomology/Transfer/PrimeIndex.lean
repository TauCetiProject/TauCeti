/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Cyclic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.ReducedSchurMultiplier
import TauCeti.GroupTheory.Index.Prime.Basic
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.RepresentationTheory.Homological.GroupHomology.Finiteness

/-!
# Integral homology at prime index

By Cauchy's theorem and transfer to a cyclic subgroup, the order of a subgroup of
prime index kills positive even integral homology.
For a Hall subgroup of prime index, the index does not divide the order of this homology,
and elements killed by the index impose no relations on the Schur multiplier.

See Löh, *Group Cohomology*, Corollary 1.6.13 and Theorem 1.7.15, for the cyclic computation
and transfer.
-/

public section

open TauCeti.groupHomology

namespace Subgroup

variable {G : Type} [Group G] (H : Subgroup G) {n : ℕ} [NeZero n]

/-- The order of a subgroup of prime index kills positive even integral homology.
The subgroup need not be normal. -/
theorem natCard_nsmul_groupHomology_eq_zero_of_index_prime (hp : H.index.Prime) (hn : Even n)
    (x : groupHomology (Rep.trivial ℤ G ℤ) n) : Nat.card H • x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨C, hC, hi⟩ := H.exists_isCyclic_and_index_eq_natCard_of_index_prime hp
  rw [← hi]
  exact C.index_nsmul_eq_zero_of_isCyclic hn x

/-- The index of a Hall subgroup of prime index does not divide the order of positive
even integral homology. In particular an odd-order subgroup of index two gives an
odd-order Schur multiplier. -/
theorem not_dvd_natCard_groupHomology_of_index_prime (hp : H.index.Prime)
    (hc : Nat.Coprime (Nat.card H) H.index) (hn : Even n) :
    ¬ H.index ∣ Nat.card (groupHomology (Rep.trivial ℤ G ℤ) n) := by
  have : Finite G := H.finite_iff_finite_and_finiteIndex.mpr
    ⟨Nat.finite_of_card_ne_zero (hc.symm.ne_zero_of_ne_one hp.ne_one), ⟨hp.ne_zero⟩⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact AddGroup.not_dvd_natCard_of_nsmul_eq_zero hp (hp.coprime_iff_not_dvd.mp hc.symm)
    (H.natCard_nsmul_groupHomology_eq_zero_of_index_prime hp hn)

/-- In a group with a prime-index Hall subgroup, reduction by elements killed by
the index imposes no relations on the integral Schur multiplier. In particular this
applies to any set of involutions when the index is two and the subgroup has odd order.
Use `Submodule.quotEquivOfEqBot` to identify the reduced multiplier with the original. -/
theorem commutatorSpan_eq_bot_of_index_prime (hp : H.index.Prime)
    (hc : Nat.Coprime (Nat.card H) H.index) {c : Set G} (h : ∀ x ∈ c, x ^ H.index = 1) :
    commutatorSpan ℤ c = ⊥ := by
  exact commutatorSpan_eq_bot_of_coprime hc.symm h
    (H.natCard_nsmul_groupHomology_eq_zero_of_index_prime hp even_two)

end Subgroup
