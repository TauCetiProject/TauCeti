/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.IndexTwo
import Mathlib.GroupTheory.Schreier
import TauCeti.GroupTheory.Index.Prime
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Integral homology of cyclic subgroups and Hall comparisons

Transfer to a cyclic subgroup of finite index kills every class in positive even degree,
since cyclic groups have vanishing integral homology in those degrees. Thus the order of
a subgroup of prime index annihilates the ambient homology. For a normal Hall subgroup
with cyclic quotient, transfer to a cyclic complement similarly
makes the Hall comparison an isomorphism onto the whole homology group.

In degree two and index two this identifies the Schur multiplier with the conjugation
coinvariants of the odd-order subgroup's multiplier. The multiplier has odd order, so
reducing it by any set of involutions kills nothing. See Ellenberg–Venkatesh–Westerland,
*Homological stability for Hurwitz spaces and the Cohen–Lenstra conjecture over function
fields, II*, arXiv:1212.0923v1, Example 9.3.2, for the index-two application, and
Löh, *Group Cohomology*, Corollary 1.6.13 and Theorem 1.7.15, for the cyclic computation
and transfer.
-/

public section

open CategoryTheory groupHomology TauCeti.groupHomology

namespace Subgroup

variable {G : Type} [Group G] (H : Subgroup G) {n : ℕ} [NeZero n]

/-- Positive even integral homology has order coprime to every number coprime
to the index of a cyclic subgroup. -/
theorem coprime_card_groupHomology_of_isCyclic [Finite G] (C : Subgroup G) [IsCyclic C]
    {m : ℕ} (hc : Nat.Coprime C.index m) (hn : Even n) :
    Nat.Coprime (Nat.card (groupHomology (Rep.trivial ℤ G ℤ) n)) m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact (hc.pow_left _).coprime_dvd_left
    (card_dvd_exponent_nsmul_rank' _ (C.index_nsmul_eq_zero_of_isCyclic hn))

/-- Reduction by elements killed by an exponent coprime to a cyclic subgroup's index
imposes no relations on the integral Schur multiplier. -/
theorem commutatorSpan_eq_bot_of_isCyclic (C : Subgroup G) [IsCyclic C]
    {m : ℕ} (hc : Nat.Coprime C.index m) {c : Set G} (h : ∀ x ∈ c, x ^ m = 1) :
    commutatorSpan ℤ c = ⊥ := by
  exact commutatorSpan_eq_bot_of_coprime hc.symm h
    (C.index_nsmul_eq_zero_of_isCyclic (n := 1) even_two)

/-- The order of a subgroup of prime index kills positive even integral homology.
The subgroup need not be normal. -/
theorem card_nsmul_groupHomology_eq_zero_of_index_prime (hp : H.index.Prime) (hn : Even n)
    (x : groupHomology (Rep.trivial ℤ G ℤ) n) : Nat.card H • x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨C, hC, hi⟩ := H.exists_cyclic_of_index_prime hp
  rw [← hi]
  exact C.index_nsmul_eq_zero_of_isCyclic hn x

/-- The index of a Hall subgroup of prime index does not divide the order of positive
even integral homology. In particular an odd-order subgroup of index two gives an
odd-order Schur multiplier. -/
theorem not_dvd_card_groupHomology_of_index_prime (hp : H.index.Prime)
    (hc : Nat.Coprime (Nat.card H) H.index) (hn : Even n) :
    ¬ H.index ∣ Nat.card (groupHomology (Rep.trivial ℤ G ℤ) n) := by
  have := H.finite_of_one_lt_index_of_coprime hp.one_lt hc
  obtain ⟨C, hC, hi⟩ := H.exists_cyclic_of_index_prime hp
  rw [← hi] at hc
  exact hp.coprime_iff_not_dvd.mp (C.coprime_card_groupHomology_of_isCyclic hc hn).symm

/-- In a group with a prime-index Hall subgroup, reduction by elements killed by
the index imposes no relations on the integral Schur multiplier. In particular this
applies to any set of involutions when the index is two and the subgroup has odd order.
Use `Submodule.quotEquivOfEqBot` to identify the reduced multiplier with the original. -/
theorem commutatorSpan_eq_bot_of_index_prime (hp : H.index.Prime)
    (hc : Nat.Coprime (Nat.card H) H.index) {c : Set G} (h : ∀ x ∈ c, x ^ H.index = 1) :
    commutatorSpan ℤ c = ⊥ := by
  obtain ⟨C, hC, hi⟩ := H.exists_cyclic_of_index_prime hp
  rw [← hi] at hc
  exact C.commutatorSpan_eq_bot_of_isCyclic hc h

section Normal

variable [H.Normal] [IsCyclic (G ⧸ H)]

/-- Inclusion of a normal Hall subgroup with cyclic quotient is surjective on
positive even integral homology. -/
theorem range_groupHomology_map_subtype_eq_top_of_isCyclicQuotient
    (hc : Nat.Coprime (Nat.card H) H.index) (hn : Even n) :
    LinearMap.range (groupHomology.map (B := Rep.trivial ℤ G ℤ) H.subtype
      (𝟙 (Rep.res H.subtype (Rep.trivial ℤ G ℤ))) n).hom = ⊤ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨K, hK⟩ := exists_right_complement'_of_coprime hc
  have : IsCyclic K := isCyclic_of_surjective _ hK.symm.QuotientMulEquiv.surjective
  refine eq_top_iff.mpr fun x _ ↦ ?_
  apply (H.mem_range_groupHomology_map_subtype_iff_exists_pow_nsmul_eq_zero hc).mpr
  refine ⟨1, ?_⟩
  rw [pow_one, ← hK.index_eq_card]
  exact K.index_nsmul_eq_zero_of_isCyclic hn x

/-- Corestriction identifies the conjugation coinvariants of a normal Hall subgroup
with cyclic quotient with the full ambient integral homology in every positive even degree. -/
noncomputable def coresCoinvariantsEquivOfIsCyclicQuotient
    (hc : Nat.Coprime (Nat.card H) H.index) (hn : Even n) :
    Representation.Coinvariants (conjNormalRepresentation H (Rep.trivial ℤ G ℤ) n) ≃ₗ[ℤ]
      groupHomology (Rep.trivial ℤ G ℤ) n := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    -- Coinvariants inherit a quotient module in the Hall equivalence, while the
    -- statement uses the canonical integer action of the additive group.
    letI := Representation.Coinvariants.instModule
      (conjNormalRepresentation H (Rep.trivial ℤ G ℤ) (m + 1))
    exact ((coresCoinvariantsEquivRange H (Rep.trivial ℤ G ℤ) hc m).trans
      (LinearEquiv.ofTop _ (H.range_groupHomology_map_subtype_eq_top_of_isCyclicQuotient hc hn)))
      |>.toAddEquiv.toIntLinearEquiv

/-- The comparison takes a coinvariant class to its inclusion-induced image. -/
@[simp]
theorem coresCoinvariantsEquivOfIsCyclicQuotient_mk
    (hc : Nat.Coprime (Nat.card H) H.index) (hn : Even n)
    (z : groupHomology (Rep.trivial ℤ H ℤ) n) :
    H.coresCoinvariantsEquivOfIsCyclicQuotient hc hn (Representation.Coinvariants.mk _ z) =
      groupHomology.map (B := Rep.trivial ℤ G ℤ) H.subtype
        (𝟙 (Rep.res H.subtype (Rep.trivial ℤ G ℤ))) n z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  -- The change of integer action leaves the underlying function unchanged, ofTop
  -- projects the range element, and restriction preserves trivial coefficients.
  exact coe_coresCoinvariantsEquivRange_mk H (Rep.trivial ℤ G ℤ) hc m z

/-- Under the inverse comparison the image of a class by inclusion becomes its
coinvariant class. -/
@[simp]
theorem coresCoinvariantsEquivOfIsCyclicQuotient_symm_map
    (hc : Nat.Coprime (Nat.card H) H.index) (hn : Even n)
    (z : groupHomology (Rep.trivial ℤ H ℤ) n) :
    (H.coresCoinvariantsEquivOfIsCyclicQuotient hc hn).symm
      (groupHomology.map (B := Rep.trivial ℤ G ℤ) H.subtype
        (𝟙 (Rep.res H.subtype (Rep.trivial ℤ G ℤ))) n z) =
      Representation.Coinvariants.mk _ z := by
  exact (LinearEquiv.symm_apply_eq _).mpr
    (H.coresCoinvariantsEquivOfIsCyclicQuotient_mk hc hn z).symm

end Normal

end Subgroup
