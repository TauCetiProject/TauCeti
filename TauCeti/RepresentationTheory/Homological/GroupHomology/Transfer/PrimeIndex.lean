/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Hall
public import TauCeti.RepresentationTheory.Homological.GroupHomology.ReducedSchurMultiplier
import TauCeti.RepresentationTheory.Homological.GroupHomology.InfiniteCyclic
import TauCeti.RepresentationTheory.Homological.GroupHomology.Finiteness
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Perm.Cycle.Type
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

/-- The index of a cyclic subgroup kills positive even integral homology. -/
theorem index_nsmul_groupHomology_eq_zero_of_isCyclic (C : Subgroup G)
    [IsCyclic C] (hn : Even n) (x : groupHomology (Rep.trivial ℤ G ℤ) n) :
    C.index • x = 0 := by
  by_cases h : C.index = 0
  · rw [h, zero_nsmul]
  have : C.FiniteIndex := ⟨h⟩
  apply index_nsmul_eq_zero_of_transfer_eq_zero
  -- Restricting the trivial representation gives the trivial representation on C.
  exact (subsingleton_groupHomology_trivial_int_of_isCyclic_of_even
    (G := C) n hn).elim _ _

/-- Positive even integral homology has order coprime to every number coprime
to the index of a cyclic subgroup. -/
theorem coprime_card_groupHomology_of_isCyclic [Finite G] (C : Subgroup G) [IsCyclic C]
    {m : ℕ} (hc : Nat.Coprime C.index m) (hn : Even n) :
    Nat.Coprime (Nat.card (groupHomology (Rep.trivial ℤ G ℤ) n)) m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact (hc.pow_left _).coprime_dvd_left
    (card_dvd_exponent_nsmul_rank' _ (C.index_nsmul_groupHomology_eq_zero_of_isCyclic hn))

/-- Reduction by elements killed by an exponent coprime to a cyclic subgroup's index
imposes no relations on the integral Schur multiplier. -/
theorem commutatorSpan_eq_bot_of_isCyclic (C : Subgroup G) [IsCyclic C]
    {m : ℕ} (hc : Nat.Coprime C.index m) {c : Set G} (h : ∀ x ∈ c, x ^ m = 1) :
    commutatorSpan ℤ c = ⊥ := by
  refine eq_bot_iff.mpr (commutatorSpan_le.mpr fun x hx y hxy ↦ ?_)
  rw [Submodule.mem_bot]
  exact (nsmul_eq_zero_iff_of_coprime hc).mp
    ⟨C.index_nsmul_groupHomology_eq_zero_of_isCyclic even_two _,
      nsmul_homologicalCommutator_eq_zero_of_pow_eq_one_left hxy (h x hx)⟩

private theorem exists_cyclic_of_index_prime [Finite G] (hp : H.index.Prime) :
    ∃ C : Subgroup G, IsCyclic C ∧ C.index = Nat.card H := by
  have : Fact H.index.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' H.index H.index_dvd_card
  let C := zpowers g
  have hc : Nat.card C = H.index := (Nat.card_zpowers g).trans hg
  have hi : C.index = Nat.card H := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      H.index * C.index = Nat.card G := hc ▸ C.card_mul_index
      _ = H.index * Nat.card H := H.index_mul_card.symm
  exact ⟨C, inferInstance, hi⟩

private theorem finite_of_index_prime_of_coprime (hp : H.index.Prime)
    (hc : Nat.Coprime (Nat.card H) H.index) : Finite G := by
  exact Nat.finite_of_card_ne_zero (by
    rw [← H.index_mul_card]
    refine mul_ne_zero hp.ne_zero fun hz ↦ hp.ne_one ?_
    simpa [hz] using hc)

/-- The order of a subgroup of prime index kills positive even integral homology.
The subgroup need not be normal. -/
theorem card_nsmul_groupHomology_eq_zero_of_index_prime (hp : H.index.Prime) (hn : Even n)
    (x : groupHomology (Rep.trivial ℤ G ℤ) n) : Nat.card H • x = 0 := by
  by_cases h : Nat.card H = 0
  · rw [h, zero_nsmul]
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [← H.index_mul_card]
    exact mul_ne_zero hp.ne_zero h)
  obtain ⟨C, hC, hi⟩ := H.exists_cyclic_of_index_prime hp
  rw [← hi]
  exact C.index_nsmul_groupHomology_eq_zero_of_isCyclic hn x

/-- The index of a Hall subgroup of prime index does not divide the order of positive
even integral homology. In particular an odd-order subgroup of index two gives an
odd-order Schur multiplier. -/
theorem not_dvd_card_groupHomology_of_index_prime (hp : H.index.Prime)
    (hc : Nat.Coprime (Nat.card H) H.index) (hn : Even n) :
    ¬ H.index ∣ Nat.card (groupHomology (Rep.trivial ℤ G ℤ) n) := by
  have := H.finite_of_index_prime_of_coprime hp hc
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
  have := H.finite_of_index_prime_of_coprime hp hc
  obtain ⟨C, hC, hi⟩ := H.exists_cyclic_of_index_prime hp
  rw [← hi] at hc
  exact C.commutatorSpan_eq_bot_of_isCyclic hc h

section Normal

variable [H.Normal] [IsCyclic (G ⧸ H)]

/-- Corestriction identifies the conjugation coinvariants of a normal Hall subgroup
with cyclic quotient with the full ambient integral homology in every positive even degree. -/
noncomputable def coresCoinvariantsEquivOfIsCyclicQuotient
    (hc : Nat.Coprime (Nat.card H) H.index) (hn : Even n) :
    Representation.Coinvariants (conjNormalRepresentation H (Rep.trivial ℤ G ℤ) n) ≃+
      groupHomology (Rep.trivial ℤ G ℤ) n := by
  refine AddEquiv.ofBijective
    (coresCoinvariants H (Rep.trivial ℤ G ℤ) n).toAddMonoidHom ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  refine ⟨coresCoinvariants_injective H _ hc m, ?_⟩
  obtain ⟨K, hK⟩ := exists_right_complement'_of_coprime hc
  have : IsCyclic K := isCyclic_of_surjective _ hK.symm.QuotientMulEquiv.surjective
  intro x
  have hx := (H.mem_range_groupHomology_map_subtype_iff_exists_pow_nsmul_eq_zero
    (A := Rep.trivial ℤ G ℤ) (x := x) (n := m) hc).mpr
      ⟨1, by
        rw [pow_one, ← hK.index_eq_card]
        exact K.index_nsmul_groupHomology_eq_zero_of_isCyclic hn x⟩
  obtain ⟨z, hz⟩ := hx
  exact ⟨Representation.Coinvariants.mk _ z,
    (coresCoinvariants_mk H (Rep.trivial ℤ G ℤ) (m + 1) z).trans hz⟩

/-- The comparison takes a coinvariant class to its inclusion-induced image. -/
@[simp]
theorem coresCoinvariantsEquivOfIsCyclicQuotient_mk
    (hc : Nat.Coprime (Nat.card H) H.index) (hn : Even n)
    (z : groupHomology (Rep.trivial ℤ H ℤ) n) :
    H.coresCoinvariantsEquivOfIsCyclicQuotient hc hn (Representation.Coinvariants.mk _ z) =
      groupHomology.map (B := Rep.trivial ℤ G ℤ) H.subtype
        (𝟙 (Rep.res H.subtype (Rep.trivial ℤ G ℤ))) n z := by
  -- AddEquiv.ofBijective acts by corestriction, and restriction preserves trivial coefficients.
  exact coresCoinvariants_mk H (Rep.trivial ℤ G ℤ) n z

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
  exact (AddEquiv.symm_apply_eq _).mpr
    (H.coresCoinvariantsEquivOfIsCyclicQuotient_mk hc hn z).symm

end Normal

end Subgroup
