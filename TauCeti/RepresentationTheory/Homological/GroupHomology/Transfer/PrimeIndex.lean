/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Hall
public import TauCeti.RepresentationTheory.Homological.GroupHomology.ReducedSchurMultiplier
import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
import TauCeti.RepresentationTheory.Homological.GroupHomology.Finiteness
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Integral homology of groups with a prime-index Hall subgroup

Transfer to a subgroup of prime order kills every class in positive even degree, since
finite cyclic groups have vanishing integral homology in those degrees. Thus the order of
a subgroup of prime index annihilates the ambient homology. For a normal Hall subgroup
this makes the Hall comparison an isomorphism onto the whole homology group.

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

/-- The order of a subgroup of prime index kills positive even integral homology.
The subgroup need not be normal. -/
theorem card_nsmul_groupHomology_eq_zero_of_prime_index (hp : H.index.Prime) (hn : Even n)
    (x : groupHomology (Rep.trivial ℤ G ℤ) n) : Nat.card H • x = 0 := by
  by_cases h : Nat.card H = 0
  · rw [h, zero_nsmul]
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [← H.index_mul_card]
    exact mul_ne_zero hp.ne_zero h)
  have : Fact H.index.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' H.index H.index_dvd_card
  let C := zpowers g
  have hc : Nat.card C = H.index := (Nat.card_zpowers g).trans hg
  have hi : C.index = Nat.card H := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      H.index * C.index = Nat.card G := hc ▸ C.card_mul_index
      _ = H.index * Nat.card H := H.index_mul_card.symm
  rw [← hi]
  apply index_nsmul_eq_zero_of_transfer_eq_zero
  -- Restricting the trivial representation gives the trivial representation on C.
  exact (Rep.FiniteCyclicGroup.subsingleton_groupHomology_trivial_int_of_even
    (G := C) n hn).elim _ _

/-- The index of a Hall subgroup of prime index does not divide the order of positive
even integral homology. In particular an odd-order subgroup of index two gives an
odd-order Schur multiplier. -/
theorem not_dvd_card_groupHomology_of_prime_index (hp : H.index.Prime)
    (hc : Nat.Coprime (Nat.card H) H.index) (hn : Even n) :
    ¬ H.index ∣ Nat.card (groupHomology (Rep.trivial ℤ G ℤ) n) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [← H.index_mul_card]
    refine mul_ne_zero hp.ne_zero fun hz ↦ hp.ne_one ?_
    simpa [hz] using hc)
  have : Fact H.index.Prime := ⟨hp⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  intro hd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' H.index hd
  have h := addOrderOf_dvd_of_nsmul_eq_zero
    (H.card_nsmul_groupHomology_eq_zero_of_prime_index hp hn x)
  rw [hx] at h
  exact hp.ne_one (hc.symm.eq_one_of_dvd h)

section Normal

variable [H.Normal]

/-- Corestriction identifies the conjugation coinvariants of a normal Hall subgroup of
prime index with the full ambient integral homology in every positive even degree. -/
noncomputable def coresCoinvariantsEquivOfPrimeIndex (hp : H.index.Prime)
    (hc : Nat.Coprime (Nat.card H) H.index) (hn : Even n) :
    Representation.Coinvariants (conjNormalRepresentation H (Rep.trivial ℤ G ℤ) n) ≃+
      groupHomology (Rep.trivial ℤ G ℤ) n := by
  refine AddEquiv.ofBijective
    (coresCoinvariants H (Rep.trivial ℤ G ℤ) n).toAddMonoidHom ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  refine ⟨coresCoinvariants_injective H _ hc m, ?_⟩
  intro x
  have hx := (H.mem_range_groupHomology_map_subtype_iff_exists_pow_nsmul_eq_zero
    (A := Rep.trivial ℤ G ℤ) (x := x) (n := m) hc).mpr
      ⟨1, by rw [pow_one, H.card_nsmul_groupHomology_eq_zero_of_prime_index hp hn]⟩
  obtain ⟨z, hz⟩ := hx
  exact ⟨Representation.Coinvariants.mk _ z,
    (coresCoinvariants_mk H (Rep.trivial ℤ G ℤ) (m + 1) z).trans hz⟩

/-- The comparison takes a coinvariant class to its inclusion-induced image. -/
@[simp]
theorem coresCoinvariantsEquivOfPrimeIndex_mk (hp : H.index.Prime)
    (hc : Nat.Coprime (Nat.card H) H.index) (hn : Even n)
    (z : groupHomology (Rep.trivial ℤ H ℤ) n) :
    H.coresCoinvariantsEquivOfPrimeIndex hp hc hn (Representation.Coinvariants.mk _ z) =
      groupHomology.map (B := Rep.trivial ℤ G ℤ) H.subtype
        (𝟙 (Rep.res H.subtype (Rep.trivial ℤ G ℤ))) n z := by
  -- AddEquiv.ofBijective acts by corestriction, and restriction preserves trivial coefficients.
  exact coresCoinvariants_mk H (Rep.trivial ℤ G ℤ) n z

/-- Under the inverse comparison the image of a class by inclusion becomes its
coinvariant class. -/
@[simp]
theorem coresCoinvariantsEquivOfPrimeIndex_symm_map (hp : H.index.Prime)
    (hc : Nat.Coprime (Nat.card H) H.index) (hn : Even n)
    (z : groupHomology (Rep.trivial ℤ H ℤ) n) :
    (H.coresCoinvariantsEquivOfPrimeIndex hp hc hn).symm
      (groupHomology.map (B := Rep.trivial ℤ G ℤ) H.subtype
        (𝟙 (Rep.res H.subtype (Rep.trivial ℤ G ℤ))) n z) =
      Representation.Coinvariants.mk _ z := by
  exact (AddEquiv.symm_apply_eq _).mpr
    (H.coresCoinvariantsEquivOfPrimeIndex_mk hp hc hn z).symm

end Normal

/-- In a group with a prime-index Hall subgroup, reduction by elements killed by
the index imposes no relations on the integral Schur multiplier. In particular this
applies to any set of involutions when the index is two and the subgroup has odd order.
Use `Submodule.quotEquivOfEqBot` to identify the reduced multiplier with the original. -/
theorem commutatorSpan_eq_bot_of_prime_index (hp : H.index.Prime)
    (hc : Nat.Coprime (Nat.card H) H.index) {c : Set G} (h : ∀ x ∈ c, x ^ H.index = 1) :
    commutatorSpan ℤ c = ⊥ := by
  refine eq_bot_iff.mpr (commutatorSpan_le.mpr fun x hx y hxy ↦ ?_)
  rw [Submodule.mem_bot]
  exact (nsmul_eq_zero_iff_of_coprime hc).mp
    ⟨H.card_nsmul_groupHomology_eq_zero_of_prime_index hp even_two _,
      nsmul_homologicalCommutator_eq_zero_of_pow_eq_one_left hxy (h x hx)⟩

end Subgroup
