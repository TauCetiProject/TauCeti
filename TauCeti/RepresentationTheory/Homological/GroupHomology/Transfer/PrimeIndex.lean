/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Cyclic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.ReducedSchurMultiplier
import TauCeti.GroupTheory.Index.Prime.Basic

/-!
# Integral homology at prime index

By Cauchy's theorem and transfer to a cyclic subgroup, the order of a subgroup of
prime index kills positive even integral homology. At index two,
`Subgroup.odd_index_two_reduction` identifies the Schur multiplier with the
conjugation coinvariants of the odd-order subgroup's multiplier and proves oddness.
Thus reducing it by any set of involutions kills nothing.
See Ellenberg–Venkatesh–Westerland,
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
  obtain ⟨C, hC, hi⟩ := H.exists_isCyclic_and_index_eq_natCard_of_index_prime hp
  rw [← hi] at hc
  exact hp.coprime_iff_not_dvd.mp (C.coprime_natCard_groupHomology_of_isCyclic hc hn).symm

/-- In a group with a prime-index Hall subgroup, reduction by elements killed by
the index imposes no relations on the integral Schur multiplier. In particular this
applies to any set of involutions when the index is two and the subgroup has odd order.
Use `Submodule.quotEquivOfEqBot` to identify the reduced multiplier with the original. -/
theorem commutatorSpan_eq_bot_of_index_prime (hp : H.index.Prime)
    (hc : Nat.Coprime (Nat.card H) H.index) {c : Set G} (h : ∀ x ∈ c, x ^ H.index = 1) :
    commutatorSpan ℤ c = ⊥ := by
  exact commutatorSpan_eq_bot_of_coprime hc.symm h
    (H.natCard_nsmul_groupHomology_eq_zero_of_index_prime hp even_two)

/-- For a normal subgroup of odd order and index two, the Schur multiplier has odd
order and identifies with the coinvariants for any presentation of conjugation. -/
theorem odd_index_two_reduction [H.Normal] (hodd : Odd (Nat.card H)) (hidx : H.index = 2)
    (ρ : Representation ℤ G (groupHomology (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) 2))
    (hρ : ∀ g z, ρ g z = groupHomology.map
      (A := Rep.trivial ℤ H ℤ) (B := Rep.trivial ℤ H ℤ)
      (MulAut.conjNormal g).toMonoidHom (Rep.ofHom ⟨LinearMap.id, by intro h; rfl⟩) 2 z) :
    (∃ e : groupHomology (Rep.trivial ℤ G ℤ) 2 ≃+ Representation.Coinvariants ρ,
      ∀ z, e (groupHomology.map (B := Rep.trivial ℤ G ℤ) H.subtype
        (𝟙 (Rep.res H.subtype (Rep.trivial ℤ G ℤ))) 2 z) =
          Representation.Coinvariants.mk ρ z) ∧
    Odd (Nat.card (groupHomology (Rep.trivial ℤ G ℤ) 2)) := by
  have hp : H.index.Prime := hidx ▸ Nat.prime_two
  have hc : Nat.Coprime (Nat.card H) H.index := hidx ▸ Nat.coprime_two_right.2 hodd
  constructor
  · have he : ρ = conjNormalRepresentation H (Rep.trivial ℤ G ℤ) 2 := by
      ext g z
      -- Restricting trivial coefficients preserves the trivial action, so conjugation
      -- acts on coefficients by the identity.
      have hcoeff : conjNormalCoeff H (Rep.trivial ℤ G ℤ) g =
          Rep.ofHom ⟨LinearMap.id, by intro h; rfl⟩ := by
        ext
        rw [conjNormalCoeff_hom_toLinearMap]
        rfl
      rw [conjNormalRepresentation_apply, conjNormalMap_def, hcoeff]
      exact hρ g z
    subst ρ
    have kill : ∀ x : groupHomology (Rep.trivial ℤ G ℤ) (1 + 1),
        ∃ j : ℕ, Nat.card H ^ j • x = 0 := fun x ↦
      ⟨1, by
        rw [pow_one]
        exact H.natCard_nsmul_groupHomology_eq_zero_of_index_prime hp even_two x⟩
    -- Use the quotient module carried by the Hall equivalence on coinvariants.
    let := Representation.Coinvariants.instModule
      (conjNormalRepresentation H (Rep.trivial ℤ G ℤ) (1 + 1))
    exact ⟨(coresCoinvariantsEquiv H _ hc kill).symm.toAddEquiv,
      coresCoinvariantsEquiv_symm_map H _ hc kill⟩
  · have hd := H.not_dvd_natCard_groupHomology_of_index_prime hp hc even_two
    rw [hidx] at hd
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact hd

end Subgroup
