/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Hall
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.PrimeIndex

/-!
# The Schur multiplier of a group with an odd-order subgroup of index two

`Subgroup.odd_index_two_reduction` identifies the ambient Schur multiplier with the
conjugation coinvariants of the subgroup's multiplier via inclusion and proves that
its order is odd. Together with `Subgroup.commutatorSpan_eq_bot_of_index_prime`, this
also describes the reduced multiplier for any set of involutions.

See Ellenberg–Venkatesh–Westerland, *Homological stability for Hurwitz spaces and the
Cohen–Lenstra conjecture over function fields, II*, arXiv:1212.0923v1, Example 9.3.2.
-/

public section

open CategoryTheory groupHomology TauCeti.groupHomology

namespace Subgroup

variable {G : Type} [Group G] (H : Subgroup G)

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
      rw [conjNormalRepresentation_apply, conjNormalMap_trivial]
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
