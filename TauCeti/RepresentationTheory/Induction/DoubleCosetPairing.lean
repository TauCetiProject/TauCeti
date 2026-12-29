/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import TauCeti.GroupTheory.DoubleCoset.Orbits
public import TauCeti.RepresentationTheory.CharacterTable.Pairing
public import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.Algebra.GroupAction.DiagonalOrbits
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Algebra.MonoidAlgebra.Trace
import TauCeti.GroupTheory.GroupAction.Burnside
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.GroupTheory.Index.Basic

/-!
# The pairing of two permutation characters counts double cosets

Let `G` be a finite group whose order is invertible in a field `k`. For finite `G`-sets `X` and
`Y`, the permutation characters count fixed points, so their normalized pairing is the average
`|G|⁻¹ ∑ g, |X^g| · |Y^g|`, which counts the orbits of `G` on `X × Y`.  Taking `X = G ⧸ H` and
`Y = G ⧸ K` and identifying those orbits with double cosets gives

`⟨Ind_H^G 1, Ind_K^G 1⟩_G = #(H \ G / K)`,

the pairing of two induced trivial representations.

The orbit formula for the pairing extends to arbitrary `G`-sets with the orbit count read as
`Nat.card`. If either set is infinite, its permutation character vanishes by the trace convention,
even if a group element fixes just one point. The product is then empty or infinite, and so is
its orbit space since the finite group `G` has finite orbits.

Pairing any class function `f` with the permutation character of a finite `G`-set `X` gives the
twisted Burnside lemma

`|G|⁻¹ ∑ g, f(g) · |X^g| = ∑ ω ∈ X / G, |G_ω|⁻¹ ∑ h ∈ G_ω, f(h)`,

a sum over the orbits of the averages of `f` over the point stabilizers. For the character of a
finite-dimensional representation `V` each average is the dimension of the stabilizer invariants
`V^{G_ω}`, cast into `k`. For `X = G ⧸ H` the coset `H` represents the only orbit, so pairing
the character of `V` with that of `k[G ⧸ H] ≅ Ind_H^G 1` gives `dim V^H`. This is Frobenius
reciprocity for permutation representations in character form. Pairing the permutation character
of any `G`-set `Y` with that of `G ⧸ H` gives the `Nat.card` of the `H`-orbit space of `Y`.

For finite `X` and finite-dimensional `V`, the pairing gives the dimension of `Hom_G(k[X], V)`
cast into `k`, not a multiplicity in general. For a simple `V` this dimension is the multiplicity
of `V` in the semisimple `k[X]` times `dim_k End_G(V)`. In particular, it equals the multiplicity
when `End_G(V) = k` (for instance over an algebraically closed field) or when the multiplicity
is zero.

## Main statements

* `TauCeti.sum_character_ofMulAction_mul_character_ofMulAction_eq_card_orbits_mul_card_group`:
  Burnside's lemma as an unnormalized identity of character sums.
* `TauCeti.characterPairing_ofMulAction_eq_card_orbits`: the pairing of two permutation characters
  is the `Nat.card` of the orbit space of the product.
* `TauCeti.characterPairing_ofMulAction_quotient_eq_card_doubleCosetQuotient`: the specialization
  to two coset spaces, whose value is the number of double cosets.
* `TauCeti.characterPairing_ofMulAction_quotient_sub_punit_eq_card_doubleCosetQuotient_sub_one`:
  the same pairing for the two coset permutation characters with the trivial character removed,
  one less than the number of double cosets.
* `TauCeti.characterPairing_ind_trivial_eq_card_doubleCosetQuotient`: the same value for the
  pairing of two induced trivial representations.
* `TauCeti.characterPairing_ofMulAction_eq_inv_card_mul_sum`: the pairing of a class function with
  a permutation character, as a sum weighted by fixed-point counts.
* `TauCeti.characterPairing_ofMulAction_eq_sum_stabilizer`: the twisted Burnside lemma, the
  pairing of a class function with a permutation character.
* `TauCeti.characterPairing_ofMulAction_eq_sum_finrank_invariants`: its form for the character of
  a representation `V`, a sum of dimensions of stabilizer invariants.
* `Subgroup.characterPairing_ofMulAction_quotient_eq_inv_card_mul_sum` and
  `Subgroup.characterPairing_ofMulAction_quotient_eq_finrank_invariants`: the same two statements on
  a coset space `G ⧸ H`, where the value is the average over `H` and `dim V^H`.
* `Representation.natCard_mul_finrank_invariants_of_character_eq`: the second of these for a
  representation with an integer-valued character, as an identity between integers.
* `Subgroup.characterPairing_ofMulAction_ofMulAction_quotient_eq_card_orbits`: the pairing of the
  permutation characters of `Y` and `G ⧸ H` is the `Nat.card` of the `H`-orbit space of `Y`.

## Implementation notes

The unnormalized orbit formula holds over any commutative ring `k`. The normalized orbit formulas
use a field `k` and assume `IsUnit (Nat.card G : k)` so that the `|G|⁻¹` in
`TauCeti.ClassFunction.characterPairing` is meaningful. In all of these the counts are cast into
`k`. The exception is `Representation.natCard_mul_finrank_invariants_of_character_eq`, which is an
identity between integers and assumes that the field `k` has characteristic zero. Neither algebraic
closure nor a decomposition into irreducible representations is needed.

The pairing `⟨χ, ψ⟩ = |G|⁻¹ ∑ g, χ g * ψ g⁻¹` is bilinear rather than Hermitian, and the inversion
in its second argument is exactly what `MulAction.fixedBy_inv` absorbs for finite sets.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Chapter 7.3, Exercise 7.3.
-/

public section

open MulAction

namespace TauCeti

open ClassFunction

universe u v w z

variable (k : Type u) {G : Type v}

variable [Field k] [Group G] in
/-- The character of an induced trivial representation is the coset permutation character. -/
private theorem ofCharacter_ind_trivial (H : Subgroup G) :
    ofCharacter ((Representation.trivial k H k).ind H.subtype) =
      ofCharacter (Representation.ofMulAction k G (G ⧸ H)) :=
  Subtype.ext (funext fun g => by
    rw [ofCharacter_apply, ofCharacter_apply, Representation.char_iso (indTrivialEquiv k H)])

section Fintype

variable [Group G] [Fintype G] (X : Type w) (Y : Type z) [MulAction G X] [MulAction G Y]

variable [CommRing k] in
/-- **Burnside's lemma for two permutation characters.** The unnormalized sum
`∑ g, χ_X(g) · χ_Y(g⁻¹)` is the `Nat.card` of the orbit space of `X × Y` times the order of `G`,
cast into any commutative ring. If either set is infinite, both sides vanish. -/
theorem sum_character_ofMulAction_mul_character_ofMulAction_eq_card_orbits_mul_card_group :
    ∑ g : G, (Representation.ofMulAction k G X).character g *
        (Representation.ofMulAction k G Y).character g⁻¹ =
      (Nat.card (orbitRel.Quotient G (X × Y)) : k) * Nat.card G := by
  by_cases h : Finite X ∧ Finite Y
  · obtain ⟨_, _⟩ := h
    rw [← Nat.cast_mul, ← sum_card_fixedBy_mul_card_fixedBy_eq_card_orbits_mul_card_group X Y,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [char_ofMulAction, char_ofMulAction, Nat.cast_mul, ← fixedBy_inv Y g]
    simp only [MulAction.fixedBy, Set.coe_ofPred]
  -- A nonzero orbit count would make the product both inhabited and finite.
  have hcard : Nat.card (orbitRel.Quotient G (X × Y)) = 0 := by
    by_contra hne
    obtain ⟨⟨ω⟩, _⟩ := Nat.card_ne_zero.mp hne
    have : Nonempty X := ⟨ω.out.1⟩
    have : Nonempty Y := ⟨ω.out.2⟩
    exact h (Prod.finite_iff.mp (Finite.of_finite_mulAction_orbitRel_quotient G (X × Y)))
  rw [not_and_or, not_finite_iff_infinite, not_finite_iff_infinite] at h
  rcases h with hX | hY <;> simp [Representation.character, hcard]

variable [Field k] in
/-- **The pairing of two permutation characters counts orbits on the product.** For a finite group
`G` whose order is invertible in `k`, the normalized pairing of the characters of `k[X]` and `k[Y]`
is the `Nat.card` of the orbit space of `X × Y`, hence zero if either set is infinite. -/
theorem characterPairing_ofMulAction_eq_card_orbits (hG : IsUnit (Nat.card G : k)) :
    characterPairing (ofCharacter (Representation.ofMulAction k G X))
        (ofCharacter (Representation.ofMulAction k G Y)) =
      (Nat.card (orbitRel.Quotient G (X × Y)) : k) := by
  rw [characterPairing_ofCharacter,
    sum_character_ofMulAction_mul_character_ofMulAction_eq_card_orbits_mul_card_group,
    mul_comm (Nat.card (orbitRel.Quotient G (X × Y)) : k), inv_mul_cancel_left₀ hG.ne_zero]

end Fintype

variable [Field k] [Group G]

section Twisted

variable {k} [Fintype G]

/-- The pairing of a class function with a permutation character is the normalized sum of the
class function weighted by fixed-point counts. -/
theorem characterPairing_ofMulAction_eq_inv_card_mul_sum (X : Type w) [MulAction G X]
    [Finite X] (f : ClassFunction k G) :
    characterPairing f (ofCharacter (Representation.ofMulAction k G X)) =
      (Nat.card G : k)⁻¹ * ∑ g : G, Nat.card (fixedBy X g) • f.val g := by
  rw [characterPairing_apply]
  refine congrArg _ (Finset.sum_congr rfl fun g _ ↦ ?_)
  rw [ofCharacter_apply, char_ofMulAction, nsmul_eq_mul, mul_comm, ← fixedBy_inv X g]
  -- The set `fixedBy X g⁻¹`, coerced to a type, unfolds to the subtype `{x // g⁻¹ • x = x}` that
  -- `char_ofMulAction` produces.
  rfl

open scoped Classical in
/-- **The twisted Burnside lemma.** For a finite group `G` whose order is invertible in `k`, the
pairing of a class function `f` with the permutation character of a finite `G`-set `X` is a sum
over the orbits of `G` on `X`: an orbit `ω` contributes the average of `f` over the stabilizer
`G_ω` of a point of `ω`,

`|G|⁻¹ ∑ g, f(g) · |X^g| = ∑ ω, |G_ω|⁻¹ ∑ h ∈ G_ω, f(h)`.

For `f = 1` this is Burnside's lemma, and for `f` the permutation character of a second `G`-set
`Y` the right side gives the `Nat.card` of the orbit space of `X × Y`
(`TauCeti.characterPairing_ofMulAction_eq_card_orbits`). -/
theorem characterPairing_ofMulAction_eq_sum_stabilizer (X : Type w) [MulAction G X] [Fintype X]
    (hG : IsUnit (Nat.card G : k)) (f : ClassFunction k G) :
    characterPairing f (ofCharacter (Representation.ofMulAction k G X)) =
      ∑ ω : orbitRel.Quotient G X,
        (Nat.card (stabilizer G ω.out) : k)⁻¹ * ∑ h : stabilizer G ω.out, f.val h := by
  rw [characterPairing_ofMulAction_eq_inv_card_mul_sum, sum_card_fixedBy_nsmul]
  exact inv_natCard_mul_sum_eq_sum_quotient _
    (sum_stabilizer_smul (ClassFunction.mem_iff.mp f.property))
    (natCast_natCard_orbit_ne_zero hG.ne_zero)

open scoped Classical in
/-- **Stabilizer invariants and the permutation character.** For a finite group `G` whose order
is invertible in `k`, the pairing of the character of a finite-dimensional representation `V` with
the permutation character of a finite `G`-set `X` is the sum, over the orbits `ω` of `G` on `X`, of
the dimensions of the invariants of the stabilizers `G_ω` in `V`, cast into `k`. This is
`TauCeti.characterPairing_ofMulAction_eq_sum_stabilizer` with each stabilizer average of the
character read as a dimension of invariants.

For a simple `V` the value is the multiplicity of `V` in `k[X]` times `dim_k End_G(V)`, cast into
`k`. In particular, when `End_G(V) = k` this is the multiplicity cast into `k`. -/
theorem characterPairing_ofMulAction_eq_sum_finrank_invariants (X : Type w) [MulAction G X]
    [Fintype X] (hG : IsUnit (Nat.card G : k)) {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) :
    characterPairing (ofCharacter ρ) (ofCharacter (Representation.ofMulAction k G X)) =
      ∑ ω : orbitRel.Quotient G X,
        (Module.finrank k
          (Representation.invariants (ρ.comp (stabilizer G ω.out).subtype)) : k) := by
  rw [characterPairing_ofMulAction_eq_sum_stabilizer X hG]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  let : Invertible (Nat.card (stabilizer G ω.out) : k) :=
    (isUnit_natCard_subgroup _ hG).invertible
  simp only [ofCharacter_apply]
  exact Representation.card_inv_mul_sum_char_eq_finrank
    (ρ := ρ.comp (stabilizer G ω.out).subtype)

end Twisted

section Subgroups

variable [Fintype G] (H K : Subgroup G)

/-- **The pairing of two coset permutation characters counts double cosets.** For a finite group
`G` whose order is invertible in `k`, the normalized pairing of the characters of `k[G ⧸ H]` and
`k[G ⧸ K]` is the number of double cosets `H \ G / K`. -/
theorem characterPairing_ofMulAction_quotient_eq_card_doubleCosetQuotient
    (hG : IsUnit (Nat.card G : k)) :
    characterPairing (ofCharacter (Representation.ofMulAction k G (G ⧸ H)))
        (ofCharacter (Representation.ofMulAction k G (G ⧸ K))) =
      (Nat.card (DoubleCoset.Quotient (H : Set G) K) : k) := by
  rw [characterPairing_ofMulAction_eq_card_orbits k (G ⧸ H) (G ⧸ K) hG,
    card_doubleCosetQuotient_eq_card_orbitQuotient]

/-- **The pairing of two coset permutation characters with the trivial character removed.** For a
finite group `G` whose order is invertible in `k`, subtracting the character of the one-point
`G`-set from each of the characters of `k[G ⧸ H]` and `k[G ⧸ K]` drops their pairing from the
number of double cosets `H \ G / K` to one less than it: the three extra Burnside terms are `1`
each, because `G` is transitive on each coset space and on the point.

For `K = H` this is the norm of the augmentation, or Steinberg, character of `k[G ⧸ H]`, whose
value is therefore `#(H \ G / H) - 1`. -/
theorem characterPairing_ofMulAction_quotient_sub_punit_eq_card_doubleCosetQuotient_sub_one
    (hG : IsUnit (Nat.card G : k)) :
    characterPairing
        (ofCharacter (Representation.ofMulAction k G (G ⧸ H)) -
          ofCharacter (Representation.ofMulAction k G PUnit.{w + 1}))
        (ofCharacter (Representation.ofMulAction k G (G ⧸ K)) -
          ofCharacter (Representation.ofMulAction k G PUnit.{w + 1})) =
      (Nat.card (DoubleCoset.Quotient (H : Set G) K) : k) - 1 := by
  have hpq (L : Subgroup G) :
      characterPairing (ofCharacter (Representation.ofMulAction k G (G ⧸ L)))
        (ofCharacter (Representation.ofMulAction k G PUnit.{w + 1})) = 1 := by
    have := isPretransitive_prod_left (G := G) (G ⧸ L) PUnit.{w + 1}
    rw [characterPairing_ofMulAction_eq_card_orbits k _ _ hG,
      MulAction.card_orbitRelQuotient_eq_one]
    norm_num
  have hqq : characterPairing (ofCharacter (Representation.ofMulAction k G PUnit.{w + 1}))
      (ofCharacter (Representation.ofMulAction k G PUnit.{w + 1})) = 1 := by
    have := isPretransitive_prod_left (G := G) PUnit.{w + 1} PUnit.{w + 1}
    rw [characterPairing_ofMulAction_eq_card_orbits k _ _ hG,
      MulAction.card_orbitRelQuotient_eq_one]
    norm_num
  simp only [map_sub, LinearMap.sub_apply]
  rw [characterPairing_ofMulAction_quotient_eq_card_doubleCosetQuotient k H K hG, hpq H,
    (characterPairing_symm _ _).trans (hpq K), hqq]
  ring

/-- **The pairing of two induced trivial representations counts double cosets.** For a finite
group `G` whose order is invertible in `k`, the pairing of the characters of `Ind_H^G 1` and
`Ind_K^G 1` is the number of double cosets `H \ G / K`.

For `K = H` this is the classical statement that `⟨Ind_H^G 1, Ind_H^G 1⟩_G` counts `H \ G / H`. -/
theorem characterPairing_ind_trivial_eq_card_doubleCosetQuotient (hG : IsUnit (Nat.card G : k)) :
    characterPairing (ofCharacter ((Representation.trivial k H k).ind H.subtype))
        (ofCharacter ((Representation.trivial k K k).ind K.subtype)) =
      (Nat.card (DoubleCoset.Quotient (H : Set G) K) : k) := by
  rw [ofCharacter_ind_trivial, ofCharacter_ind_trivial,
    characterPairing_ofMulAction_quotient_eq_card_doubleCosetQuotient k H K hG]

end Subgroups

end TauCeti

namespace Subgroup

open TauCeti TauCeti.ClassFunction

variable {k G : Type*} [Field k] [Group G] [Fintype G]

open scoped Classical in
/-- **The twisted Burnside lemma on a coset space.** For a finite group `G` whose order is
invertible in `k` and a subgroup `H`, the pairing of a class function `f` with the permutation
character of `G ⧸ H` is the average of `f` over `H`,

`|G|⁻¹ ∑ g, f(g) · |(G ⧸ H)^g| = |H|⁻¹ ∑ h ∈ H, f(h)`.

The permutation character of `G ⧸ H` is that of `Ind_H^G 1` (`TauCeti.char_ind_trivial`), so this is
Frobenius reciprocity against the trivial character of `H`. -/
theorem characterPairing_ofMulAction_quotient_eq_inv_card_mul_sum (H : Subgroup G)
    (hG : IsUnit (Nat.card G : k)) (f : ClassFunction k G) :
    characterPairing f (ofCharacter (Representation.ofMulAction k G (G ⧸ H))) =
      (Nat.card H : k)⁻¹ * ∑ h : H, f.val h := by
  rw [characterPairing_ofMulAction_eq_inv_card_mul_sum,
    H.sum_card_fixedBy_quotient_nsmul (ClassFunction.mem_iff.mp f.property), nsmul_eq_mul,
    ← mul_assoc, H.inv_natCard_mul_index hG]

/-- **The pairing of a permutation character with a coset permutation character counts orbits of
the subgroup.** For a finite group `G` whose order is invertible in `k`, a subgroup `H` and any
`G`-set `Y`, the pairing of the permutation characters of `Y` and `G ⧸ H` is the `Nat.card` of the
`H`-orbit space of `Y`. These orbits correspond to the `G`-orbits on `Y × G ⧸ H` marked by the
coset `H` (`TauCeti.MulAction.orbitRelQuotientEquivProdQuotient`). -/
theorem characterPairing_ofMulAction_ofMulAction_quotient_eq_card_orbits (H : Subgroup G)
    (hG : IsUnit (Nat.card G : k)) (Y : Type*) [MulAction G Y] :
    characterPairing (ofCharacter (Representation.ofMulAction k G Y))
        (ofCharacter (Representation.ofMulAction k G (G ⧸ H))) =
      Nat.card (orbitRel.Quotient H Y) := by
  rw [characterPairing_ofMulAction_eq_card_orbits k Y (G ⧸ H) hG,
    Nat.card_congr (TauCeti.MulAction.orbitRelQuotientEquivProdQuotient Y H).symm]

/-- **Frobenius reciprocity for a coset permutation character.** For a finite group `G` whose
order is invertible in `k`, a subgroup `H` and a finite-dimensional representation `V`, the pairing
of the character of `V` with the permutation character of `G ⧸ H` is the dimension of the
`H`-invariants of `V`, cast into `k`.

For a simple `V` this is the multiplicity of `V` in `k[G ⧸ H]` times `dim_k End_G(V)`, cast into
`k`. In particular, when `End_G(V) = k` this is the multiplicity cast into `k`. -/
theorem characterPairing_ofMulAction_quotient_eq_finrank_invariants (H : Subgroup G)
    (hG : IsUnit (Nat.card G : k)) {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) :
    characterPairing (ofCharacter ρ) (ofCharacter (Representation.ofMulAction k G (G ⧸ H))) =
      Module.finrank k (Representation.invariants (ρ.comp H.subtype)) := by
  classical
  let : Invertible (Nat.card H : k) := (isUnit_natCard_subgroup H hG).invertible
  rw [H.characterPairing_ofMulAction_quotient_eq_inv_card_mul_sum hG]
  simp only [ofCharacter_apply]
  exact Representation.card_inv_mul_sum_char_eq_finrank (ρ := ρ.comp H.subtype)

end Subgroup

namespace Representation

open TauCeti

/-- **Frobenius reciprocity for an integer-valued character.** Let `ρ` be a representation of a
finite group `G` over a field of characteristic zero whose character takes the integer values `χ`.
Then the order of `G` times the dimension of the `H`-invariants of `ρ` is the sum over `G` of the
products of `χ` with the permutation character of `G ⧸ H`. In particular, among fields of
characteristic zero, the dimension depends only on `χ` and `H`, and not on the field or on the model
of the representation. -/
theorem natCard_mul_finrank_invariants_of_character_eq {k G V : Type*} [Field k] [CharZero k]
    [Group G] [Fintype G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) {χ : G → ℤ} (hρ : ∀ g, ρ.character g = χ g) (H : Subgroup G) :
    (Nat.card G : ℤ) * Module.finrank k (invariants (ρ.comp H.subtype)) =
      ∑ g, Nat.card (fixedBy (G ⧸ H) g) * χ g := by
  have hG : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h := H.characterPairing_ofMulAction_quotient_eq_finrank_invariants hG.isUnit ρ
  rw [characterPairing_ofMulAction_eq_inv_card_mul_sum, inv_mul_eq_iff_eq_mul₀ hG] at h
  simp only [nsmul_eq_mul, ClassFunction.ofCharacter_apply, hρ] at h
  exact_mod_cast h.symm

end Representation
