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
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.GroupAction.Burnside
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.GroupTheory.Index.Basic

/-!
# The pairing of two permutation characters counts double cosets

The character of a permutation representation `k[X]` counts fixed points, so the normalized
pairing of two permutation characters is the Burnside average
`|G|⁻¹ ∑ g, |X^g| · |Y^g|`, which counts the orbits of `G` on `X × Y`.  Taking `X = G ⧸ H` and
`Y = G ⧸ K` and identifying those orbits with double cosets gives

`⟨Ind_H^G 1, Ind_K^G 1⟩_G = #(H \ G / K)`,

the pairing of two induced trivial representations.

More generally, pairing any class function `f` with the permutation character of `X` gives the
twisted Burnside lemma

`|G|⁻¹ ∑ g, f(g) · |X^g| = ∑ ω ∈ X / G, |G_ω|⁻¹ ∑ h ∈ G_ω, f(h)`,

a sum over the orbits of the averages of `f` over the point stabilizers. For the character of a
representation `V` each average is the dimension of the stabilizer invariants `V^{G_ω}`, cast into
`k`, and for `X = G ⧸ H` there is one orbit, with stabilizer `H`: the pairing of the character of
`V` with that of `k[G ⧸ H] ≅ Ind_H^G 1` is `dim V^H`, which is Frobenius reciprocity for
permutation representations in character form. For the permutation character of a second finite
`G`-set `Y` the average over `H` is, by Burnside's lemma for `H`, the number of orbits of `H` on
`Y`.

These values are dimensions of invariants, equivalently of `Hom_G(k[X], V)`, and not
multiplicities in general. For a simple `V` the dimension of `Hom_G(k[X], V)` is the multiplicity
of `V` in the semisimple `k[X]` times `dim_k End_G(V)`, so it is the multiplicity only when
`End_G(V) = k`, for instance over an algebraically closed field.

## Main statements

* `TauCeti.sum_character_ofMulAction_mul_character_ofMulAction_eq_card_orbits_mul_card_group`:
  Burnside's lemma as an unnormalized identity of character sums.
* `TauCeti.characterPairing_ofMulAction_eq_card_orbits`: the pairing of two permutation characters
  is the number of orbits of `G` on the product.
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
* `Subgroup.characterPairing_ofMulAction_ofMulAction_quotient_eq_card_orbits`: the pairing of the
  permutation characters of a `G`-set `Y` and of `G ⧸ H` is the number of orbits of `H` on `Y`.

## Implementation notes

All the identities are equalities in the coefficient field `k`, with the counts cast into `k`, and
the normalized ones assume `IsUnit (Nat.card G : k)` so that the `|G|⁻¹` in
`TauCeti.ClassFunction.characterPairing` is meaningful.  No algebraic closure and no orthogonality
of irreducible characters is used: the proof is Burnside's lemma, not a decomposition of the
permutation representation into irreducibles.  In particular the statements are valid in
characteristic `p` for `p ∤ |G|` and without assuming `k` algebraically closed; Maschke's theorem
does make the permutation representation semisimple under exactly this hypothesis, but nothing
below uses that, only the fact that its character counts fixed points.

The pairing `⟨χ, ψ⟩ = |G|⁻¹ ∑ g, χ g * ψ g⁻¹` is bilinear rather than Hermitian, and the inversion
in its second argument is exactly what `MulAction.fixedBy_inv` absorbs.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Chapter 7.3, Exercise 7.3.
-/

public section

open MulAction

namespace TauCeti

open ClassFunction

universe u v w z

variable (k : Type u) {G : Type v} [Field k] [Group G]

/-- The character of an induced trivial representation is the coset permutation character. -/
private theorem ofCharacter_ind_trivial (H : Subgroup G) :
    ofCharacter ((Representation.trivial k H k).ind H.subtype) =
      ofCharacter (Representation.ofMulAction k G (G ⧸ H)) :=
  Subtype.ext (funext fun g => by
    rw [ofCharacter_apply, ofCharacter_apply, Representation.char_iso (indTrivialEquiv k H)])

section Fintype

variable [Fintype G] (X : Type w) (Y : Type z) [MulAction G X] [MulAction G Y] [Finite X]
  [Finite Y]

/-- **Burnside's lemma for two permutation characters.** The unnormalized sum
`∑ g, χ_X(g) · χ_Y(g⁻¹)` is the number of orbits of `G` on `X × Y` times the order of `G`.

This form carries no division, so it holds over any field. -/
theorem sum_character_ofMulAction_mul_character_ofMulAction_eq_card_orbits_mul_card_group :
    ∑ g : G, (Representation.ofMulAction k G X).character g *
        (Representation.ofMulAction k G Y).character g⁻¹ =
      (Nat.card (orbitRel.Quotient G (X × Y)) : k) * Nat.card G := by
  have hsum : ∀ g : G, (Representation.ofMulAction k G X).character g *
      (Representation.ofMulAction k G Y).character g⁻¹ =
      ((Nat.card (fixedBy X g) * Nat.card (fixedBy Y g) : ℕ) : k) := by
    intro g
    -- `MulAction.fixedBy X g` unfolds to the subtype `{x // g • x = x}` that `char_ofMulAction`
    -- produces, so the two sides agree once `fixedBy_inv` has absorbed the inversion.
    rw [char_ofMulAction, char_ofMulAction, Nat.cast_mul, ← fixedBy_inv Y g]
    rfl
  rw [Finset.sum_congr rfl fun g _ => hsum g, ← Nat.cast_sum,
    sum_card_fixedBy_mul_card_fixedBy_eq_card_orbits_mul_card_group X Y, Nat.cast_mul]

/-- **The pairing of two permutation characters counts orbits on the product.** For a finite group
`G` whose order is invertible in `k`, the normalized pairing of the characters of `k[X]` and `k[Y]`
is the number of orbits of `G` on `X × Y`. -/
theorem characterPairing_ofMulAction_eq_card_orbits (hG : IsUnit (Nat.card G : k)) :
    characterPairing (ofCharacter (Representation.ofMulAction k G X))
        (ofCharacter (Representation.ofMulAction k G Y)) =
      (Nat.card (orbitRel.Quotient G (X × Y)) : k) := by
  rw [characterPairing_ofCharacter,
    sum_character_ofMulAction_mul_character_ofMulAction_eq_card_orbits_mul_card_group,
    mul_comm (Nat.card (orbitRel.Quotient G (X × Y)) : k), inv_mul_cancel_left₀ hG.ne_zero]

end Fintype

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
`Y` the right side counts the orbits of `G` on `X × Y`
(`TauCeti.characterPairing_ofMulAction_eq_card_orbits`). -/
theorem characterPairing_ofMulAction_eq_sum_stabilizer (X : Type w) [MulAction G X] [Fintype X]
    (hG : IsUnit (Nat.card G : k)) (f : ClassFunction k G) :
    characterPairing f (ofCharacter (Representation.ofMulAction k G X)) =
      ∑ ω : orbitRel.Quotient G X,
        (Nat.card (stabilizer G ω.out) : k)⁻¹ * ∑ h : stabilizer G ω.out, f.val h := by
  rw [characterPairing_ofMulAction_eq_inv_card_mul_sum, sum_card_fixedBy_nsmul,
    sum_eq_sum_natCard_orbit_nsmul _ (sum_stabilizer_smul (ClassFunction.mem_iff.mp f.property)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  -- By orbit–stabilizer, the orbit has `[G : G_ω]` points.
  rw [nsmul_eq_mul, Nat.card_coe_set_eq, ← index_stabilizer, ← mul_assoc,
    (stabilizer G ω.out).inv_natCard_mul_index hG]

open scoped Classical in
/-- **Stabilizer invariants and the permutation character.** For a finite group `G` whose order
is invertible in `k`, the pairing of the character of a finite-dimensional representation `V` with
the permutation character of a finite `G`-set `X` is the sum, over the orbits `ω` of `G` on `X`, of
the dimensions of the invariants of the stabilizers `G_ω` in `V`, cast into `k`. This is
`TauCeti.characterPairing_ofMulAction_eq_sum_stabilizer` with each stabilizer average of the
character read as a dimension of invariants.

For a simple `V` the value is the multiplicity of `V` in `k[X]` times `dim_k End_G(V)`, cast into
`k`; it is the multiplicity itself only when `End_G(V) = k`. -/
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
the subgroup.** For a finite group `G` whose order is invertible in `k`, a subgroup `H` and a finite
`G`-set `Y`, the pairing of the permutation characters of `Y` and of `G ⧸ H` is the number of
orbits of `H` on `Y`: by the twisted Burnside lemma on `G ⧸ H` it is the average over `H` of the
fixed-point counts on `Y`, which Burnside's lemma for `H` evaluates. -/
theorem characterPairing_ofMulAction_ofMulAction_quotient_eq_card_orbits (H : Subgroup G)
    (hG : IsUnit (Nat.card G : k)) (Y : Type*) [MulAction G Y] [Finite Y] :
    characterPairing (ofCharacter (Representation.ofMulAction k G Y))
        (ofCharacter (Representation.ofMulAction k G (G ⧸ H))) =
      Nat.card (orbitRel.Quotient H Y) := by
  classical
  have := Fintype.ofFinite Y
  have hburnside := sum_card_fixedBy_eq_card_orbits_mul_card_group H Y
  simp only [← Nat.card_eq_fintype_card] at hburnside
  have hchar (h : H) : (ofCharacter (Representation.ofMulAction k G Y)).val h =
      (Nat.card (fixedBy Y h) : k) := by
    rw [ofCharacter_apply, char_ofMulAction]
    exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_fixedBy.symm))
  rw [H.characterPairing_ofMulAction_quotient_eq_inv_card_mul_sum hG, Fintype.sum_congr _ _ hchar,
    ← Nat.cast_sum, hburnside, Nat.cast_mul, mul_comm, mul_assoc,
    mul_inv_cancel₀ (isUnit_natCard_subgroup H hG).ne_zero, mul_one]

/-- **Frobenius reciprocity for a coset permutation character.** For a finite group `G` whose
order is invertible in `k`, a subgroup `H` and a finite-dimensional representation `V`, the pairing
of the character of `V` with the permutation character of `G ⧸ H` is the dimension of the
`H`-invariants of `V`, cast into `k`.

For a simple `V` this is the multiplicity of `V` in `k[G ⧸ H]` times `dim_k End_G(V)`, cast into
`k`; it is the multiplicity itself only when `End_G(V) = k`. -/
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
