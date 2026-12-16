/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.InductionProduct
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Pieri

/-!
# The horizontal-strip rule for induced symmetric-group characters

Inducing `χ^ν ⊠ 1` from the consecutive block subgroup `Sₙ × Sᵣ` to `S_(n+r)` gives the sum
of the Specht characters `χ^μ` for which `μ / ν` is a horizontal `r`-strip, each once. The same
holds for `1 ⊠ χ^ν` induced from `Sᵣ × Sₙ` to `S_(r+n)`, with the trivial block first.
The strip condition is the existing `YoungDiagram.InterlacedBy`, and the result includes
`n = 0` and `r = 0`. The normalized character pairing computes each multiplicity as either
zero or one. Together with Frobenius reciprocity, this also computes the multiplicity on
restriction to the block subgroup.

These character identities follow from multiplication of the stable Frobenius characteristic
and the Pieri rule for Schur functions. They provide the ordinary character calculation used
when comparing parabolic induction with deformations of the symmetric-group algebra.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Sections 5 and 7, especially (5.16) and (7.3)–(7.4).
-/

public section

namespace Nat.Partition

open TauCeti Equiv ClassFunction

open scoped Classical in
/-- Pairing `χ^μ` against the sum of the Specht characters `χ^μ'` over the partitions satisfying
`p` gives one if `μ` satisfies `p`, and zero otherwise. -/
private theorem characterPairing_spechtCharacter_sum_filter {N : ℕ} (μ : N.Partition)
    (p : N.Partition → Prop) :
    characterPairing (ofCharacter (spechtModuleℂ μ).ρ)
        (∑ μ' : N.Partition with p μ', ofCharacter (spechtModuleℂ μ').ρ) =
      if p μ then 1 else 0 := by
  rw [← spechtCharacterBasis_repr]
  simp only [← spechtCharacterBasis_apply, map_sum, Module.Basis.repr_self, Finset.sum_apply',
    Finsupp.single_apply]
  simp

open scoped Classical in
/-- Inducing the external product of a Specht character with the trivial character adds a
horizontal strip, with multiplicity one. -/
theorem inductionProduct_spechtCharacter_trivial {n : ℕ} (ν : n.Partition) (r : ℕ) :
    inductionProduct (ofCharacter (spechtModuleℂ ν).ρ)
        (ofCharacter (Representation.trivial ℂ (Perm (Fin r)) ℂ)) =
      ∑ μ : (n + r).Partition with
        (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition ν),
        ofCharacter (spechtModuleℂ μ).ρ := by
  apply (stableFrobeniusCharacteristic (n + r)).injective
  simp only [stableFrobeniusCharacteristic_inductionProduct,
    stableFrobeniusCharacteristic_spechtCharacter, stableFrobeniusCharacteristic_trivial,
    stableSymmetricMul_stableSchur_stableHsymm, map_sum]

open scoped Classical in
/-- The multiplicity of `χ^μ` in the induction of `χ^ν ⊠ 1` is one exactly on horizontal
strips, and is zero otherwise. -/
@[simp]
theorem characterPairing_inductionProduct_spechtCharacter_trivial {n : ℕ}
    (ν : n.Partition) (r : ℕ) (μ : (n + r).Partition) :
    characterPairing (ofCharacter (spechtModuleℂ μ).ρ)
        (inductionProduct (ofCharacter (spechtModuleℂ ν).ρ)
          (ofCharacter (Representation.trivial ℂ (Perm (Fin r)) ℂ))) =
      if (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition ν)
        then 1 else 0 := by
  rw [inductionProduct_spechtCharacter_trivial, characterPairing_spechtCharacter_sum_filter]

open scoped Classical in
/-- Inducing the external product of the trivial character with a Specht character adds a
horizontal strip, with multiplicity one. This is the order of the factors in which the trivial
block `Sᵣ` comes first. -/
theorem inductionProduct_trivial_spechtCharacter (r : ℕ) {n : ℕ} (ν : n.Partition) :
    inductionProduct (ofCharacter (Representation.trivial ℂ (Perm (Fin r)) ℂ))
        (ofCharacter (spechtModuleℂ ν).ρ) =
      ∑ μ : (r + n).Partition with
        (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition ν),
        ofCharacter (spechtModuleℂ μ).ρ := by
  apply (stableFrobeniusCharacteristic (r + n)).injective
  simp only [stableFrobeniusCharacteristic_inductionProduct,
    stableFrobeniusCharacteristic_spechtCharacter, stableFrobeniusCharacteristic_trivial,
    stableSymmetricMul_stableHsymm_stableSchur, map_sum]

open scoped Classical in
/-- The multiplicity of `χ^μ` in the induction of `1 ⊠ χ^ν` is one exactly on horizontal
strips, and is zero otherwise. -/
@[simp]
theorem characterPairing_inductionProduct_trivial_spechtCharacter (r : ℕ) {n : ℕ}
    (ν : n.Partition) (μ : (r + n).Partition) :
    characterPairing (ofCharacter (spechtModuleℂ μ).ρ)
        (inductionProduct (ofCharacter (Representation.trivial ℂ (Perm (Fin r)) ℂ))
          (ofCharacter (spechtModuleℂ ν).ρ)) =
      if (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition ν)
        then 1 else 0 := by
  rw [inductionProduct_trivial_spechtCharacter, characterPairing_spechtCharacter_sum_filter]

end Nat.Partition
