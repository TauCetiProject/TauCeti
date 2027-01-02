/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.InductionProduct
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Pieri
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# The horizontal-strip rule for induced symmetric-group characters

Inducing `χ^ν ⊠ 1` from the consecutive block subgroup `Sₙ × Sᵣ` to `S_(n+r)` gives the sum
of the Specht characters `χ^μ` for which `μ / ν` is a horizontal `r`-strip, each once. The same
holds for `1 ⊠ χ^ν` induced from `Sᵣ × Sₙ` to `S_(r+n)`, with the trivial block first.
These are identities of class functions over any commutative ring, including for `n = 0` and
`r = 0`. The strip condition is `YoungDiagram.InterlacedBy`. Over `ℂ`, the normalized character
pairing computes each multiplicity as either zero or one. Together with Frobenius reciprocity,
this also computes the multiplicity on restriction to the block subgroup.

The stable Frobenius characteristic and the Pieri rule for Schur functions give the identity
over `ℂ`. Both sides come from `ℤ` by `RingHom.map_inductionProduct` and
`TauCeti.spechtChar_cast`, so injectivity of the cast into `ℂ` gives the integral identity.
Changing coefficients then gives the traces on the Specht modules over the given ring,
without asserting a decomposition of representations over that ring.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Sections 5 and 7, especially (5.16) and (7.3)–(7.4).
-/

public section

namespace Nat.Partition

open TauCeti Equiv ClassFunction

/-- A multiplicity-free Schur product over `ℂ` gives an identity of Specht characters over
any commutative ring. -/
private theorem inductionProduct_spechtCharacter_eq_sum_of_stableSymmetricMul
    {R : Type*} [CommRing R] {m n : ℕ} (κ : m.Partition) (ν : n.Partition)
    (s : Finset (m + n).Partition)
    (h : stableSymmetricMul ℂ m n (stableSchur ℂ κ) (stableSchur ℂ ν) =
      ∑ μ ∈ s, stableSchur ℂ μ) :
    inductionProduct (ofCharacter (spechtModule (R := R) κ).ρ)
        (ofCharacter (spechtModule (R := R) ν).ρ) =
      ∑ μ ∈ s, ofCharacter (spechtModule (R := R) μ).ρ := by
  have hℤ : inductionProduct (ofCharacter (spechtModule (R := ℤ) κ).ρ)
        (ofCharacter (spechtModule (R := ℤ) ν).ρ) =
      ∑ μ ∈ s, ofCharacter (spechtModule (R := ℤ) μ).ρ := by
    have hinj : Function.Injective
        (ClassFunction.map (G := Perm (Fin (m + n))) (Int.castRingHom ℂ)) := by
      intro f g hfg
      ext σ
      apply (Int.castRingHom ℂ).injective_int
      simpa only [ClassFunction.map_apply] using congrArg (fun χ => χ.val σ) hfg
    have hχ {d : ℕ} (μ : d.Partition) :=
      ((Int.castRingHom ℂ).map_ofCharacter_spechtModule μ).trans μ.ofCharacter_spechtModuleℂ.symm
    apply hinj
    rw [RingHom.map_inductionProduct, map_sum]
    rw [hχ κ, hχ ν, Finset.sum_congr (s₁ := s) rfl fun μ _ => hχ μ]
    apply (stableFrobeniusCharacteristic (m + n)).injective
    simpa only [stableFrobeniusCharacteristic_inductionProduct,
      stableFrobeniusCharacteristic_spechtCharacter, map_sum] using h
  rw [← (Int.castRingHom R).map_ofCharacter_spechtModule κ,
    ← (Int.castRingHom R).map_ofCharacter_spechtModule ν, ← RingHom.map_inductionProduct]
  rw [hℤ, map_sum]
  exact Finset.sum_congr rfl fun μ _ => (Int.castRingHom R).map_ofCharacter_spechtModule μ

open scoped Classical in
/-- Pairing `χ^μ` against the sum of the Specht characters `χ^μ'` over the partitions satisfying
`p` gives one if `μ` satisfies `p`, and zero otherwise. -/
private theorem characterPairing_spechtCharacter_sum_filter {N : ℕ} (μ : N.Partition)
    (p : N.Partition → Prop) :
    characterPairing (ofCharacter (spechtModuleℂ μ).ρ)
        (∑ μ' : N.Partition with p μ', ofCharacter (spechtModule (R := ℂ) μ').ρ) =
      if p μ then 1 else 0 := by
  rw [← spechtCharacterBasis_repr]
  rw [← Finset.sum_congr rfl fun (ν : N.Partition) _ =>
    (spechtCharacterBasis_apply ν).trans ν.ofCharacter_spechtModuleℂ]
  simp only [map_sum, Module.Basis.repr_self, sum_apply, Finsupp.single_apply]
  simp

open scoped Classical in
/-- Over any commutative ring, inducing a Specht character times the trivial character
gives the sum of Specht characters obtained by adding a horizontal strip. -/
theorem inductionProduct_spechtCharacter_trivial {R : Type*} [CommRing R] {n : ℕ}
    (ν : n.Partition) (r : ℕ) :
    inductionProduct (ofCharacter (spechtModule (R := R) ν).ρ)
        (ofCharacter (Representation.trivial R (Perm (Fin r)) R)) =
      ∑ μ : (n + r).Partition with
        (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition ν),
        ofCharacter (spechtModule (R := R) μ).ρ := by
  rw [← r.ofCharacter_spechtModule_indiscrete]
  apply inductionProduct_spechtCharacter_eq_sum_of_stableSymmetricMul
  rw [stableSchur_indiscrete, stableSymmetricMul_stableSchur_stableHsymm]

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
  rw [ν.ofCharacter_spechtModuleℂ, inductionProduct_spechtCharacter_trivial,
    characterPairing_spechtCharacter_sum_filter]

open scoped Classical in
/-- The horizontal-strip sum of Specht characters over any commutative ring, with the
trivial block `Sᵣ` first. -/
theorem inductionProduct_trivial_spechtCharacter {R : Type*} [CommRing R] (r : ℕ) {n : ℕ}
    (ν : n.Partition) :
    inductionProduct (ofCharacter (Representation.trivial R (Perm (Fin r)) R))
        (ofCharacter (spechtModule (R := R) ν).ρ) =
      ∑ μ : (r + n).Partition with
        (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition ν),
        ofCharacter (spechtModule (R := R) μ).ρ := by
  rw [← r.ofCharacter_spechtModule_indiscrete]
  apply inductionProduct_spechtCharacter_eq_sum_of_stableSymmetricMul
  rw [stableSchur_indiscrete, stableSymmetricMul_stableHsymm_stableSchur]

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
  rw [ν.ofCharacter_spechtModuleℂ, inductionProduct_trivial_spechtCharacter,
    characterPairing_spechtCharacter_sum_filter]

end Nat.Partition
