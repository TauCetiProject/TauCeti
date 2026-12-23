/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.ClassFunction
public import TauCeti.RepresentationTheory.Symmetric.Stable.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# Schur positivity of the Frobenius characteristic of a character

The Schur coordinates of the Frobenius characteristic `ch_n(f)` of a class function `f` of `Sₙ` are
the pairings of `f` with the irreducible characters `χ^μ`. When `f` is the character of a
finite-dimensional complex representation `V`, the pairing with `χ^μ` is the multiplicity of the
Specht module `S^μ` in `V`, the dimension of the space of `Sₙ`-equivariant maps `S^μ → V`
(`TauCeti.stableSchurBasis_repr_stableFrobeniusCharacteristic_ofCharacter`). When `f` is induced
from the character of a finite-dimensional complex representation `W` of a subgroup `S ≤ Sₙ`,
Frobenius reciprocity makes it the dimension of the space of `S`-equivariant maps `S^μ → W`.

In both cases the Schur coordinates are natural numbers. Hence a symmetric function with integer
coefficients is **Schur positive**, its coordinates in the Schur basis being nonnegative, as soon as
its image over `ℂ` is the characteristic of a character, or of a character induced from a subgroup.
This is how representations of wreath products `Sₖ ≀ Sₘ`, induced to the symmetric group on `m * k`
letters, show that plethysms of Schur functions are Schur positive.

## Main results

* `TauCeti.stableSchurBasis_repr_stableFrobeniusCharacteristic_indClassFunction_ofCharacter`: the
  coefficient of `s_μ` in `ch_n(Ind_S χ_W)` is the dimension of the space of intertwining maps from
  the restriction of `S^μ` to `S` into `W`.
* `TauCeti.SymmetricFunction.schurBasis_repr_nonneg_of_map_eq_ofCharacter` and
  `TauCeti.SymmetricFunction.schurBasis_repr_nonneg_of_map_eq_indClassFunction_ofCharacter`: Schur
  positivity over `ℤ` of a symmetric function whose image over `ℂ` is such a characteristic.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 7, for the characteristic map and its values on characters.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Chapter 7, Appendix 2, pp. 448–449, for the
  Schur positivity of plethysm.
* [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics) at
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`,
  `EnumerativeCombinatorics/SymmetricGroupCharacter/InducedCharacteristic.lean`, whose
  `EnumerativeCombinatorics.charMap_indClassFun_mem_schurNatSpan` states that the characteristic of
  a character induced along a homomorphism to `Sₙ` is a combination of Schur functions with natural
  number coefficients.
-/

public section

namespace TauCeti

open Equiv

variable {n : ℕ}

/-- **The Schur coordinates of the characteristic of an induced character are multiplicities**: for
a finite-dimensional complex representation `ρ` of a subgroup `S` of `Sₙ`, the coefficient of `s_μ`
in `ch_n(Ind_S χ_ρ)` is the dimension of the space of intertwining maps from the restriction of the
Specht module `S^μ` to `S` into `ρ`. Not a `simp` lemma:
`TauCeti.stableSchurBasis_repr_stableFrobeniusCharacteristic` rewrites the left side to a character
pairing. -/
theorem stableSchurBasis_repr_stableFrobeniusCharacteristic_indClassFunction_ofCharacter
    {S : Subgroup (Perm (Fin n))} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ S V) (μ : n.Partition) :
    (stableSchurBasis ℂ n).repr (stableFrobeniusCharacteristic n
        (Subgroup.indClassFunction S (ClassFunction.ofCharacter ρ))) μ =
      Module.finrank ℂ
        (Representation.IntertwiningMap ((spechtModuleℂ μ).ρ.comp S.subtype) ρ) := by
  classical
  have : Invertible (Nat.card S : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [stableSchurBasis_repr_stableFrobeniusCharacteristic, ClassFunction.characterPairing_symm,
    characterPairing_ind (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit,
    ClassFunction.comap_ofCharacter, ClassFunction.characterPairing_ofCharacter_eq_finrank]

namespace SymmetricFunction

/-- A symmetric function over `ℤ` is Schur positive if its image over `ℂ` is homogeneous with
natural Schur coordinates. -/
private theorem schurBasis_repr_nonneg_of_map_eq_of {F : SymmetricFunction ℤ}
    {y : stableSymmetricSubmodule ℂ n} (hF : map (Int.castRingHom ℂ) F = DirectSum.of _ n y)
    (hy : ∀ μ, ∃ m : ℕ, (stableSchurBasis ℂ n).repr y μ = m) (κ : Σ n : ℕ, n.Partition) :
    0 ≤ (schurBasis ℤ).repr F κ := by
  obtain ⟨k, μ⟩ := κ
  have h : ((schurBasis ℤ).repr F ⟨k, μ⟩ : ℂ) =
      (stableSchurBasis ℂ k).repr (map (Int.castRingHom ℂ) F k) μ := by simp
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((schurBasis ℤ).repr F ⟨k, μ⟩ : ℂ) = m := by
    rw [h, hF]
    obtain rfl | hk := eq_or_ne n k
    · simpa only [DirectSum.of_eq_same] using hy μ
    · exact ⟨0, by simp [DirectSum.of_eq_of_ne _ _ _ hk.symm]⟩
  have hm' : (schurBasis ℤ).repr F ⟨k, μ⟩ = m := by exact_mod_cast hm
  exact hm' ▸ Int.natCast_nonneg m

/-- **Symmetric functions of characters are Schur positive**: if the image over `ℂ` of a symmetric
function `F` with integer coefficients is the Frobenius characteristic of the character of a
finite-dimensional representation of `Sₙ`, then the Schur coordinates of `F` are nonnegative. -/
theorem schurBasis_repr_nonneg_of_map_eq_ofCharacter {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ (Perm (Fin n)) V} {F : SymmetricFunction ℤ}
    (hF : map (Int.castRingHom ℂ) F =
      DirectSum.of _ n (stableFrobeniusCharacteristic n (ClassFunction.ofCharacter ρ)))
    (κ : Σ n : ℕ, n.Partition) :
    0 ≤ (schurBasis ℤ).repr F κ :=
  schurBasis_repr_nonneg_of_map_eq_of hF
    (fun μ => ⟨_, stableSchurBasis_repr_stableFrobeniusCharacteristic_ofCharacter ρ μ⟩) κ

/-- **Symmetric functions of induced characters are Schur positive**: if the image over `ℂ` of a
symmetric function `F` with integer coefficients is the Frobenius characteristic of the class
function induced from the character of a finite-dimensional representation of a subgroup of `Sₙ`,
then the Schur coordinates of `F` are nonnegative. -/
theorem schurBasis_repr_nonneg_of_map_eq_indClassFunction_ofCharacter
    {S : Subgroup (Perm (Fin n))} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ S V} {F : SymmetricFunction ℤ}
    (hF : map (Int.castRingHom ℂ) F =
      DirectSum.of _ n (stableFrobeniusCharacteristic n
        (Subgroup.indClassFunction S (ClassFunction.ofCharacter ρ))))
    (κ : Σ n : ℕ, n.Partition) :
    0 ≤ (schurBasis ℤ).repr F κ :=
  schurBasis_repr_nonneg_of_map_eq_of hF (fun μ => ⟨_,
    stableSchurBasis_repr_stableFrobeniusCharacteristic_indClassFunction_ofCharacter ρ μ⟩) κ

end SymmetricFunction

end TauCeti
