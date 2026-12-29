/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.LinearCharacter
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import TauCeti.RepresentationTheory.Induction.BaseChange
import TauCeti.RepresentationTheory.LinearCharacter.BaseChange
import TauCeti.RepresentationTheory.LinearCharacter.Descent

/-!
# Cyclotomic realization of induced linear characters

Let `S` be a finite-index subgroup of a group `G` and `L / K` an extension of fields. If `K`
contains a primitive `n`-th root of unity for `n ≠ 0`, a linear character of `S` over `L` whose
values are `n`-th roots of unity descends to `K`. Inducing the descended line and extending
scalars recovers the original induced representation.

The isomorphism comes from commuting scalar extension with induction and with the construction
of the line. It works in every characteristic, even when the characteristic divides the index,
as for a point stabilizer in `S₃` in characteristic three.

For finite `G`, take `K = ℚ(ζ_e)` with `e` the exponent of `G` and `L = ℂ`. This realizes
the monomial representations used in Brauer's field-of-definition theorem. The statements here
do not assert that all representations are monomial.

## References

* J.-P. Serre, *Linear Representations of Finite Groups* (1977), Section 12.3.
-/

public section

open CategoryTheory

universe u v w

namespace TauCeti

section

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable {G : Type v} [Group G] {S : Subgroup G} [S.FiniteIndex]

/-- Changing the coefficients of a linear character and inducing it gives the image of its
induced character. This comparison uses no division by the subgroup order. -/
@[simp]
theorem character_indFDRep_ofLinearCharacter_map (ψ : S →* Kˣ) :
    (indFDRep
      (FDRep.ofLinearCharacter ((Units.map (algebraMap K L : K →* L)).comp ψ))).character =
      algebraMap K L ∘ (indFDRep (FDRep.ofLinearCharacter ψ)).character := by
  rw [← Subgroup.indClassFun_ofFDRep_character, ← Subgroup.indClassFun_ofFDRep_character]
  have hχ :
      (FDRep.ofLinearCharacter ((Units.map (algebraMap K L : K →* L)).comp ψ)).character =
      algebraMap K L ∘ (FDRep.ofLinearCharacter ψ).character := by
    funext g
    simp
  rw [hχ]
  exact Subgroup.indClassFun_comp S (algebraMap K L).toAddMonoidHom _

/-- For `n ≠ 0`, if the values of `χ` are `n`-th roots of unity and `K` contains a primitive
`n`-th root, the induced character is the image of a virtual character over `K`. This is the
coefficient input to the field-of-definition form of Brauer induction. -/
theorem exists_virtualCharacter_indFDRep_of_isPrimitiveRoot
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (χ : S →* Lˣ) (hχ : ∀ s, χ s ^ n = 1) :
    ∃ f ∈ virtualCharacters K G,
      (indFDRep (FDRep.ofLinearCharacter χ)).character = algebraMap K L ∘ f := by
  obtain ⟨ψ, hψ, -⟩ := χ.existsUnique_unitsMap_comp_eq_of_isPrimitiveRoot hζ hχ
  refine ⟨(indFDRep (FDRep.ofLinearCharacter ψ)).character,
    character_mem_virtualCharacters _, ?_⟩
  rw [← hψ, character_indFDRep_ofLinearCharacter_map]

end

section

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
variable {G : Type v} [Group G] {S : Subgroup G} [S.FiniteIndex]

/-- Extending scalars after inducing a linear character from a finite-index subgroup gives
the representation induced from the extended linear character, in every characteristic. -/
theorem nonempty_iso_baseChange_indFDRep_ofLinearCharacter (ψ : S →* Kˣ) :
    Nonempty (FDRep.of (Representation.baseChange L
      (indFDRep (FDRep.ofLinearCharacter ψ)).ρ) ≅
      indFDRep (FDRep.ofLinearCharacter ((Units.map (algebraMap K L : K →* L)).comp ψ))) := by
  rw [FDRep.ofLinearCharacter_def, FDRep.ofLinearCharacter_def]
  obtain ⟨e⟩ := Representation.nonempty_equiv_baseChange_ofLinearCharacter (A := L) ψ
  let V := FDRep.of (Representation.ofLinearCharacter ψ)
  let W := FDRep.of (Representation.ofLinearCharacter
    ((Units.map (algebraMap K L : K →* L)).comp ψ))
  let i : (Representation.baseChange L (indFDRep V).ρ).Equiv (indFDRep W).ρ :=
    ((indFDRepForgetEquiv V).baseChange L).trans
      ((Rep.indBaseChangeEquiv (A := L) (Rep.of V.ρ)).trans
        ((e.ind S.subtype).trans (indFDRepForgetEquiv W).symm))
  exact ⟨i.toFDRepIso⟩

/-- For `n ≠ 0`, if `K` contains a primitive `n`-th root of unity and the values of `χ` are
`n`-th roots, inducing the descended linear character over `K` realizes the induction of `χ`. -/
theorem exists_nonempty_iso_baseChange_indFDRep_of_isPrimitiveRoot
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (χ : S →* Lˣ) (hχ : ∀ s, χ s ^ n = 1) :
    ∃ ψ : S →* Kˣ,
      Nonempty (FDRep.of (Representation.baseChange L
        (indFDRep (FDRep.ofLinearCharacter ψ)).ρ) ≅ indFDRep (FDRep.ofLinearCharacter χ)) := by
  obtain ⟨ψ, hψ, -⟩ := χ.existsUnique_unitsMap_comp_eq_of_isPrimitiveRoot hζ hχ
  rw [← hψ]
  exact ⟨ψ, nonempty_iso_baseChange_indFDRep_ofLinearCharacter ψ⟩

/-- An `n`-th cyclotomic extension `K` of a commutative ring `R` realizes the induction
of any linear character with values in the `n`-th roots of unity, for `n ≠ 0`. -/
theorem exists_nonempty_iso_baseChange_indFDRep_of_isCyclotomicExtension
    (R : Type*) [CommRing R] [Algebra R K] {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} R K]
    (χ : S →* Lˣ) (hχ : ∀ s, χ s ^ n = 1) :
    ∃ ψ : S →* Kˣ,
      Nonempty (FDRep.of (Representation.baseChange L
        (indFDRep (FDRep.ofLinearCharacter ψ)).ρ) ≅ indFDRep (FDRep.ofLinearCharacter χ)) :=
  exists_nonempty_iso_baseChange_indFDRep_of_isPrimitiveRoot
    (IsCyclotomicExtension.zeta_spec n R K) χ hχ

end

end TauCeti
