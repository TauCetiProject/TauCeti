/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.UnitLog
public import TauCeti.RepresentationTheory.Langlands.LHom.Unipotent
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.FiniteExtension
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.GroupTheory.Index.Basic
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Quotient

/-!
# `p`-adic L-homomorphisms that are not admissible

L-homomorphisms over a profinite group with complex coefficients are admissible, by
`TauCeti.Langlands.LHom.isAdmissible_of_compactSpace`. This file shows that the statement is false
for `p`-adic coefficients. Let `E` be a topological field over `ℚ_p`, for example `ℚ_p` itself or an
algebraic closure of it, and let `𝔾ₐ → G` be a closed immersion over `E`, for example the root group
of `GL₂`. Let the absolute Galois group of a field `K` act trivially on `G`, and let `χ` be the
`p`-adic cyclotomic character of `K`. Then `log χ` is a continuous homomorphism from the Galois
group to `E`, and its L-homomorphism `TauCeti.Langlands.LHom.ofUnipotent` is admissible only if `χ`
has finite image. For a number field `K` and for a finite extension `K` of `ℚ_p` the image of `χ` is
open in `ℤ_pˣ`, so it is infinite. For `G = GL₂` the point homomorphism is
`(g, w) ↦ (!![1, log χ(w); 0, 1], w)`, by
`TauCeti.Langlands.LHom.pointsMulEquiv_ofUnipotent_cocycle`.

The criteria hold for every topological group `W` with a continuous homomorphism `χ : W → ℤ_pˣ`.

## Main results

* `TauCeti.Langlands.LHom.isSemisimple_mapConjClass_ofUnipotent_padicUnitLogHom_iff` and
  `TauCeti.Langlands.LHom.isAdmissible_ofUnipotent_padicUnitLogHom_iff`: the classes with semisimple
  image, and the criterion for admissibility, for the L-homomorphism of `log χ`.
* `TauCeti.Langlands.LHom.not_isAdmissible_ofUnipotent_padicUnitLogHom_of_isOpen_range`: it is not
  admissible if `χ` has open image.
* `TauCeti.Langlands.LHom.not_isAdmissible_ofUnipotent_localCyclotomicCharacter_of_numberField` and
  `TauCeti.Langlands.LHom.not_isAdmissible_ofUnipotent_localCyclotomicCharacter_of_padicField`: it
  is not admissible for the cyclotomic character of a number field or a finite extension of `ℚ_p`.

## References

* A. Borel, *Automorphic L-functions*, §8.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

universe u

variable {p : ℕ} [Fact p.Prime] {E : Type u} [Field E] [TopologicalSpace E]
  [IsTopologicalSemiring E] [Algebra ℚ_[p] E] [ContinuousSMul ℚ_[p] E]
  {A B : _root_.CommHopfAlgCat.{u} E} {φ : B ⟶ AdditiveGroup.coordinateHopfAlgebra E}

section Character

variable {W : Type*} [Group W] [TopologicalSpace W] (σ : W →* Aut A) {τ : W →* Aut B}
  [Finite τ.range] (hτ : τ = 1) (hφ : Function.Surjective φ.hom) (χ : W →ₜ* ℤ_[p]ˣ)

include hφ

/-- **The L-homomorphism of the logarithm of a `p`-adic character.** Let `χ` be a continuous
homomorphism from `W` to `ℤ_pˣ`. The L-homomorphism of `ν = log χ` and a closed immersion `𝔾ₐ → G`
maps a class over `w` to a semisimple class exactly when `χ(w)` has finite order. -/
theorem isSemisimple_mapConjClass_ofUnipotent_padicUnitLogHom_iff (c : LGroup.ConjClass σ E) :
    ((ofUnipotent σ hτ φ ((padicUnitLogHom p E).comp χ)).mapConjClass c).IsSemisimple ↔
      IsOfFinOrder (χ c.right) := by
  rw [isSemisimple_mapConjClass_ofUnipotent_iff σ hτ hφ, ContinuousMonoidHom.comp_toFun,
    padicUnitLogHom_eq_one_iff]

/-- The L-homomorphism of `ν = log χ` and a closed immersion `𝔾ₐ → G` is admissible exactly when `χ`
has finite image. -/
theorem isAdmissible_ofUnipotent_padicUnitLogHom_iff [CharZero E] :
    (ofUnipotent σ hτ φ ((padicUnitLogHom p E).comp χ)).IsAdmissible ↔ (Set.range χ).Finite := by
  simp_rw [isAdmissible_ofUnipotent_iff σ hτ hφ, ContinuousMonoidHom.comp_toFun,
    padicUnitLogHom_eq_one_iff]
  refine ⟨fun h ↦ (Set.finite_coe_iff.1 (finite_torsion_padicIntUnits p)).subset
    (Set.range_subset_iff.2 h), fun h w ↦ ?_⟩
  have : Finite (χ : W →* ℤ_[p]ˣ).range := h.to_subtype
  exact (χ : W →* ℤ_[p]ˣ).range.subtype.isOfFinOrder
    (isOfFinOrder_of_finite ((χ : W →* ℤ_[p]ˣ).rangeRestrict w))

/-- If `χ` has open image, the L-homomorphism of `ν = log χ` and a closed immersion `𝔾ₐ → G` is not
admissible. -/
theorem not_isAdmissible_ofUnipotent_padicUnitLogHom_of_isOpen_range [CharZero E]
    (hχ : IsOpen (Set.range χ)) :
    ¬ (ofUnipotent σ hτ φ ((padicUnitLogHom p E).comp χ)).IsAdmissible := by
  rw [isAdmissible_ofUnipotent_padicUnitLogHom_iff σ hτ hφ]
  -- An open subgroup of the compact infinite group `ℤ_pˣ` is infinite.
  have := (χ : W →* ℤ_[p]ˣ).range.quotient_finite_of_isOpen
    (by rwa [MonoidHom.coe_range])
  have := Subgroup.finiteIndex_of_finite_quotient (H := (χ : W →* ℤ_[p]ˣ).range)
  exact Set.infinite_coe_iff.1 (Subgroup.infinite_of_finiteIndex (χ : W →* ℤ_[p]ˣ).range)

end Character

variable [CharZero E] {K : Type*} [Field K] (σ : Field.absoluteGaloisGroup K →* Aut A)
  {τ : Field.absoluteGaloisGroup K →* Aut B} [Finite τ.range] (hτ : τ = 1)
  (hφ : Function.Surjective φ.hom)

include hφ

/-- **L-homomorphisms over the Galois group of a number field with `p`-adic coefficients need not be
admissible.** Let `χ` be the `p`-adic cyclotomic character of a number field `K`, and let `E` be a
topological field over `ℚ_p`. The L-homomorphism of `ν = log χ` and a closed immersion `𝔾ₐ → G` over
`E` is not admissible. -/
theorem not_isAdmissible_ofUnipotent_localCyclotomicCharacter_of_numberField [NumberField K] :
    ¬ (ofUnipotent σ hτ φ ((padicUnitLogHom p E).comp
      (continuousLocalCyclotomicCharacter p K))).IsAdmissible :=
  not_isAdmissible_ofUnipotent_padicUnitLogHom_of_isOpen_range σ hτ hφ _ <| by
    rw [funext (continuousLocalCyclotomicCharacter_apply p K), ← MonoidHom.coe_range]
    exact isOpen_range_localCyclotomicCharacter_of_numberField p K

/-- **L-homomorphisms over the Galois group of a `p`-adic field with `p`-adic coefficients need not
be admissible.** Let `χ` be the `p`-adic cyclotomic character of a finite extension `K` of `ℚ_p`,
and let `E` be a topological field over `ℚ_p`. The L-homomorphism of `ν = log χ` and a closed
immersion `𝔾ₐ → G` over `E` is not admissible. -/
theorem not_isAdmissible_ofUnipotent_localCyclotomicCharacter_of_padicField
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    ¬ (ofUnipotent σ hτ φ ((padicUnitLogHom p E).comp
      (continuousLocalCyclotomicCharacter p K))).IsAdmissible :=
  not_isAdmissible_ofUnipotent_padicUnitLogHom_of_isOpen_range σ hτ hφ _ <| by
    rw [funext (continuousLocalCyclotomicCharacter_apply p K), ← MonoidHom.coe_range]
    exact isOpen_range_localCyclotomicCharacter p K

end TauCeti.Langlands.LHom
