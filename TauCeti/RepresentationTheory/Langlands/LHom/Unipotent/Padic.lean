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
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Arithmetic

/-!
# `p`-adic L-homomorphisms that are not admissible

L-homomorphisms over a profinite group with complex coefficients are admissible, by
`TauCeti.Langlands.LHom.isAdmissible_of_compactSpace`. This file shows that the statement is false
for `p`-adic coefficients. Let `E` be a topological field over `ℚ_p`, for example `ℚ_p` itself or an
algebraic closure of it, and let `𝔾ₐ → G` be a closed immersion over `E`, for example the root group
of `GL₂`. Let the absolute Galois group of a field `K` act trivially on `G`, and let `χ` be the
`p`-adic cyclotomic character of `K`. Then `log χ` is a continuous homomorphism from the Galois
group to `E`, and its L-homomorphism `TauCeti.Langlands.LHom.ofUnipotent` is admissible only if all
values of `χ` have finite order. This is not the case for a number field `K`, nor for `K = ℚ_p`. For
`G = GL₂` the point homomorphism is `(g, w) ↦ (!![1, log χ(w); 0, 1], w)`, by
`TauCeti.Langlands.LHom.pointsMulEquiv_ofUnipotent_cocycle`.

The criteria hold for every topological group `W` with a continuous homomorphism `χ : W → ℤ_pˣ`.

## Main results

* `TauCeti.Langlands.LHom.isSemisimple_mapConjClass_ofUnipotent_padicUnitLog_iff` and
  `TauCeti.Langlands.LHom.isAdmissible_ofUnipotent_padicUnitLog_iff`: the classes with semisimple
  image, and the criterion for admissibility, for the L-homomorphism of `log χ`.
* `TauCeti.Langlands.LHom.not_isAdmissible_ofUnipotent_localCyclotomicCharacter`: for the cyclotomic
  character of a number field, it is not admissible.
* `TauCeti.Langlands.LHom.not_isAdmissible_ofUnipotent_localCyclotomicCharacter_ratPadic`: for the
  cyclotomic character of `ℚ_p`, it is not admissible.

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
theorem isSemisimple_mapConjClass_ofUnipotent_padicUnitLog_iff (c : LGroup.ConjClass σ E) :
    ((ofUnipotent σ hτ φ ((padicUnitLogHomBaseChange p E).comp χ)).mapConjClass c).IsSemisimple ↔
      IsOfFinOrder (χ c.right) := by
  rw [isSemisimple_mapConjClass_ofUnipotent_iff σ hτ hφ, ContinuousMonoidHom.comp_toFun,
    padicUnitLogHomBaseChange_eq_one_iff]

/-- The L-homomorphism of `ν = log χ` and a closed immersion `𝔾ₐ → G` is admissible exactly when all
values of `χ` have finite order. -/
theorem isAdmissible_ofUnipotent_padicUnitLog_iff [CharZero E] :
    (ofUnipotent σ hτ φ ((padicUnitLogHomBaseChange p E).comp χ)).IsAdmissible ↔
      ∀ w, IsOfFinOrder (χ w) := by
  simp_rw [isAdmissible_ofUnipotent_iff σ hτ hφ, ContinuousMonoidHom.comp_toFun,
    padicUnitLogHomBaseChange_eq_one_iff]

end Character

variable [CharZero E]

/-- **L-homomorphisms over the Galois group of a number field with `p`-adic coefficients need not be
admissible.** Let `χ` be the `p`-adic cyclotomic character of a number field `K`, and let `E` be a
topological field over `ℚ_p`. The L-homomorphism of `ν = log χ` and a closed immersion `𝔾ₐ → G` over
`E` is not admissible. -/
theorem not_isAdmissible_ofUnipotent_localCyclotomicCharacter {K : Type*} [Field K] [NumberField K]
    (σ : Field.absoluteGaloisGroup K →* Aut A) {τ : Field.absoluteGaloisGroup K →* Aut B}
    [Finite τ.range] (hτ : τ = 1) (hφ : Function.Surjective φ.hom) :
    ¬ (ofUnipotent σ hτ φ ((padicUnitLogHomBaseChange p E).comp
      (continuousLocalCyclotomicCharacter p K))).IsAdmissible := by
  rw [isAdmissible_ofUnipotent_padicUnitLog_iff σ hτ hφ]
  intro h
  obtain ⟨w, hw⟩ := exists_forall_localCyclotomicCharacter_zpow_ne_one p K
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_zpow_eq_one.1 (h w)
  exact hw n hn (by rwa [continuousLocalCyclotomicCharacter_apply] at h1)

/-- **L-homomorphisms over the Galois group of `ℚ_p` with `p`-adic coefficients need not be
admissible.** Let `χ` be the `p`-adic cyclotomic character of `ℚ_p`, and let `E` be a topological
field over `ℚ_p`. The L-homomorphism of `ν = log χ` and a closed immersion `𝔾ₐ → G` over `E` is not
admissible. -/
theorem not_isAdmissible_ofUnipotent_localCyclotomicCharacter_ratPadic
    (σ : Field.absoluteGaloisGroup ℚ_[p] →* Aut A) {τ : Field.absoluteGaloisGroup ℚ_[p] →* Aut B}
    [Finite τ.range] (hτ : τ = 1) (hφ : Function.Surjective φ.hom) :
    ¬ (ofUnipotent σ hτ φ ((padicUnitLogHomBaseChange p E).comp
      (continuousLocalCyclotomicCharacter p ℚ_[p]))).IsAdmissible := by
  rw [isAdmissible_ofUnipotent_padicUnitLog_iff σ hτ hφ]
  intro h
  obtain ⟨w, hw⟩ := surjective_localCyclotomicCharacter_ratPadic p (arithmeticGenerator p)
  refine padicUnitLog_arithmeticGenerator_ne_zero p (padicUnitLog_eq_zero_iff.2 ?_)
  rw [← hw, ← continuousLocalCyclotomicCharacter_apply]
  exact h w

end TauCeti.Langlands.LHom
