/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RepresentationTheory.Langlands.LGroup.Unipotent.Padic
public import TauCeti.RepresentationTheory.Langlands.LHom.Admissible
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Arithmetic

/-!
# `p`-adic L-homomorphisms that are not admissible

L-homomorphisms over a profinite group with complex coefficients are admissible, by
`TauCeti.Langlands.LHom.isAdmissible_of_compactSpace`. This file shows that the statement is false
for `p`-adic coefficients. Let the absolute Galois group of a field `K` act trivially on `GL₂`, let
`χ` be the `p`-adic cyclotomic character of `K`, and let `E` be a topological field over `ℚ_p`, for
example `ℚ_p` itself or an algebraic closure of it. Then
`(g, w) ↦ (!![1, log χ(w); 0, 1], w)` is the point homomorphism of an L-homomorphism with
coefficients in `E`, which is admissible only if all values of `χ` have finite order. This is not
the case for a number field `K`, nor for `K = ℚ_p`.

## Main results

* `TauCeti.Langlands.LHom.exists_isAdmissible_iff_padic`: the L-homomorphism of `log χ`, and the
  criterion for its admissibility.
* `TauCeti.Langlands.LHom.exists_not_isAdmissible_padic`: if `K` is a number field, it is not
  admissible.
* `TauCeti.Langlands.LHom.exists_not_isAdmissible_ratPadic`: if `K = ℚ_p`, it is not admissible.

## References

* A. Borel, *Automorphic L-functions*, §§8 and 15.1.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

universe u

variable (p : ℕ) [Fact p.Prime] {E : Type u} [Field E] [CharZero E] [TopologicalSpace E]
  [IsTopologicalSemiring E] [Algebra ℚ_[p] E] [ContinuousSMul ℚ_[p] E]
  {A : _root_.CommHopfAlgCat.{u} E}

section Field

variable {K : Type*} [Field K] (σ : Field.absoluteGaloisGroup K →* Aut A)
  {τ : Field.absoluteGaloisGroup K →* Aut (GeneralLinear.coordinateHopfAlgebra E 2)}
  [Finite τ.range] (hτ : τ = 1)

include hτ

/-- **The L-homomorphism of the logarithm of the cyclotomic character.** Let the absolute Galois
group of `K` act trivially on `GL₂`, let `χ` be the `p`-adic cyclotomic character of `K`, and let
`E` be a topological field over `ℚ_p`. For every source there is an L-homomorphism to the L-group of
`GL₂` with coefficients in `E` and crossed cocycle `w ↦ !![1, log χ(w); 0, 1]`. It is admissible
exactly when all values of `χ` have finite order. -/
theorem exists_isAdmissible_iff_padic :
    ∃ φ : LHom σ τ,
      (∀ w, GeneralLinear.pointsMulEquiv 2 (φ.cocycle w) = transvectionUnit (zero_ne_one' (Fin 2))
        (algebraMap ℚ_[p] E (padicUnitLog p (localCyclotomicCharacter p K w)))) ∧
      (φ.IsAdmissible ↔ ∀ w, IsOfFinOrder (localCyclotomicCharacter p K w)) := by
  obtain ⟨a, ha, hv, hs⟩ := LGroup.exists_continuous_isSemisimple_iff_padic p (E := E) hτ
  exact ⟨ofCocycle σ a ha, by simpa only [ofCocycle_cocycle] using hv, by
    simp only [isAdmissible_iff, pointHom_inr, ofCocycle_cocycle, hs]⟩

/-- **L-homomorphisms over the Galois group of a number field with `p`-adic coefficients need not be
admissible.** Let the absolute Galois group of a number field `K` act trivially on `GL₂`, and let
`E` be a topological field over `ℚ_p`. For every source there is an L-homomorphism to the L-group of
`GL₂` with coefficients in `E` and crossed cocycle `w ↦ !![1, log χ(w); 0, 1]`, for the `p`-adic
cyclotomic character `χ`, and it is not admissible. -/
theorem exists_not_isAdmissible_padic [NumberField K] :
    ∃ φ : LHom σ τ, ¬ φ.IsAdmissible ∧
      ∀ w, GeneralLinear.pointsMulEquiv 2 (φ.cocycle w) = transvectionUnit (zero_ne_one' (Fin 2))
        (algebraMap ℚ_[p] E (padicUnitLog p (localCyclotomicCharacter p K w))) := by
  obtain ⟨φ, hv, ha⟩ := exists_isAdmissible_iff_padic p σ hτ
  obtain ⟨w, hw⟩ := exists_forall_localCyclotomicCharacter_zpow_ne_one p K
  refine ⟨φ, fun h ↦ ?_, hv⟩
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_zpow_eq_one.1 (ha.1 h w)
  exact hw n hn h1

end Field

/-- **L-homomorphisms over the Galois group of `ℚ_p` with `p`-adic coefficients need not be
admissible.** Let the absolute Galois group of `ℚ_p` act trivially on `GL₂`, and let `E` be a
topological field over `ℚ_p`. For every source there is an L-homomorphism to the L-group of `GL₂`
with coefficients in `E` and crossed cocycle `w ↦ !![1, log χ(w); 0, 1]`, for the `p`-adic
cyclotomic character `χ`, and it is not admissible. -/
theorem exists_not_isAdmissible_ratPadic (σ : Field.absoluteGaloisGroup ℚ_[p] →* Aut A)
    {τ : Field.absoluteGaloisGroup ℚ_[p] →* Aut (GeneralLinear.coordinateHopfAlgebra E 2)}
    [Finite τ.range] (hτ : τ = 1) :
    ∃ φ : LHom σ τ, ¬ φ.IsAdmissible ∧
      ∀ w, GeneralLinear.pointsMulEquiv 2 (φ.cocycle w) = transvectionUnit (zero_ne_one' (Fin 2))
        (algebraMap ℚ_[p] E (padicUnitLog p (localCyclotomicCharacter p ℚ_[p] w))) := by
  obtain ⟨φ, hv, ha⟩ := exists_isAdmissible_iff_padic p σ hτ
  obtain ⟨w, hw⟩ := surjective_localCyclotomicCharacter_ratPadic p (arithmeticGenerator p)
  exact ⟨φ, fun h ↦ padicUnitLog_arithmeticGenerator_ne_zero p <|
    padicUnitLog_eq_zero_iff.2 (hw ▸ ha.1 h w), hv⟩

end TauCeti.Langlands.LHom
