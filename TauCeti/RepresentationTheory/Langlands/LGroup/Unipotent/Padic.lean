/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.UnitLog
public import TauCeti.RepresentationTheory.Langlands.LGroup.Unipotent
import TauCeti.Topology.Algebra.ContinuousMonoidHom.TypeTags

/-!
# A `p`-adic crossed cocycle with a value that is not semisimple

Continuous crossed cocycles of a profinite group with values in a complex dual group have semisimple
values in the L-group, by `TauCeti.CrossedCocycle.isSemisimple_lGroup_mk`. This file shows that the
statement is false for `p`-adic coefficients. Let `K` be a field with `p`-adic cyclotomic character
`χ`, and let the absolute Galois group of `K` act trivially on `GL₂`. Then `log χ` is a continuous
homomorphism from the Galois group to `ℚ_p`, and for every topological field `E` over `ℚ_p` it gives
the crossed cocycle `w ↦ !![1, log χ(w); 0, 1]` with values in `GL₂(E)`. Its value at `w` is
semisimple only if `χ(w)` has finite order. The character `χ` has values of infinite order for
example if `K` is a number field (`TauCeti.exists_forall_localCyclotomicCharacter_zpow_ne_one`) or
`K = ℚ_p` (`TauCeti.surjective_localCyclotomicCharacter_ratPadic`).

## Main results

* `TauCeti.Langlands.LGroup.exists_continuous_isSemisimple_iff_padic`: the crossed cocycle of
  `log χ`, and the elements at which its value is semisimple in the L-group.

## References

* A. Borel, *Automorphic L-functions*, §8.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra

namespace TauCeti.Langlands.LGroup

universe u

/-- **Continuous crossed cocycles of a profinite group with `p`-adic coefficients need not have
semisimple values.** Let `χ` be the `p`-adic cyclotomic character of a field `K`, and let `E` be a
topological field over `ℚ_p`. Let the absolute Galois group of `K` act trivially on `GL₂`. Then
`w ↦ !![1, log χ(w); 0, 1]` is a continuous crossed cocycle `a` with values in `GL₂(E)`, and
`(a(w), w)` is semisimple in the L-group exactly when `χ(w)` has finite order. -/
theorem exists_continuous_isSemisimple_iff_padic (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    {E : Type u} [Field E] [TopologicalSpace E] [IsTopologicalSemiring E] [Algebra ℚ_[p] E]
    [ContinuousSMul ℚ_[p] E]
    {σ : Field.absoluteGaloisGroup K →* Aut (GeneralLinear.coordinateHopfAlgebra E 2)}
    [Finite σ.range] (hσ : σ = 1) :
    ∃ a : CrossedCocycle (pointsAction σ E), Continuous a ∧
      (∀ w, GeneralLinear.pointsMulEquiv 2 (a w) = transvectionUnit (zero_ne_one' (Fin 2))
        (algebraMap ℚ_[p] E (padicUnitLog p (localCyclotomicCharacter p K w)))) ∧
      ∀ w, IsSemisimple (⟨a w, w⟩ : LGroup σ E) ↔
        IsOfFinOrder (localCyclotomicCharacter p K w) := by
  let ν : Field.absoluteGaloisGroup K →ₜ* Multiplicative E :=
    (algebraMapCLM ℚ_[p] E).toContinuousAddMonoidHom.toMultiplicative.comp <|
      (padicUnitLogHom p).comp (continuousLocalCyclotomicCharacter p K)
  have hν w : ν w = .ofAdd
      (algebraMap ℚ_[p] E (padicUnitLog p (localCyclotomicCharacter p K w))) := by simp [ν]
  refine ⟨unipotentCocycle hσ (GeneralLinear.rootSubgroupCoordinateMap (zero_ne_one' (Fin 2))) ν,
    continuous_unipotentCocycle hσ _ ν.continuous, fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [pointsMulEquiv_unipotentCocycle, MonoidHom.coe_ofClass, hν, toAdd_ofAdd]
  · rw [isSemisimple_unipotentCocycle_iff hσ (GeneralLinear.rootSubgroupCoordinateMap_surjective _),
      MonoidHom.coe_ofClass, hν, ofAdd_eq_one, map_eq_zero, padicUnitLog_eq_zero_iff]

end TauCeti.Langlands.LGroup
