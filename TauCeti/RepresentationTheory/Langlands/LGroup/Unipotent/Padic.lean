/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RepresentationTheory.Langlands.LGroup.Unipotent
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Arithmetic

/-!
# A `p`-adic crossed cocycle with a value that is not semisimple

Continuous crossed cocycles of a profinite group with values in a complex dual group have semisimple
values in the L-group, by `TauCeti.CrossedCocycle.isSemisimple_lGroup_mk`. This file shows that the
statement is false over `ℚ_p`, for the absolute Galois group of `ℚ_p` and its trivial action on
`GL₂`. The logarithm of the cyclotomic character, up to a constant factor, is a nonzero continuous
homomorphism `ν` from the Galois group to `ℚ_p`, and the crossed cocycle is
`w ↦ !![1, ν w; 0, 1]`.

## Main results

* `TauCeti.Langlands.LGroup.exists_continuous_not_isSemisimple_padic`: a continuous crossed cocycle
  of the absolute Galois group of `ℚ_p` with values in `GL₂(ℚ_p)` that has a value which is not
  semisimple in the L-group.

## References

* A. Borel, *Automorphic L-functions*, §8.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra

namespace TauCeti.Langlands.LGroup

/-- **Continuous crossed cocycles of a profinite group with `p`-adic coefficients need not have
semisimple values.** Let the absolute Galois group of `ℚ_p` act trivially on `GL₂`. There is a
continuous crossed cocycle `a` with values in `GL₂(ℚ_p)` such that `(a(w), w)` is not semisimple in
the L-group for some `w`. -/
theorem exists_continuous_not_isSemisimple_padic (p : ℕ) [Fact p.Prime]
    {σ : Field.absoluteGaloisGroup ℚ_[p] →* Aut (GeneralLinear.coordinateHopfAlgebra ℚ_[p] 2)}
    [Finite σ.range] (hσ : σ = 1) :
    ∃ a : CrossedCocycle (pointsAction σ ℚ_[p]), Continuous a ∧
      ∃ w, ¬ IsSemisimple (⟨a w, w⟩ : LGroup σ ℚ_[p]) := by
  let χ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Multiplicative ℤ_[p] :=
    (arithmeticAngularCoordinate p).comp (continuousLocalCyclotomicCharacter p ℚ_[p])
  let ν : Field.absoluteGaloisGroup ℚ_[p] →* Multiplicative ℚ_[p] :=
    (AddMonoidHom.toMultiplicative (algebraMap ℤ_[p] ℚ_[p]).toAddMonoidHom).comp χ
  have hν : Continuous ν :=
    (continuous_ofAdd.comp ((continuous_algebraMap ℤ_[p] ℚ_[p]).comp
      (continuous_toAdd.comp χ.continuous))).congr fun w ↦ by simp [ν]
  obtain ⟨w, hw⟩ := surjective_localCyclotomicCharacter_ratPadic p (arithmeticGenerator p)
  refine ⟨unipotentCocycle hσ (GeneralLinear.rootSubgroupCoordinateMap (zero_ne_one' (Fin 2))) ν,
    continuous_unipotentCocycle hσ _ hν, w, ?_⟩
  rw [isSemisimple_unipotentCocycle_iff hσ (GeneralLinear.rootSubgroupCoordinateMap_surjective _)]
  simp [ν, χ, hw]

end TauCeti.Langlands.LGroup
