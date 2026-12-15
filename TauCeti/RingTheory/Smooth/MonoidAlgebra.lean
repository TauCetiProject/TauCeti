/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import TauCeti.Algebra.MonoidAlgebra.MixedPolynomial

/-!
# Smoothness of mixed polynomial and Laurent monoid algebras

For types `α` and `β`, the monoid algebra `R[(α →₀ ℕ) × (β →₀ ℤ)]` is the mixed polynomial and
Laurent-polynomial algebra `R[x_a, y_b^{±1}]`. Inverting the product `∏ b, y_b` in the polynomial
algebra `R[x_a, y_b]` identifies `R[(α →₀ ℕ) × (β →₀ ℤ)]` as the localization away from that
monomial when `β` is finite. Consequently:

* the coordinate map `MvPolynomial (α ⊕ β) R →+* R[(α →₀ ℕ) × (β →₀ ℤ)]` is étale whenever `β` is
  finite (`TauCeti.AddMonoidAlgebra.etale_mvPolynomialToProdInt`);
* `R[(α →₀ ℕ) × (β →₀ ℤ)]` is standard smooth of relative dimension `Nat.card α + Nat.card β`
  over `R` whenever `α` and `β` are finite
  (`TauCeti.AddMonoidAlgebra.isStandardSmoothOfRelativeDimension_prod_nat_int`).

These are the algebraic coordinates of the affine chart of a regular toric cone.

## Main declarations

* `TauCeti.AddMonoidAlgebra.etale_mvPolynomialToProdInt`: the coordinate map is étale when `β` is
  finite.
* `TauCeti.AddMonoidAlgebra.isStandardSmoothOfRelativeDimension_prod_nat_int`:
  `R[(α →₀ ℕ) × (β →₀ ℤ)]` is standard smooth of relative dimension `Nat.card α + Nat.card β` over
  `R` when `α` and `β` are finite.
-/

public section

namespace TauCeti

open _root_.AddMonoidAlgebra

open scoped BigOperators

section Smooth

variable (α β R : Type*) [CommRing R]

/-- When `β` is finite, `mvPolynomialToProdInt` is an étale ring homomorphism. -/
theorem AddMonoidAlgebra.etale_mvPolynomialToProdInt [Finite β] :
    (AddMonoidAlgebra.mvPolynomialToProdInt α β R).toRingHom.Etale := by
  have := Fintype.ofFinite β
  let := (mapDomainRingHom R (AddMonoidAlgebra.prodNatToInt α β)).toAlgebra
  have := AddMonoidAlgebra.isLocalization_away_mapDomainRingHom_prodNatToInt α β R
  have hloc : (mapDomainRingHom R (AddMonoidAlgebra.prodNatToInt α β)).Etale :=
    Algebra.Etale.of_isLocalizationAway (single (0, ∑ b : β, Finsupp.single b 1) (1 : R))
  have he : (domCongr R R (Finsupp.sumFinsuppAddEquivProdFinsupp (α := α) (β := β) (M := ℕ)) :
      MvPolynomial (α ⊕ β) R →+* _root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℕ))).Etale :=
    RingHom.Etale.of_bijective (domCongr R R _).bijective
  rw [AddMonoidAlgebra.mvPolynomialToProdInt_eq_comp]
  exact RingHom.Etale.stableUnderComposition _ _ he hloc

/-- When `α` and `β` are finite, `R[(α →₀ ℕ) × (β →₀ ℤ)]` is standard smooth of relative dimension
`Nat.card α + Nat.card β` over `R`. -/
theorem AddMonoidAlgebra.isStandardSmoothOfRelativeDimension_prod_nat_int [Finite α] [Finite β] :
    Algebra.IsStandardSmoothOfRelativeDimension (Nat.card α + Nat.card β) R
      (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℤ))) := by
  have := Fintype.ofFinite β
  let e : MvPolynomial (α ⊕ β) R ≃ₐ[R] _root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℕ)) :=
    domCongr R R Finsupp.sumFinsuppAddEquivProdFinsupp
  have : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card α + Nat.card β) R
      (MvPolynomial (α ⊕ β) R) := by
    rw [← Nat.card_sum]
    exact Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R (α ⊕ β)
  have : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card α + Nat.card β) R
      (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℕ))) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := Nat.card α + Nat.card β) e
  let := (mapDomainRingHom R (AddMonoidAlgebra.prodNatToInt α β)).toAlgebra
  have := AddMonoidAlgebra.isLocalization_away_mapDomainRingHom_prodNatToInt α β R
  have : Algebra.IsStandardSmoothOfRelativeDimension 0
      (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℕ)))
      (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℤ))) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away
      (single (0, ∑ b : β, Finsupp.single b 1) (1 : R))
  have : IsScalarTower R (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℕ)))
      (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℤ))) :=
    .of_algebraMap_eq' (RingHom.ext fun r ↦ by
      rw [RingHom.comp_apply, RingHom.algebraMap_toAlgebra]
      exact ((mapDomainAlgHom R R (AddMonoidAlgebra.prodNatToInt α β)).commutes r).symm)
  simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans (n := Nat.card α + Nat.card β)
    (m := 0) R (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℕ)))
    (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℤ)))

end Smooth

end TauCeti
