/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.RingTheory.AdicCompletion.AlgHom

import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap

/-!
# Completed local rings along maps that are bijective modulo the powers of an ideal

Let `A → B` be a ring map that is bijective modulo every power of an ideal `I` of `A`:
`A ⧸ Iⁿ ≅ B ⧸ Iⁿ B` for all `n`. At a prime `Q` of `B` lying over a prime `p ⊇ I`, the
local rings `A_p` and `B_Q` then agree modulo every power of their maximal ideals
(`Ideal.quotientMap_maximalIdeal_pow_localization_bijective`), so their completions are
isomorphic (`AdicCompletion.atPrimeEquivOfQuotientMapBijective`). No flatness or Noetherian
hypothesis is needed.

The main example is the base change `A ⊗[R] R̂` of an `R`-algebra `A` to the `J`-adic completion
`R̂` of `R` along a finitely generated ideal `J`: since `R ⧸ Jⁿ ≅ R̂ ⧸ Jⁿ R̂`, also
`A ⧸ Jⁿ A ≅ (A ⊗[R] R̂) ⧸ Jⁿ (A ⊗[R] R̂)`
(`AdicCompletion.quotientMap_tensorProduct_pow_bijective`), and the completed local rings of
`A` and of `A ⊗[R] R̂` at corresponding primes above `J` are isomorphic
(`AdicCompletion.atPrimeTensorProductEquiv`).

For a model `A` of a curve over a discrete valuation ring `R`, with `J` the maximal ideal of `R`,
these are the completed local rings at the points of the special fibre. Lipman's criterion for
resolving a two-dimensional scheme by normalized blowups asks these completions to be normal;
over a possibly non-excellent `R` the comparison with `A ⊗[R] R̂`, a ring over the complete, hence
excellent, ring `R̂`, is how this is checked (Stacks, Lemma 55.8.2).

## Main definitions and results

* `AdicCompletion.atPrimeEquivOfQuotientMapBijective`: if `A → B` is bijective modulo every power
  of `I`, the completions of `A_p` and `B_Q` are isomorphic, for a prime `Q` over `p ⊇ I`.
* `AdicCompletion.quotientMap_tensorProduct_pow_bijective`: `A → A ⊗[R] R̂` is bijective modulo
  every power of `J A`, for `J` finitely generated.
* `AdicCompletion.atPrimeTensorProductEquiv`: the completions of `A_p` and `(A ⊗[R] R̂)_Q` are
  isomorphic, for a prime `Q` of `A ⊗[R] R̂` over a prime `p ⊇ J A`.

## References

* [Stacks Project, Lemma 55.8.2](https://stacks.math.columbia.edu/tag/0C2T), comparing a normal
  model over a discrete valuation ring with its base change to the completion.
* [Stacks Project, Theorem 54.14.5](https://stacks.math.columbia.edu/tag/0BGP), Lipman's criterion
  for resolution by normalized blowups.
-/

public section

open IsLocalRing TensorProduct

namespace AdicCompletion

section QuotientMap

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {I : Ideal A}
  (hI : ∀ n, Function.Bijective
    (Ideal.quotientMap ((I ^ n).map (algebraMap A B)) (algebraMap A B) Ideal.le_comap_map))
  (p : Ideal A) [p.IsPrime] (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p]
  [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)]
  [IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime Q)] (hp : I ≤ p)

/-- **Completed local rings along a map bijective modulo the powers of `I`.** If `A → B` is
bijective modulo every power of `I`, then at a prime `Q` of `B` lying over a prime `p ⊇ I`, the
completions of the local rings `A_p` and `B_Q` at their maximal ideals are isomorphic, by the
map induced by `A_p → B_Q`. -/
noncomputable def atPrimeEquivOfQuotientMapBijective :
    AdicCompletion (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p) ≃ₐ[
      Localization.AtPrime p]
      AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q) :=
  mapEquivOfBijective (Algebra.ofId _ _)
    (by simpa using
      (maximalIdeal_comap (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q))).ge)
    fun n ↦ by
      simpa only [AlgHom.toRingHom_eq_coe, Algebra.toRingHom_ofId] using
        Ideal.quotientMap_maximalIdeal_pow_localization_bijective p Q (hI n)
          (Ideal.pow_right_mono hp n)

/-- `atPrimeEquivOfQuotientMapBijective` extends `A_p → B_Q` along `AdicCompletion.of`. -/
@[simp]
theorem atPrimeEquivOfQuotientMapBijective_of (x : Localization.AtPrime p) :
    atPrimeEquivOfQuotientMapBijective hI p Q hp (of _ _ x) =
      of _ _ (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q) x) := by
  rw [atPrimeEquivOfQuotientMapBijective, mapEquivOfBijective_apply, mapₐ_of, Algebra.ofId_apply]

end QuotientMap

section TensorProduct

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {J : Ideal R} (hJ : J.FG)

include hJ in
/-- For a finitely generated ideal `J` of `R` and an `R`-algebra `A`, the map `A → A ⊗[R] R̂` to
the base change to the `J`-adic completion is bijective modulo every power of `J A`:
`A ⧸ Jⁿ A ≅ (A ⊗[R] R̂) ⧸ Jⁿ (A ⊗[R] R̂)`. -/
theorem quotientMap_tensorProduct_pow_bijective (n : ℕ) :
    Function.Bijective (Ideal.quotientMap ((J.map (algebraMap R A) ^ n).map
      (algebraMap A (A ⊗[R] AdicCompletion J R))) (algebraMap A (A ⊗[R] AdicCompletion J R))
      Ideal.le_comap_map) := by
  rw [← Ideal.map_pow]
  exact Ideal.quotientMap_tensorProduct_bijective
    (quotientMap_algebraMap_bijective_of_pow_le hJ (K := J ^ n) le_rfl)

variable (p : Ideal A) [p.IsPrime] (Q : Ideal (A ⊗[R] AdicCompletion J R)) [Q.IsPrime]
  [Q.LiesOver p] [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)]
  [IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime Q)]
  (hp : J.map (algebraMap R A) ≤ p)

-- The ring of the second completion is named: unification cannot otherwise recover the
-- `CommRing` structure of the localization of a tensor product from its maximal ideal.
/-- **Completed local rings of a base change to the completion.** Let `J` be a finitely generated
ideal of `R`, `R̂` the `J`-adic completion and `A` an `R`-algebra. At a prime `Q` of `A ⊗[R] R̂`
lying over a prime `p` of `A` containing `J`, the completions of the local rings `A_p` and
`(A ⊗[R] R̂)_Q` are isomorphic, by the map induced by `A_p → (A ⊗[R] R̂)_Q`. -/
noncomputable def atPrimeTensorProductEquiv :
    AdicCompletion (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p) ≃ₐ[
      Localization.AtPrime p]
      AdicCompletion (R := Localization.AtPrime Q) (maximalIdeal (Localization.AtPrime Q))
        (Localization.AtPrime Q) :=
  atPrimeEquivOfQuotientMapBijective (B := A ⊗[R] AdicCompletion J R)
    (I := J.map (algebraMap R A)) (quotientMap_tensorProduct_pow_bijective hJ) p Q hp

/-- `atPrimeTensorProductEquiv` extends `A_p → (A ⊗[R] R̂)_Q` along `AdicCompletion.of`. -/
@[simp]
theorem atPrimeTensorProductEquiv_of (x : Localization.AtPrime p) :
    atPrimeTensorProductEquiv hJ p Q hp (of _ _ x) =
      of _ _ (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q) x) :=
  atPrimeEquivOfQuotientMapBijective_of _ p Q _ x

end TensorProduct

end AdicCompletion
