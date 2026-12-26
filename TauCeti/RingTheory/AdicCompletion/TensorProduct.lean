/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.AdicCompletion.Localization.Basic

import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Henselization.Neighbourhood
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap

/-!
# Completions are unchanged by base change to the completion of the base

Let `R → R'` be a ring map and `J` an ideal of `R` such that `R ⧸ J ^ n → R' ⧸ J ^ n R'` is
bijective for every `n`; the main example is the `J`-adic completion `R' = R̂` of `R` for a
finitely generated ideal `J` (`AdicCompletion.quotientMap_algebraMap_bijective_of_pow_le`). Let `A`
be an `R`-algebra and `𝔪` an ideal of `A` containing `J A`. Then the base change `A → A ⊗[R] R'`
does not change the completion along `𝔪`:
`AdicCompletion 𝔪 A ≃ₐ[A] AdicCompletion 𝔪' (A ⊗[R] R')`, where `𝔪' = 𝔪 (A ⊗[R] R')`
(`AdicCompletion.equivTensorProduct`).

Indeed, base change keeps the reductions identified
(`TauCeti.Henselization.reducedMap_bijective_baseChange`):
`A ⧸ J ^ n A → (A ⊗[R] R') ⧸ J ^ n (A ⊗[R] R')` is bijective. Since `J ^ n A ≤ 𝔪 ^ n`, the same
holds for the further quotients `A ⧸ 𝔪 ^ n → (A ⊗[R] R') ⧸ 𝔪' ^ n`
(`TauCeti.Henselization.reducedMap_bijective_of_le`; together,
`TauCeti.Henselization.reducedMap_bijective_baseChange_of_le`), and the completions, which are
the inverse limits of these quotients, agree. No Noetherian, finiteness or flatness hypothesis is
needed.

When `𝔪` is maximal, so is `𝔪'` (`Ideal.IsMaximal.map_tensorProduct`), and combining with the
comparison of completions of a ring and of its local ring at a maximal ideal
(`AdicCompletion.equivMaximalIdealOfAtPrime`), the local rings `A_𝔪` and `(A ⊗[R] R')_{𝔪'}` have
isomorphic completions (`AdicCompletion.equivTensorProductOfAtPrime`).

For a discrete valuation ring `R` with completion `R̂` and an `R`-algebra `A`, every closed point
`x` of the special fibre of `X = Spec A` has above it a closed point `x'` of
`X' = Spec (A ⊗[R] R̂)`, and the complete local rings `𝒪^_{X,x}` and `𝒪^_{X',x'}` are
isomorphic. When `A` is of finite type, `A ⊗[R] R̂` is of finite type over a complete local ring,
hence excellent. This is how properties of the complete local rings of a model over an arbitrary,
possibly non-excellent, discrete valuation ring, such as the normality needed in Lipman's
resolution of two-dimensional schemes by normalized blowups, are deduced from the base change to
the completion.

## Main results

* `AdicCompletion.equivTensorProduct`: `AdicCompletion 𝔪 A ≃ₐ[A] AdicCompletion 𝔪' (A ⊗[R] R')`.
* `Ideal.IsMaximal.map_tensorProduct_adicCompletion`: `𝔪'` is maximal when `𝔪` is, for
  `R' = R̂`; the general case is `Ideal.IsMaximal.map_tensorProduct`.
* `AdicCompletion.equivTensorProductOfAtPrime`: the completions of the local rings `A_𝔪` and
  `(A ⊗[R] R')_{𝔪'}` at their maximal ideals are isomorphic.

## References

* [Stacks Project, Lemma 55.8.2](https://stacks.math.columbia.edu/tag/0C2T), whose proof identifies
  the complete local rings of a model over a discrete valuation ring with those of its base change
  to the completion.
-/

public section

open TensorProduct

variable {R R' A : Type*} [CommRing R] [CommRing R'] [CommRing A] [Algebra R R'] [Algebra R A]

namespace AdicCompletion

variable {J : Ideal R}
  (hJ : ∀ n, Function.Bijective
    (Ideal.quotientMap ((J ^ n).map (algebraMap R R')) (algebraMap R R') Ideal.le_comap_map))
  (𝔪 : Ideal A) (h𝔪 : J.map (algebraMap R A) ≤ 𝔪)

include hJ h𝔪 in
/-- Base change identifies the infinitesimal neighbourhoods `A ⧸ 𝔪 ^ n` and
`(A ⊗[R] R') ⧸ (𝔪 (A ⊗[R] R')) ^ n`: this is
`TauCeti.Henselization.reducedMap_bijective_baseChange_of_le` for `J ^ n A ≤ 𝔪 ^ n`, restated
with `Ideal.quotientMap` and `(𝔪 (A ⊗[R] R')) ^ n`. -/
private theorem quotientMap_pow_tensorProduct_bijective (n : ℕ) :
    Function.Bijective (Ideal.quotientMap ((𝔪.map (algebraMap A (A ⊗[R] R'))) ^ n)
      (Algebra.ofId A (A ⊗[R] R')).toRingHom
      ((Ideal.pow_right_mono (Ideal.le_comap_map :
        𝔪 ≤ (𝔪.map (algebraMap A (A ⊗[R] R'))).comap (Algebra.ofId A (A ⊗[R] R'))) n).trans
        (Ideal.le_comap_pow _ n))) := by
  have hle : (J ^ n).map (algebraMap R A) ≤ 𝔪 ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono h𝔪 n
  have h := TauCeti.Henselization.reducedMap_bijective_baseChange_of_le (J ^ n) R'
    (by rw [TauCeti.Henselization.reducedMap_eq_quotientMap]; exact hJ n) hle
  rw [TauCeti.Henselization.reducedMap_eq_quotientMap] at h
  simp only [AlgHom.toRingHom_eq_coe, Algebra.toRingHom_ofId]
  exact Ideal.quotientMap_bijective_of_eq (Ideal.map_pow _ 𝔪 n) h

/-- **Base change to the completion does not change completions.** If `R ⧸ J ^ n → R' ⧸ J ^ n R'`
is bijective for every `n` (for instance, `R'` the `J`-adic completion of `R` with `J` finitely
generated) and `𝔪` is an ideal of an `R`-algebra `A` containing `J A`, then the completion of `A`
along `𝔪` is canonically isomorphic to the completion of `A ⊗[R] R'` along `𝔪 (A ⊗[R] R')`. -/
noncomputable def equivTensorProduct :
    AdicCompletion 𝔪 A ≃ₐ[A]
      AdicCompletion (𝔪.map (algebraMap A (A ⊗[R] R'))) (A ⊗[R] R') :=
  mapEquivOfBijective (Algebra.ofId A (A ⊗[R] R')) Ideal.le_comap_map
    (quotientMap_pow_tensorProduct_bijective hJ 𝔪 h𝔪)

/-- Applying `equivTensorProduct` agrees with `mapₐ (Algebra.ofId A (A ⊗[R] R'))`. -/
@[simp]
theorem equivTensorProduct_apply (x : AdicCompletion 𝔪 A) :
    equivTensorProduct hJ 𝔪 h𝔪 x =
      mapₐ (I' := 𝔪.map (algebraMap A (A ⊗[R] R'))) (Algebra.ofId A (A ⊗[R] R'))
        Ideal.le_comap_map x :=
  mapEquivOfBijective_apply _ _ _ x

/-- As an algebra homomorphism, `equivTensorProduct` is `mapₐ (Algebra.ofId A (A ⊗[R] R'))`. -/
@[simp]
theorem toAlgHom_equivTensorProduct :
    (equivTensorProduct hJ 𝔪 h𝔪 :
      AdicCompletion 𝔪 A →ₐ[A] AdicCompletion (𝔪.map (algebraMap A (A ⊗[R] R'))) (A ⊗[R] R')) =
      mapₐ (Algebra.ofId A (A ⊗[R] R')) Ideal.le_comap_map :=
  AlgHom.ext (equivTensorProduct_apply hJ 𝔪 h𝔪)

/-- `equivTensorProduct` extends `a ↦ a ⊗ₜ 1` along `AdicCompletion.of`. -/
theorem equivTensorProduct_of (a : A) :
    equivTensorProduct hJ 𝔪 h𝔪 (of 𝔪 A a) =
      of (𝔪.map (algebraMap A (A ⊗[R] R'))) (A ⊗[R] R') (a ⊗ₜ 1) := by
  rw [equivTensorProduct_apply]
  refine (mapₐ_of _ _ a).trans ?_
  rw [Algebra.ofId_apply, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

end AdicCompletion

namespace Ideal

/-- For a finitely generated ideal `J` of `R` and a maximal ideal `𝔪` of an `R`-algebra `A`
containing `J A`, the ideal `𝔪 (A ⊗[R] R̂)` of the base change to the `J`-adic completion `R̂` is
maximal. -/
theorem IsMaximal.map_tensorProduct_adicCompletion {J : Ideal R} (hJ : J.FG) {𝔪 : Ideal A}
    [𝔪.IsMaximal] (h𝔪 : J.map (algebraMap R A) ≤ 𝔪) :
    (𝔪.map (algebraMap A (A ⊗[R] AdicCompletion J R))).IsMaximal :=
  IsMaximal.map_tensorProduct (AdicCompletion.quotientMap_algebraMap_bijective_one hJ) h𝔪

end Ideal

namespace AdicCompletion

variable {J : Ideal R}
  (hJ : ∀ n, Function.Bijective
    (Ideal.quotientMap ((J ^ n).map (algebraMap R R')) (algebraMap R R') Ideal.le_comap_map))
  (𝔪 : Ideal A) [𝔪.IsMaximal] (h𝔪 : J.map (algebraMap R A) ≤ 𝔪)
  [(𝔪.map (algebraMap A (A ⊗[R] R'))).IsMaximal]
  (Aₘ : Type*) [CommRing Aₘ] [Algebra A Aₘ] [IsLocalization.AtPrime Aₘ 𝔪] [IsLocalRing Aₘ]
  (Bₘ : Type*) [CommRing Bₘ] [Algebra (A ⊗[R] R') Bₘ]
  [IsLocalization.AtPrime Bₘ (𝔪.map (algebraMap A (A ⊗[R] R')))] [IsLocalRing Bₘ]

/-- **Complete local rings are unchanged by base change to the completion.** Let
`R ⧸ J ^ n → R' ⧸ J ^ n R'` be bijective for every `n` (for instance, `R'` the `J`-adic
completion of `R` with `J` finitely generated) and `𝔪` a maximal ideal of an `R`-algebra `A`
containing `J A`; then `𝔪' = 𝔪 (A ⊗[R] R')` is maximal (`Ideal.IsMaximal.map_tensorProduct`). The
completions of the local rings `A_𝔪` and `(A ⊗[R] R')_{𝔪'}` along their maximal ideals are
isomorphic. -/
noncomputable def equivTensorProductOfAtPrime :
    AdicCompletion (IsLocalRing.maximalIdeal Aₘ) Aₘ ≃+*
      AdicCompletion (IsLocalRing.maximalIdeal Bₘ) Bₘ :=
  (equivMaximalIdealOfAtPrime 𝔪 Aₘ).symm.toRingEquiv.trans <|
    (equivTensorProduct hJ 𝔪 h𝔪).toRingEquiv.trans
      (equivMaximalIdealOfAtPrime (𝔪.map (algebraMap A (A ⊗[R] R'))) Bₘ).toRingEquiv

/-- The defining property of `equivTensorProductOfAtPrime`: under the identifications
`equivMaximalIdealOfAtPrime` of the completions of `A` and `A ⊗[R] R'` with those of their local
rings, it is `equivTensorProduct`. It is not `@[simp]`: `equivMaximalIdealOfAtPrime_apply`
rewrites its left-hand side. -/
theorem equivTensorProductOfAtPrime_equivMaximalIdealOfAtPrime (x : AdicCompletion 𝔪 A) :
    equivTensorProductOfAtPrime hJ 𝔪 h𝔪 Aₘ Bₘ (equivMaximalIdealOfAtPrime 𝔪 Aₘ x) =
      equivMaximalIdealOfAtPrime _ Bₘ (equivTensorProduct hJ 𝔪 h𝔪 x) := by
  rw [equivTensorProductOfAtPrime, RingEquiv.trans_apply, RingEquiv.trans_apply,
    AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_toRingEquiv,
    AlgEquiv.symm_apply_apply]

/-- `equivTensorProductOfAtPrime` sends the image of `a ∈ A` to the image of `a ⊗ₜ 1`. -/
@[simp]
theorem equivTensorProductOfAtPrime_of_algebraMap (a : A) :
    equivTensorProductOfAtPrime hJ 𝔪 h𝔪 Aₘ Bₘ
        (of (IsLocalRing.maximalIdeal Aₘ) Aₘ (algebraMap A Aₘ a)) =
      of (IsLocalRing.maximalIdeal Bₘ) Bₘ (algebraMap (A ⊗[R] R') Bₘ (a ⊗ₜ 1)) := by
  rw [← equivMaximalIdealOfAtPrime_of 𝔪 Aₘ, equivTensorProductOfAtPrime_equivMaximalIdealOfAtPrime,
    equivTensorProduct_of, equivMaximalIdealOfAtPrime_of]

end AdicCompletion
