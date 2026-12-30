/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.AdicCompletion.Extended
public import TauCeti.RingTheory.AdicCompletion.Localization.Basic
public import TauCeti.RingTheory.AdicCompletion.MulSemiringAction

import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.CofinalLimit
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Map
import TauCeti.RingTheory.Henselization.Neighbourhood
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap

/-!
# Adic completions and tensor products

This file compares completions with tensor products in two ways: completions are unchanged by base
change to the completion of the base, and the completion of a finite algebra is its base change to
the completion of the base.

## Base change to the completion of the base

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
For a flat `R'` that is only surjective modulo `J`, the completed local rings of the base change of
any scheme over `R` agree with those below them at every point over `V(J)`
(`AlgebraicGeometry.Scheme.Hom.adicCompletionStalkPullbackEquiv`).

For a discrete valuation ring `R` with completion `R̂` and an `R`-algebra `A`, every closed point
`x` of the special fibre of `X = Spec A` has above it a closed point `x'` of
`X' = Spec (A ⊗[R] R̂)`, and the complete local rings `𝒪^_{X,x}` and `𝒪^_{X',x'}` are
isomorphic. When `A` is of finite type, `A ⊗[R] R̂` is of finite type over a complete local ring,
hence excellent. This is how properties of the complete local rings of a model over an arbitrary,
possibly non-excellent, discrete valuation ring, such as the normality needed in Lipman's
resolution of two-dimensional schemes by normalized blowups, are deduced from the base change to
the completion.

## Finite algebras

Let `A` be a finite algebra over a Noetherian ring `R`, let `I` be an ideal of `R`, and let `J` be
an ideal of `A` which defines the `I`-adic topology of `A`: it contains `I A`, and some power of `J`
is contained in `I A`. Then the completion of `A` along `J` is `A ⊗[R] R̂`, as an `A`-algebra
(`AdicCompletion.ofTensorProductₐEquivOfFiniteNoetherian`). For `J = I A`, this is Mathlib's
comparison `AdicCompletion.ofTensorProduct` for the finite `R`-module `A`
(`AdicCompletion.ofTensorProductₐ_eq_ofTensorProduct`). The other case of interest is that `A` and
`R` are local, and `I` and `J` are their maximal ideals; then some power of `J` is contained in
`I A` by `TauCeti.IsLocalRing.exists_maximalIdeal_pow_le_map`. The canonical map `A ⊗[R] R̂ → Â` is
natural in `A` (`AdicCompletion.ofTensorProductₐ_naturality`). So if a monoid acts on the
`R`-algebra `A` and maps `J` into itself, for example a group acting on a local `R`-algebra, then it
is equivariant (`AdicCompletion.smul_ofTensorProductₐ`).

## Main results

* `AdicCompletion.equivTensorProduct`: `AdicCompletion 𝔪 A ≃ₐ[A] AdicCompletion 𝔪' (A ⊗[R] R')`.
* `Ideal.IsMaximal.map_tensorProduct_adicCompletion`: `𝔪'` is maximal when `𝔪` is, for
  `R' = R̂`; the general case is `Ideal.IsMaximal.map_tensorProduct`.
* `AdicCompletion.equivTensorProductOfAtPrime`: the completions of the local rings `A_𝔪` and
  `(A ⊗[R] R')_{𝔪'}` at their maximal ideals are isomorphic.
* `AdicCompletion.ofTensorProductₐEquivOfFiniteNoetherian`: `A ⊗[R] R̂ ≃ₐ[A] Â` for a finite algebra
  `A` over a Noetherian ring `R`.
* `AdicCompletion.ofTensorProductₐ_eq_ofTensorProduct`: for the completion of `A` along `I A`, the
  map `A ⊗[R] R̂ → Â` is Mathlib's `AdicCompletion.ofTensorProduct`.
* `AdicCompletion.ofTensorProductₐ_naturality`: the map `A ⊗[R] R̂ → Â` is natural in the algebra
  `A`.
* `AdicCompletion.smul_ofTensorProductₐ`: the map `A ⊗[R] R̂ → Â` is equivariant for a monoid
  acting on the `R`-algebra `A` which maps `J` into itself.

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

namespace AdicCompletion

section Finite

variable (I : Ideal R)

variable (J : Ideal A)

/-- The canonical map `A ⊗[R] R̂ → Â`, where `R̂` is the completion of `R` along `I` and `Â` is the
completion of the `R`-algebra `A` along an ideal `J` which contains the image of `I`. -/
noncomputable def ofTensorProductₐ (h : I ≤ J.comap (Algebra.ofId R A)) :
    A ⊗[R] AdicCompletion I R →ₐ[A] AdicCompletion J A :=
  AlgHom.liftEquiv R A _ _ (mapₐ (Algebra.ofId R A) h)

/-- The value of `ofTensorProductₐ` on a pure tensor. -/
@[simp]
theorem ofTensorProductₐ_tmul (h : I ≤ J.comap (Algebra.ofId R A)) (a : A)
    (x : AdicCompletion I R) :
    ofTensorProductₐ I J h (a ⊗ₜ x) = a • mapₐ (Algebra.ofId R A) h x := by
  rw [ofTensorProductₐ, AlgHom.liftEquiv_tmul]

/-- The canonical map `A ⊗[R] R̂ → Â` is natural in the `R`-algebra `A` and the ideal `J`. -/
theorem ofTensorProductₐ_naturality {A' : Type*} [CommRing A'] [Algebra R A'] {J : Ideal A}
    {J' : Ideal A'} (h : I ≤ J.comap (Algebra.ofId R A)) (h' : I ≤ J'.comap (Algebra.ofId R A'))
    (f : A →ₐ[R] A') (hf : J ≤ J'.comap f) (z : A ⊗[R] AdicCompletion I R) :
    ofTensorProductₐ I J' h' (Algebra.TensorProduct.map f (AlgHom.id R _) z) =
      mapₐ f hf (ofTensorProductₐ I J h z) := by
  induction z with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul a x =>
    simp only [Algebra.TensorProduct.map_tmul, ofTensorProductₐ_tmul, Algebra.smul_def, map_mul,
      algebraMap_apply, Algebra.algebraMap_self_apply, mapₐ_of, mapₐ_mapₐ]
    exact congrArg _ (mapₐ_congr (fun r ↦ by simp) x)

/-- Let a monoid `G` act on an `R`-algebra `A` and map the ideal `J` into itself. The canonical map
from `A ⊗[R] R̂` to the completion of `A` along `J` is equivariant, where `g` acts on `A ⊗[R] R̂` as
`g ⊗ id` and on the completion by `mulSemiringAction hJ`. For a group acting on a local ring `A`,
with `J` the maximal ideal, this is the instance `instMulSemiringActionMaximalIdeal`. -/
theorem smul_ofTensorProductₐ {G : Type*} [Monoid G] [MulSemiringAction G A] [SMulCommClass G R A]
    {hJ : ∀ g : G, J ≤ J.comap (MulSemiringAction.toAlgHom ℤ A g)}
    (h : I ≤ J.comap (Algebra.ofId R A)) (g : G) (z : A ⊗[R] AdicCompletion I R) :
    letI := mulSemiringAction hJ
    g • ofTensorProductₐ I J h z =
      ofTensorProductₐ I J h
        (Algebra.TensorProduct.map (MulSemiringAction.toAlgHom R A g) (AlgHom.id R _) z) := by
  rw [smul_eq_mapₐ R, ofTensorProductₐ_naturality]

/-- For the completion of `A` along `I A`, the canonical map `A ⊗[R] R̂ → Â` is Mathlib's
`AdicCompletion.ofTensorProduct I A`, up to the order of the tensor factors and the identification
`mapAlgebraMapLinearEquiv` of the completions of `A` as an `R`-module and as a ring. -/
theorem ofTensorProductₐ_eq_ofTensorProduct
    (h : I ≤ (I.map (algebraMap R A)).comap (Algebra.ofId R A)) (z : A ⊗[R] AdicCompletion I R) :
    ofTensorProductₐ I (I.map (algebraMap R A)) h z =
      mapAlgebraMapLinearEquiv I A A (ofTensorProduct I A (TensorProduct.comm R A _ z)) := by
  induction z with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul a x =>
    have h1 : map I (Algebra.linearMap R A) 1 = of I A 1 := by
      rw [← of_one, map_of, Algebra.linearMap_apply, map_one]
    have hx : map I (Algebra.linearMap R A) x = x • of I A 1 := by
      rw [← h1, ← map_smul, smul_eq_mul, mul_one]
    have ha : map I ((LinearMap.lsmul A A a).restrictScalars R) (x • of I A 1) =
        x • of I A a := by
      rw [map_smul, map_of]
      simp
    rw [TensorProduct.comm_tmul, ofTensorProduct_tmul, ofTensorProductₐ_tmul, ← ha, ← hx,
      mapAlgebraMapLinearEquiv_map_restrictScalars, mapAlgebraMapLinearEquiv_map_algebraLinearMap,
      map_lsmul_apply]

/-- The case `J = I A` of `ofTensorProductₐ_bijective`. -/
private theorem ofTensorProductₐ_map_bijective [IsNoetherianRing R] [Module.Finite R A] :
    Function.Bijective (ofTensorProductₐ I (I.map (algebraMap R A))
      (by simpa using Ideal.le_comap_map)) := by
  rw [funext (ofTensorProductₐ_eq_ofTensorProduct I _)]
  exact (mapAlgebraMapLinearEquiv I A A).bijective.comp
    ((ofTensorProduct_bijective_of_finite_of_isNoetherianRing I A).comp
      (TensorProduct.comm R A _).bijective)

/-- **Completion of a finite algebra.** Let `A` be a finite algebra over a Noetherian ring `R`, let
`I` be an ideal of `R`, and let `J` be an ideal of `A` which defines the `I`-adic topology, that is,
`I A ≤ J` and `J ^ k ≤ I A` for some `k`. Then `A ⊗[R] R̂ → Â` is bijective. -/
theorem ofTensorProductₐ_bijective [IsNoetherianRing R] [Module.Finite R A]
    (h : I ≤ J.comap (Algebra.ofId R A)) (hJ : ∃ k : ℕ, J ^ k ≤ I.map (algebraMap R A)) :
    Function.Bijective (ofTensorProductₐ I J h) := by
  have hle : I.map (algebraMap R A) ≤ J.comap (AlgHom.id R A) := by
    simpa using Ideal.map_le_iff_le_comap.mpr (by simpa using h)
  have key : ⇑(ofTensorProductₐ I J h) = mapₐ (AlgHom.id R A) hle ∘
      ofTensorProductₐ I (I.map (algebraMap R A)) (by simpa using Ideal.le_comap_map) :=
    funext fun z ↦ by simpa using ofTensorProductₐ_naturality I _ h (AlgHom.id R A) hle z
  rw [key]
  exact (mapₐ_id_bijective_of_pow_le hle hJ).comp (ofTensorProductₐ_map_bijective I)

/-- **Completion of a finite algebra.** Let `A` be a finite algebra over a Noetherian ring `R`, let
`I` be an ideal of `R`, and let `J` be an ideal of `A` with `I A ≤ J` and `J ^ k ≤ I A` for some
`k`. Then the canonical map `ofTensorProductₐ I J h` is an isomorphism of `A ⊗[R] R̂` with the
completion of `A` along `J`. -/
noncomputable def ofTensorProductₐEquivOfFiniteNoetherian [IsNoetherianRing R] [Module.Finite R A]
    (h : I ≤ J.comap (Algebra.ofId R A)) (hJ : ∃ k : ℕ, J ^ k ≤ I.map (algebraMap R A)) :
    A ⊗[R] AdicCompletion I R ≃ₐ[A] AdicCompletion J A :=
  .ofBijective _ (ofTensorProductₐ_bijective I J h hJ)

/-- `ofTensorProductₐEquivOfFiniteNoetherian` is the canonical map `ofTensorProductₐ`. -/
@[simp]
theorem ofTensorProductₐEquivOfFiniteNoetherian_apply [IsNoetherianRing R] [Module.Finite R A]
    (h : I ≤ J.comap (Algebra.ofId R A)) (hJ : ∃ k : ℕ, J ^ k ≤ I.map (algebraMap R A))
    (z : A ⊗[R] AdicCompletion I R) :
    ofTensorProductₐEquivOfFiniteNoetherian I J h hJ z = ofTensorProductₐ I J h z :=
  (rfl)

/-- The inverse of `ofTensorProductₐEquivOfFiniteNoetherian` maps the image of `a : A` to
`a ⊗ₜ 1`. -/
@[simp]
theorem ofTensorProductₐEquivOfFiniteNoetherian_symm_of [IsNoetherianRing R] [Module.Finite R A]
    (h : I ≤ J.comap (Algebra.ofId R A)) (hJ : ∃ k : ℕ, J ^ k ≤ I.map (algebraMap R A)) (a : A) :
    (ofTensorProductₐEquivOfFiniteNoetherian I J h hJ).symm (of J A a) = a ⊗ₜ 1 := by
  rw [AlgEquiv.symm_apply_eq]
  simp [Algebra.smul_def, algebraMap_apply]

/-- The inverse of `ofTensorProductₐEquivOfFiniteNoetherian` maps the image of `x : R̂` to
`1 ⊗ₜ x`. -/
@[simp]
theorem ofTensorProductₐEquivOfFiniteNoetherian_symm_mapₐ [IsNoetherianRing R] [Module.Finite R A]
    (h : I ≤ J.comap (Algebra.ofId R A)) (hJ : ∃ k : ℕ, J ^ k ≤ I.map (algebraMap R A))
    (x : AdicCompletion I R) :
    (ofTensorProductₐEquivOfFiniteNoetherian I J h hJ).symm (mapₐ (Algebra.ofId R A) h x) =
      1 ⊗ₜ x := by
  rw [AlgEquiv.symm_apply_eq]
  simp

/-- `ofTensorProductₐEquivOfFiniteNoetherian` is inverse to the canonical map `ofTensorProductₐ`. -/
@[simp]
theorem ofTensorProductₐEquivOfFiniteNoetherian_symm_ofTensorProductₐ [IsNoetherianRing R]
    [Module.Finite R A] (h : I ≤ J.comap (Algebra.ofId R A))
    (hJ : ∃ k : ℕ, J ^ k ≤ I.map (algebraMap R A)) (z : A ⊗[R] AdicCompletion I R) :
    (ofTensorProductₐEquivOfFiniteNoetherian I J h hJ).symm (ofTensorProductₐ I J h z) = z := by
  rw [← ofTensorProductₐEquivOfFiniteNoetherian_apply I J h hJ, AlgEquiv.symm_apply_apply]

/-- The canonical map `ofTensorProductₐ` is inverse to the inverse of
`ofTensorProductₐEquivOfFiniteNoetherian`. -/
@[simp]
theorem ofTensorProductₐ_ofTensorProductₐEquivOfFiniteNoetherian_symm [IsNoetherianRing R]
    [Module.Finite R A] (h : I ≤ J.comap (Algebra.ofId R A))
    (hJ : ∃ k : ℕ, J ^ k ≤ I.map (algebraMap R A)) (y : AdicCompletion J A) :
    ofTensorProductₐ I J h ((ofTensorProductₐEquivOfFiniteNoetherian I J h hJ).symm y) = y := by
  rw [← ofTensorProductₐEquivOfFiniteNoetherian_apply I J h hJ, AlgEquiv.apply_symm_apply]

end Finite

end AdicCompletion
