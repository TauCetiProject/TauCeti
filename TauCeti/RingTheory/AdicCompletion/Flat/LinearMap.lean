/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.AdicCompletion.LinearMap
import TauCeti.RingTheory.AdicCompletion.Map
import TauCeti.RingTheory.Artinian.QuotSMulTop
import TauCeti.RingTheory.Flat.Hom
import TauCeti.RingTheory.Flat.Hom.Quotient

/-!
# Linear maps into a completed tensor product with a flat module

Let `r` be an element of a commutative ring `R`, `M` a finitely presented `R`-module, `P` a flat
`R`-module and `X` an `R`-module. Write `P ⊗̂ X` for the `(r)`-adic completion of `P ⊗[R] X`. The
map `p ⊗ f ↦ (m ↦ p ⊗ f m)` extends to a map

`P ⊗̂ Hom(M, X) → Hom(M, P ⊗̂ X)`

(`AdicCompletion.tensorHomToHomTensor`), linear over the `(r)`-adic completion of `R` and natural in
all three modules. It is an isomorphism when `X` is `(r)`-adically complete, `r` is regular on `X`,
and `X ⧸ r X` is Artinian (`AdicCompletion.tensorHomEquivHomTensor`). Before completion this is the
isomorphism `TensorProduct.lTensorHomToHomLTensor_bijective`, which needs no hypothesis on `X`.

The role of the Artinian hypothesis is to lift linear maps: the cokernel of
`Hom(M, X) → Hom(M, X ⧸ rⁿ X)` is the `rⁿ`-torsion of `Ext¹(M, X)`, and one needs the reduction
modulo `rⁿ` of a map `M → X ⧸ rᵏ X` to lift to `X` for `k` large. If `X ⧸ r X` is Artinian, this
holds because the modules `Hom(M, X ⧸ rⁿ X)` form a Mittag-Leffler tower. Since `P` is flat, a map
`M → P ⊗ (X ⧸ rᵏ X)` is a finite sum of maps `m ↦ p ⊗ f m`, so its reduction lifts as well
(`TensorProduct.exists_mkQ_comp_eq_factor_comp`).

## Main definitions

* `AdicCompletion.tensorHomToHomTensor`: the comparison map.
* `AdicCompletion.tensorHomEquivHomTensor`: the comparison isomorphism.

## Main results

* `IsSMulRegular.bijective_tensorHomToHomTensor`: bijectivity of the comparison map.

## References

* M. Emerton, *Local-global compatibility in the p-adic Langlands programme for GL₂/ℚ*,
  draft of 23 March 2011, Lemma 3.1.17.
-/

public section

open Submodule TensorProduct

namespace AdicCompletion

variable {R : Type*} [CommRing R] (I : Ideal R) (M P X : Type*) [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] [AddCommGroup X] [Module R X]

/-- The comparison map from the completed tensor product of `P` with `Hom(M, X)` to the linear maps
from `M` to the completed tensor product of `P` with `X`. It sends `p ⊗ f` to `m ↦ p ⊗ f m`
(`AdicCompletion.tensorHomToHomTensor_of_tmul`). -/
noncomputable def tensorHomToHomTensor :
    AdicCompletion I (P ⊗[R] (M →ₗ[R] X)) →ₗ[AdicCompletion I R]
      M →ₗ[R] AdicCompletion I (P ⊗[R] X) :=
  homToHomAdicCompletion I M (P ⊗[R] X) ∘ₗ map I (lTensorHomToHomLTensor (RingHom.id R) M P X)

variable {M P X}

/-- The value at `m` of the comparison map is the completion of `P ⊗ -` applied to evaluation
at `m`. -/
theorem tensorHomToHomTensor_apply (x : AdicCompletion I (P ⊗[R] (M →ₗ[R] X))) (m : M) :
    tensorHomToHomTensor I M P X x m = map I ((LinearMap.applyₗ m).lTensor P) x := by
  rw [tensorHomToHomTensor, LinearMap.comp_apply, homToHomAdicCompletion_apply,
    map_comp_apply]
  congr 2
  exact TensorProduct.ext' fun p f ↦ by simp

/-- The comparison map sends `p ⊗ f` to `m ↦ p ⊗ f m`. -/
@[simp]
theorem tensorHomToHomTensor_of_tmul (p : P) (f : M →ₗ[R] X) (m : M) :
    tensorHomToHomTensor I M P X (of I _ (p ⊗ₜ f)) m = of I _ (p ⊗ₜ f m) := by
  rw [tensorHomToHomTensor_apply, map_of, LinearMap.lTensor_tmul, LinearMap.applyₗ_apply_apply]

/-- The comparison map is natural in the two factors `P` and `X` of the tensor product. -/
theorem tensorHomToHomTensor_map {P' X' : Type*} [AddCommGroup P'] [Module R P']
    [AddCommGroup X'] [Module R X'] (f : P →ₗ[R] P') (g : X →ₗ[R] X')
    (x : AdicCompletion I (P ⊗[R] (M →ₗ[R] X))) :
    tensorHomToHomTensor I M P' X' (map I (TensorProduct.map f (LinearMap.compRight R g)) x) =
      (map I (TensorProduct.map f g)).restrictScalars R ∘ₗ tensorHomToHomTensor I M P X x := by
  refine LinearMap.ext fun m ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, tensorHomToHomTensor_apply,
    tensorHomToHomTensor_apply, map_comp_apply, map_comp_apply,
    LinearMap.lTensor_comp_map, LinearMap.map_comp_lTensor]
  congr 3

/-- The comparison map is natural in the source `M` of the linear maps. -/
theorem tensorHomToHomTensor_map_lcomp {M' : Type*} [AddCommGroup M'] [Module R M']
    (g : M' →ₗ[R] M) (x : AdicCompletion I (P ⊗[R] (M →ₗ[R] X))) :
    tensorHomToHomTensor I M' P X (map I ((LinearMap.lcomp R X g).lTensor P) x) =
      tensorHomToHomTensor I M P X x ∘ₗ g := by
  refine LinearMap.ext fun m ↦ ?_
  rw [LinearMap.comp_apply, tensorHomToHomTensor_apply, tensorHomToHomTensor_apply,
    map_comp_apply, ← LinearMap.lTensor_comp]
  congr 3

section Principal

variable {r : R}

/-- **`Hom(M, -)` commutes with completed tensor products.** Let `M` be finitely presented and `P`
flat over `R`. If `X` is `(r)`-adically complete, `r` is regular on `X` and `X ⧸ r X` is Artinian,
then the comparison map `P ⊗̂ Hom(M, X) → Hom(M, P ⊗̂ X)` of `(r)`-adically completed tensor
products is bijective. -/
theorem _root_.IsSMulRegular.bijective_tensorHomToHomTensor [Module.FinitePresentation R M]
    [Module.Flat R P] [IsAdicComplete (Ideal.span {r}) X] [IsArtinian R (QuotSMulTop r X)]
    (hX : IsSMulRegular X r) :
    Function.Bijective (tensorHomToHomTensor (Ideal.span {r}) M P X) := by
  have := QuotSMulTop.isArtinian_quotient_pow_smul_top r X
  have h := (hX.lTensor P).bijective_homToHomAdicCompletion (M := M) fun n ↦
    (IsAdicComplete.exists_forall_exists_mkQ_comp_eq (Ideal.span {r}) M (N := X) n).imp
      fun k ↦ .imp fun hnk ↦ exists_mkQ_comp_eq_factor_comp (P := P) (Ideal.pow_le_pow_right hnk)
  exact h.comp (map_bijective _ (lTensorHomToHomLTensor_bijective M P X))

variable (M P) in
/-- The isomorphism `P ⊗̂ Hom(M, X) ≃ Hom(M, P ⊗̂ X)` of `(r)`-adically completed tensor products,
for `M` finitely presented, `P` flat, and `X` complete with `r` regular on `X` and `X ⧸ r X`
Artinian. -/
noncomputable def tensorHomEquivHomTensor [Module.FinitePresentation R M] [Module.Flat R P]
    [IsAdicComplete (Ideal.span {r}) X] [IsArtinian R (QuotSMulTop r X)]
    (hX : IsSMulRegular X r) :
    AdicCompletion (Ideal.span {r}) (P ⊗[R] (M →ₗ[R] X)) ≃ₗ[AdicCompletion (Ideal.span {r}) R]
      M →ₗ[R] AdicCompletion (Ideal.span {r}) (P ⊗[R] X) :=
  LinearEquiv.ofBijective _ hX.bijective_tensorHomToHomTensor

@[simp]
theorem coe_tensorHomEquivHomTensor [Module.FinitePresentation R M] [Module.Flat R P]
    [IsAdicComplete (Ideal.span {r}) X] [IsArtinian R (QuotSMulTop r X)]
    (hX : IsSMulRegular X r) :
    (tensorHomEquivHomTensor M P hX : _ →ₗ[AdicCompletion (Ideal.span {r}) R] _) =
      tensorHomToHomTensor (Ideal.span {r}) M P X :=
  (rfl)

@[simp]
theorem tensorHomEquivHomTensor_apply [Module.FinitePresentation R M] [Module.Flat R P]
    [IsAdicComplete (Ideal.span {r}) X] [IsArtinian R (QuotSMulTop r X)]
    (hX : IsSMulRegular X r) (x : AdicCompletion (Ideal.span {r}) (P ⊗[R] (M →ₗ[R] X))) :
    tensorHomEquivHomTensor M P hX x = tensorHomToHomTensor (Ideal.span {r}) M P X x :=
  (rfl)

end Principal

end AdicCompletion
