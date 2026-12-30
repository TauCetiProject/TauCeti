/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic

import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.TensorProduct.Ideal
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Quotient.BaseChange
import TauCeti.RingTheory.Flat.Extensions
import TauCeti.RingTheory.Flat.Pi

/-!
# Intersections of submodules whose sum has a flat quotient

Let `p` and `q` be submodules of `M`. By the Mayer–Vietoris sequence
`0 → M ⧸ (p ⊓ q) → M ⧸ p × M ⧸ q → M ⧸ (p ⊔ q) → 0`, flatness of `M ⧸ (p ⊔ q)` controls the
intersection `p ⊓ q` in two ways: together with flatness of `M ⧸ p` and `M ⧸ q` it makes
`M ⧸ (p ⊓ q)` flat, and it makes the formation of `p ⊓ q` commute with every extension of scalars,
flat or not. For closed subschemes `V(I)` and `V(J)` of an affine scheme over a base, this says
that the union `V(I ⊓ J)` is flat, and commutes with base change, as soon as `V(I)`, `V(J)` and
their intersection `V(I ⊔ J)` are flat over the base.

Some hypothesis is needed. In `R[x]` over `R = k[ε]`, the ideals `(x)` and `(x - ε)` have flat
quotients `R`, while the quotient by their sum is `k`. Their intersection is `(x², ε x)`. The
quotient of `R[x]` by it has dimension `3` over `k`, so it is not flat over `R`, and the
intersection becomes `(x²)` rather than `(x)` over `k`.

## Main results

* `Submodule.flat_quotient_inf`: `M ⧸ (p ⊓ q)` is flat if `M ⧸ p`, `M ⧸ q` and `M ⧸ (p ⊔ q)` are.
* `Submodule.baseChange_inf_of_flat_quotient_sup`: extension of scalars to an arbitrary algebra
  commutes with `p ⊓ q` if `M ⧸ (p ⊔ q)` is flat.
* `Ideal.map_algebraMap_inf_of_isPushout`: the same for ideals, in a pushout square of rings.
-/

public section

open CategoryTheory TensorProduct

namespace Submodule

section Quotient

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module A M]
  [Module R M] [IsScalarTower R A M]

/-- If the quotients of `M` by the submodules `p`, `q` and `p ⊔ q` are flat over `R`, so is the
quotient by `p ⊓ q`. -/
theorem flat_quotient_inf (p q : Submodule A M) [Module.Flat R (M ⧸ p)] [Module.Flat R (M ⧸ q)]
    [Module.Flat R (M ⧸ (p ⊔ q))] : Module.Flat R (M ⧸ (p ⊓ q)) := by
  have h := shortExact_quotientInfSupShortComplex p q
  exact Function.Exact.flat_left_of_injective_of_surjective (N := (M ⧸ p) × (M ⧸ q))
    (P := M ⧸ (p ⊔ q))
    (f := (quotientInfSupShortComplex p q).f.hom.restrictScalars R)
    (g := (quotientInfSupShortComplex p q).g.hom.restrictScalars R)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h.exact)
    h.moduleCat_injective_f h.moduleCat_surjective_g

end Quotient

variable {R : Type*} (A : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Ring A]
  [Algebra R A] (M₁ M₂ : Submodule R M)

/-- If `M ⧸ (M₁ ⊔ M₂)` is flat, extension of scalars to an arbitrary algebra `A` commutes with the
intersection `M₁ ⊓ M₂`. For a flat algebra `A` no hypothesis on the submodules is needed, by
`Submodule.baseChange_inf_of_flat`. -/
theorem baseChange_inf_of_flat_quotient_sup [Module.Flat R (M ⧸ (M₁ ⊔ M₂))] :
    (M₁ ⊓ M₂).baseChange A = M₁.baseChange A ⊓ M₂.baseChange A := by
  -- `M₁ ⊓ M₂` is the kernel of `M → M ⧸ M₁ × M ⧸ M₂`, whose cokernel is `M ⧸ (M₁ ⊔ M₂)`.
  have h := shortExact_quotientInfSupShortComplex M₁ M₂
  have hcomp : (quotientInfSupShortComplex M₁ M₂).f.hom ∘ₗ (M₁ ⊓ M₂).mkQ =
      M₁.mkQ.prod M₂.mkQ := by
    rw [quotientInfSupShortComplex_f_hom, LinearMap.prod_comp, factor_comp_mk, factor_comp_mk]
  have hex : Function.Exact (M₁.mkQ.prod M₂.mkQ) (quotientInfSupShortComplex M₁ M₂).g.hom := by
    rw [← hcomp, LinearMap.coe_comp]
    exact (M₁ ⊓ M₂).mkQ_surjective.comp_exact_iff_exact.mpr
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h.exact)
  have : Module.Flat R (((M ⧸ M₁) × (M ⧸ M₂)) ⧸ LinearMap.range (M₁.mkQ.prod M₂.mkQ)) :=
    .of_linearEquiv (hex.linearEquivOfSurjective h.moduleCat_surjective_g)
  rw [← ker_baseChange_mkQ_prod_mkQ, LinearMap.ker_baseChange_of_flat_quotient_range,
    LinearMap.ker_prod, ker_mkQ, ker_mkQ]

end Submodule

/-- Let `A' = R' ⊗[R] A` and let `I` and `J` be ideals of `A` such that `A ⧸ (I ⊔ J)` is flat over
`R`. Then extension of ideals from `A` to `A'` preserves the intersection of `I` and `J`. For `A'`
flat over `A` no hypothesis on the ideals is needed, by `Module.Flat.map_algebraMap_inf`. -/
theorem Ideal.map_algebraMap_inf_of_isPushout (R R' : Type*) {A A' : Type*} [CommRing R]
    [CommRing R'] [CommRing A] [CommRing A'] [Algebra R R'] [Algebra R A] [Algebra R' A']
    [Algebra A A'] [Algebra R A'] [IsScalarTower R R' A'] [IsScalarTower R A A']
    [Algebra.IsPushout R R' A A']
    (I J : Ideal A) [Module.Flat R (A ⧸ (I ⊔ J))] :
    (I ⊓ J).map (algebraMap A A') = I.map (algebraMap A A') ⊓ J.map (algebraMap A A') := by
  let e := Algebra.IsPushout.equiv R R' A A'
  have he : (e : R' ⊗[R] A →+* A').comp Algebra.TensorProduct.includeRightRingHom =
      algebraMap A A' := RingHom.ext fun a ↦ by simp [e, Algebra.IsPushout.equiv_tmul]
  have key (K : Ideal A) : ((K.restrictScalars R).baseChange R').map
      (e.toLinearEquiv : R' ⊗[R] A →ₗ[R'] A') = (K.map (algebraMap A A')).restrictScalars R' := by
    rw [← Submodule.range_lTensor_subtype_restrictScalars]
    exact map_range_lTensor_eq K e (by rw [he])
  have : Module.Flat R (A ⧸ (I.restrictScalars R ⊔ J.restrictScalars R)) := by
    rw [← Submodule.restrictScalars_sup]
    exact .of_linearEquiv (Submodule.Quotient.restrictScalarsEquiv R (I ⊔ J))
  have h := congrArg (Submodule.map (e.toLinearEquiv : R' ⊗[R] A →ₗ[R'] A'))
    (Submodule.baseChange_inf_of_flat_quotient_sup R' (I.restrictScalars R) (J.restrictScalars R))
  rw [Submodule.map_inf _ e.toLinearEquiv.injective, ← Submodule.restrictScalars_inf, key, key, key,
    ← Submodule.restrictScalars_inf] at h
  exact Submodule.restrictScalars_injective R' _ _ h
