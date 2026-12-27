/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Tensoring with a flat module preserves equalizers

Mathlib's `Module.Flat.eqLocus_lTensor_eq` describes the equalizer of two linear maps tensored with
a flat module on the left. This file has the version for tensoring on the right, and two
consequences for an algebra endomorphism `τ` and the endomorphism `id ⊗ τ` of the tensor product
with a flat algebra.

## Main results

* `Module.Flat.eqLocus_rTensor_eq`: if `P` is flat over `R`, and `f` and `g` are linear maps over an
  `R`-algebra, then the equalizer of `f ⊗ id` and `g ⊗ id` on `M ⊗[R] P` is the image of the tensor
  product of the equalizer of `f` and `g` with `P`.
* `Algebra.TensorProduct.setOf_map_id_apply_eq_self_eq_range`: if `K → S` has image the subring
  fixed by `τ`, then `A ⊗ K → A ⊗ S` has image the subring fixed by `id ⊗ τ`.
* `Algebra.TensorProduct.eq_zero_of_map_id_eq_mul`: if `τ c = u c` has only the solution `c = 0` in
  `S`, then `(id ⊗ τ) c = (1 ⊗ u) c` has only the solution `c = 0` in `A ⊗ S`.
-/

public section

open TensorProduct

variable (R : Type*) {A : Type*} [CommRing R] [Semiring A] [Algebra R A]
  {M N : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
  (P : Type*) [AddCommGroup P] [Module R P]

/-- Let `A` be an algebra over a commutative ring `R`, let `f` and `g` be `A`-linear maps `M → N`,
and let `P` be a flat `R`-module. The equalizer of `f ⊗ id` and `g ⊗ id` on `M ⊗[R] P` is the image
of the tensor product of the equalizer of `f` and `g` with `P`. -/
theorem Module.Flat.eqLocus_rTensor_eq [Module.Flat R P] (f g : M →ₗ[A] N) :
    LinearMap.eqLocus (AlgebraTensorModule.rTensor R P f) (AlgebraTensorModule.rTensor R P g) =
      LinearMap.range (AlgebraTensorModule.rTensor R P (LinearMap.eqLocus f g).subtype) := by
  -- An algebra over a ring has negatives.
  let : Ring A := Algebra.semiringToRing R
  rw [LinearMap.eqLocus_eq_ker_sub, LinearMap.eqLocus_eq_ker_sub, ← map_sub, ← LinearMap.exact_iff,
    AlgebraTensorModule.coe_rTensor, AlgebraTensorModule.coe_rTensor]
  refine Module.Flat.rTensor_exact P ?_
  rw [LinearMap.coe_restrictScalars, LinearMap.coe_restrictScalars]
  exact LinearMap.exact_subtype_ker_map (f - g)

namespace Algebra.TensorProduct

variable {R S : Type*} [CommRing R] (A : Type*) [Ring A] [Algebra R A] [Module.Flat R A]

/-- **The fixed ring after a flat base change.** Let `τ` be an endomorphism of an `R`-algebra `S`
and let `K → S` be a homomorphism of `R`-algebras whose image is the subring fixed by `τ`. If `A` is
flat over `R`, then the image of `A ⊗[R] K → A ⊗[R] S` is the subring fixed by `id ⊗ τ`. -/
theorem setOf_map_id_apply_eq_self_eq_range [Ring S] [Algebra R S] {K : Type*} [Ring K]
    [Algebra R K] {τ : S →ₐ[R] S} {ι : K →ₐ[R] S} (hτ : {x | τ x = x} = Set.range ι) :
    {x : A ⊗[R] S | map (.id R A) τ x = x} = Set.range (map (.id R A) ι) := by
  let f : S →ₗ[R] S := τ.toLinearMap - LinearMap.id
  have h : Function.Exact ι.toLinearMap f := fun x ↦ by
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact Set.ext_iff.1 hτ x
  ext x
  have hx := Module.Flat.lTensor_exact A h x
  rwa [LinearMap.lTensor_sub, LinearMap.sub_apply, sub_eq_zero, LinearMap.lTensor_id,
    LinearMap.id_apply, AlgHom.lTensor_toLinearMap_apply,
    funext (AlgHom.lTensor_toLinearMap_apply A ι)] at hx

/-- Let `τ` be an endomorphism of an `R`-algebra `S` and let `u ∈ S` be such that `τ c = u * c`
implies `c = 0`. If `A` is flat over `R`, then the same holds for the endomorphism `id ⊗ τ` of
`A ⊗[R] S` and `1 ⊗ u`. -/
theorem eq_zero_of_map_id_eq_mul [Ring S] [Algebra R S] {τ : S →ₐ[R] S} {u : S}
    (hu : ∀ c, τ c = u * c → c = 0) {c : A ⊗[R] S}
    (hc : map (.id R A) τ c = (1 ⊗ₜ u) * c) : c = 0 := by
  let f : S →ₗ[R] S := τ.toLinearMap - LinearMap.mulLeft R u
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun c hc ↦
    hu c (sub_eq_zero.1 hc)
  have hmul : (LinearMap.mulLeft R u).lTensor A = LinearMap.mulLeft R ((1 : A) ⊗ₜ[R] u) := by
    rw [LinearMap.mulLeft_tmul, LinearMap.mulLeft_one, LinearMap.lTensor_def]
  refine (injective_iff_map_eq_zero _).1
    (Module.Flat.lTensor_preserves_injective_linearMap (M := A) f hf) c ?_
  rw [LinearMap.lTensor_sub, LinearMap.sub_apply, sub_eq_zero, hmul,
    LinearMap.mulLeft_apply, ← hc, AlgHom.lTensor_toLinearMap_apply]

end Algebra.TensorProduct
