/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Adic completions of endomorphisms and of maps divisible by the ideal

Let `I` be an ideal of a commutative ring `R`. Mathlib's `AdicCompletion.map I` sends a linear map
`f : M →ₗ[R] N` to its `I`-adic completion, linearly in `f` and compatibly with composition and
identities. On endomorphisms it is therefore a ring homomorphism `AdicCompletion.mapEnd I M` from
`Module.End R M` to `Module.End (AdicCompletion I R) (AdicCompletion I M)`. This is what lets
inverses of endomorphisms, such as `Ring.inverse (1 + T)`, pass to completions
(`IsUnit.map_ringInverse`).

A linear map whose values lie in `I • ⊤` keeps this property after completion, when `I` is finitely
generated (`AdicCompletion.map_apply_mem_smul_top`): the submodule `I • ⊤` of
`AdicCompletion I N` is the kernel of the reduction modulo `I`, by Mathlib's
`AdicCompletion.pow_smul_top_eq_ker_eval`.

## Main definitions

* `AdicCompletion.mapEnd`: `AdicCompletion.map` as a ring homomorphism on endomorphisms.

## Main results

* `AdicCompletion.map_add_comp_map_add`: completion preserves perturbations `g` of `f`, those
  with `(f + g)² = f²`.
* `AdicCompletion.map_apply_mem_smul_top`: completion preserves maps with values in `I • ⊤`, for
  finitely generated `I`.
-/

public section

namespace AdicCompletion

variable {R : Type*} [CommRing R] (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- The `I`-adic completion of endomorphisms, `AdicCompletion.map I`, as a ring homomorphism. -/
noncomputable def mapEnd :
    Module.End R M →+* Module.End (AdicCompletion I R) (AdicCompletion I M) where
  toFun := map I
  map_one' := map_id I M
  map_mul' f g := (map_comp I g f).symm
  map_zero' := map_zero I
  map_add' := _root_.map_add (map I)

@[simp]
theorem mapEnd_apply (f : Module.End R M) : mapEnd I M f = map I f := (rfl)

variable {M} in
/-- If `g` is a perturbation of `f`, in the sense that `(f + g)² = f²`, then the completion of `g`
is a perturbation of the completion of `f`. -/
theorem map_add_comp_map_add {f g : Module.End R M} (h : (f + g) ∘ₗ (f + g) = f ∘ₗ f) :
    (map I f + map I g) ∘ₗ (map I f + map I g) = map I f ∘ₗ map I f := by
  rw [← _root_.map_add, map_comp, h, map_comp]

variable {I M}

/-- **Completion preserves divisibility by `I`.** If `I` is finitely generated and `f` takes its
values in `I • ⊤`, then so does its completion `AdicCompletion.map I f`. -/
theorem map_apply_mem_smul_top (hI : I.FG) {f : M →ₗ[R] N}
    (hf : ∀ x, f x ∈ I • (⊤ : Submodule R N)) (y : AdicCompletion I M) :
    map I f y ∈ I • (⊤ : Submodule R (AdicCompletion I N)) := by
  have h1 : (I • ⊤ : Submodule R (AdicCompletion I N)) = I ^ 1 • ⊤ := by rw [pow_one]
  rw [h1, pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, eval_apply, map_val_apply]
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (y.val 1)
  rw [← hx, LinearMap.reduceModIdeal_apply, Submodule.Quotient.mk_eq_zero, pow_one]
  exact hf x

end AdicCompletion
