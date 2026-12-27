/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.RingTheory.Flat.Amitsur.Basic

/-!
# Descent of linear maps along a faithfully flat algebra

Let `S` be a faithfully flat `R`-algebra and let `M` and `N` be `R`-modules. The scalar extension
`S ⊗[R] N` has the canonical descent datum `S ⊗[R] N → S ⊗[R] (S ⊗[R] N)`, `s ⊗ n ↦ s ⊗ (1 ⊗ n)`.
An `S`-linear map `S ⊗[R] M → S ⊗[R] N` is the scalar extension of an `R`-linear map `M → N`
exactly when it is compatible with these descent data.

## Main results

* `LinearMap.exists_baseChange_eq_iff`: the criterion. The `R`-linear map is unique by
  `LinearMap.baseChange_injective`.

## References

* The Stacks Project, Chapter *Descent*, Section *Descent for modules*.
-/

public section

open scoped TensorProduct

variable {R S M N : Type*} [CommRing R] [Ring S] [Algebra R S] [Module.FaithfullyFlat R S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- **Descent of linear maps.** For `S` faithfully flat over `R`, an `S`-linear map
`g : S ⊗[R] M → S ⊗[R] N` is the scalar extension of an `R`-linear map exactly when the elements
`g (1 ⊗ m)` have the same image under the two insertions of `1` into `S ⊗[R] (S ⊗[R] N)`. -/
theorem LinearMap.exists_baseChange_eq_iff {g : S ⊗[R] M →ₗ[S] S ⊗[R] N} :
    (∃ f : M →ₗ[R] N, f.baseChange S = g) ↔
      ∀ m, (TensorProduct.mk R S N 1).lTensor S (g (1 ⊗ₜ m)) = 1 ⊗ₜ g (1 ⊗ₜ m) := by
  -- Over a ring `N` is an additive group, as the exactness of the Amitsur sequence needs.
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨f, rfl⟩ m
    simp
  · have hg (m : M) : g (1 ⊗ₜ m) ∈ LinearMap.range (TensorProduct.mk R S N 1) := by
      refine (Module.FaithfullyFlat.exact_mk_one_lTensor_sub_mk_one S N _).1 ?_
      rw [TauCeti.Amitsur.d₀_def, LinearMap.sub_apply, h m, TensorProduct.mk_apply, sub_self]
    have hg' (m : M) : (g.restrictScalars R ∘ₗ TensorProduct.mk R S M 1) m ∈
        LinearMap.range (TensorProduct.mk R S N 1) := hg m
    have hi : Function.Injective (TensorProduct.mk R S N 1) := fun x y hxy ↦ by
      rw [← sub_eq_zero]
      refine (Module.FaithfullyFlat.one_tmul_eq_zero_iff R N (A := S) (x - y)).1 ?_
      rw [TensorProduct.tmul_sub, sub_eq_zero]
      exact hxy
    refine ⟨LinearMap.codRestrictOfInjective _ _ hi hg', ?_⟩
    ext m
    simpa [-LinearMap.codRestrictOfInjective_comp_apply] using
      LinearMap.codRestrictOfInjective_comp_apply _ _ hi hg' m
