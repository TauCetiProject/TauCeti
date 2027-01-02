/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct

/-!
# Cancelling base change along a pushout for noncommutative algebras

Let `S'` be the pushout of `R → S` along `R → R'`, as expressed by `Algebra.IsPushout R S R' S'`.
Extending an `R'`-algebra `C` along `R' → S'` is the same as extending the underlying `R`-algebra
along `R → S`: the map `S ⊗[R] C → S' ⊗[R'] C`, `s ⊗ c ↦ s ⊗ c`, is an isomorphism of
`S`-algebras. Mathlib's `Algebra.IsPushout.cancelBaseChangeAlg` is the inverse isomorphism for a
commutative algebra `C`. Here `C` need not be commutative.

## Main definitions

* `Algebra.IsPushout.tensorEquiv R S R' S' C`: the isomorphism `S ⊗[R] C ≃ₐ[S] S' ⊗[R'] C`.
-/

public section

open scoped TensorProduct

namespace Algebra.IsPushout

variable (R S R' S' C : Type*) [CommSemiring R] [CommSemiring S] [CommRing R'] [CommRing S']
  [Algebra R S] [Algebra R R'] [Algebra R' S'] [Algebra R S'] [Algebra S S']
  [IsScalarTower R R' S'] [IsScalarTower R S S'] [IsPushout R S R' S'] [Ring C] [Algebra R C]
  [Algebra R' C] [IsScalarTower R R' C]

/-- If `S'` is the pushout of `S` and `R'` over `R`, then `S ⊗[R] C ≃ S' ⊗[R'] C` for every
`R'`-algebra `C`, by `s ⊗ c ↦ s ⊗ c`. The algebra `C` need not be commutative. -/
noncomputable def tensorEquiv : S ⊗[R] C ≃ₐ[S] S' ⊗[R'] C :=
  AlgEquiv.ofLinearEquiv (cancelBaseChange R S R' S' C).symm
    (LinearMap.map_mul_of_map_mul_tmul (f := (cancelBaseChange R S R' S' C).symm.toLinearMap)
      (by simp))

variable {R S R' S' C}

@[simp]
theorem tensorEquiv_tmul (s : S) (c : C) :
    tensorEquiv R S R' S' C (s ⊗ₜ c) = algebraMap S S' s ⊗ₜ c := by
  simp [tensorEquiv]

@[simp]
theorem tensorEquiv_symm_tmul (s : S) (c : C) :
    (tensorEquiv R S R' S' C).symm (algebraMap S S' s ⊗ₜ c) = s ⊗ₜ c := by
  rw [AlgEquiv.symm_apply_eq, tensorEquiv_tmul]

end Algebra.IsPushout
