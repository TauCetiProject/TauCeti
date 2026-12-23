/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Kernels of base changes of a surjection

Let `i : M → M'` and `j : N → N'` exhibit `M'` and `N'` as base changes of `M` and `N` along a map
of commutative rings `R → A`, and let `p' : M' → N'` be an `A`-linear map extending a surjection
`p : M → N`, in the sense that `p' ∘ i = j ∘ p`. Since `A ⊗[R] -` is right exact, the kernel of
`p'` is the extension of scalars of the kernel of `p`: it is spanned over `A` by the image of the
kernel of `p` (`IsBaseChange.ker_eq_span_image_ker_of_surjective`).

This is the form in which kernels of quotient maps of quasi-coherent sheaves are compared along a
morphism of schemes: sections of a pullback over an affine open inside the inverse image of an
affine open are a base change of the sections over that affine open, but not definitionally a
tensor product.
-/

public section

namespace IsBaseChange

variable {R A M M' N N' : Type*} [CommRing R] [CommSemiring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommMonoid M'] [Module R M'] [Module A M']
  [IsScalarTower R A M'] [AddCommGroup N] [Module R N] [AddCommMonoid N'] [Module R N']
  [Module A N'] [IsScalarTower R A N'] {i : M →ₗ[R] M'} {j : N →ₗ[R] N'}

/-- **Kernels of base changes of a surjection.** Let `i : M → M'` and `j : N → N'` be base changes
along `R → A`, and let `p' : M' → N'` be an `A`-linear map extending a surjection `p : M → N`, in
the sense that `p' ∘ i = j ∘ p`. Then the kernel of `p'` is spanned over `A` by the image of the
kernel of `p`. -/
theorem ker_eq_span_image_ker_of_surjective (hi : IsBaseChange A i) (hj : IsBaseChange A j)
    {p : M →ₗ[R] N} (hp : Function.Surjective p) (p' : M' →ₗ[A] N')
    (h : ∀ m, p' (i m) = j (p m)) :
    LinearMap.ker p' = Submodule.span A (i '' LinearMap.ker p) := by
  -- `A` is a ring because it is an algebra over the ring `R`.
  let := Algebra.semiringToRing (A := A) R
  -- Under `A ⊗[R] M ≃ M'` and `A ⊗[R] N ≃ N'`, the map `p'` is the base change of `p`.
  have key : p' ∘ₗ hi.equiv.toLinearMap = hj.equiv.toLinearMap ∘ₗ p.baseChange A := by
    ext m
    simp [h]
  have hker : LinearMap.ker (p' ∘ₗ hi.equiv.toLinearMap) = (LinearMap.ker p).baseChange A := by
    rw [key, LinearMap.ker_comp_of_ker_eq_bot _ (LinearEquiv.ker _),
      LinearMap.ker_baseChange_of_surjective A p hp]
  rw [hi.span_image_eq_map_baseChange, ← hker, LinearMap.ker_comp,
    Submodule.map_comap_eq_of_surjective hi.equiv.surjective]

end IsBaseChange
