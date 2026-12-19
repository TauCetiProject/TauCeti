/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Schur's lemma for semilinear representations

Let a monoid `G` act by additive maps on two modules over a ring `R`. The kernel and the image of
an equivariant `R`-linear map are invariant submodules. So an equivariant linear map between two
irreducible representations is zero or bijective, and the inverse of a bijective one is equivariant.
The action does not need to commute with the scalars of `R`. In particular the results apply when
`G` acts on `R` too and the action on the modules is semilinear. In that case an equivariant map is
a morphism of semilinear representations.

A representation is irreducible when `⊥` and `⊤` are its only invariant submodules. The statements
take this condition as a hypothesis.

## Main results

* `LinearMap.smul_mem_ker_of_equivariant`, `LinearMap.smul_mem_range_of_equivariant`: the kernel
  and the image of an equivariant map are invariant.
* `LinearMap.bijective_or_eq_zero_of_equivariant`: **Schur's lemma**.
* `LinearEquiv.symm_smul_of_equivariant`: the inverse of an equivariant equivalence is equivariant.

## References

* K. S. Kedlaya, *Local monodromy of p-adic differential equations: an overview* (2005),
  Lemma 4.2.4.
-/

public section

variable {G R M N : Type*} [Monoid G] [Semiring R]
  [AddCommMonoid M] [Module R M] [DistribMulAction G M]
  [AddCommMonoid N] [Module R N] [DistribMulAction G N]

/-- The inverse of an equivariant linear equivalence is equivariant. -/
theorem LinearEquiv.symm_smul_of_equivariant {e : M ≃ₗ[R] N}
    (he : ∀ (g : G) (x : M), e (g • x) = g • e x) (g : G) (y : N) :
    e.symm (g • y) = g • e.symm y := by
  rw [e.symm_apply_eq, he, e.apply_symm_apply]

namespace LinearMap

variable {f : M →ₗ[R] N} (hf : ∀ (g : G) (x : M), f (g • x) = g • f x)
include hf

/-- The kernel of an equivariant linear map is invariant. -/
theorem smul_mem_ker_of_equivariant (g : G) {x : M} (hx : x ∈ ker f) : g • x ∈ ker f := by
  rw [mem_ker] at hx ⊢
  rw [hf, hx, smul_zero]

/-- The image of an equivariant linear map is invariant. -/
theorem smul_mem_range_of_equivariant (g : G) {y : N} (hy : y ∈ range f) : g • y ∈ range f := by
  obtain ⟨x, rfl⟩ := hy
  exact ⟨g • x, hf g x⟩

/-- An equivariant linear map into an irreducible representation is zero or surjective. -/
theorem surjective_or_eq_zero_of_equivariant
    (hN : ∀ W : Submodule R N, (∀ (g : G), ∀ w ∈ W, g • w ∈ W) → W = ⊥ ∨ W = ⊤) :
    Function.Surjective f ∨ f = 0 := by
  rw [← range_eq_top, ← range_eq_bot]
  exact (hN _ fun g _ ↦ smul_mem_range_of_equivariant hf g).symm

end LinearMap

namespace LinearMap

variable {G R M N : Type*} [Monoid G] [Ring R]
  [AddCommGroup M] [Module R M] [DistribMulAction G M]
  [AddCommGroup N] [Module R N] [DistribMulAction G N]
  {f : M →ₗ[R] N} (hf : ∀ (g : G) (x : M), f (g • x) = g • f x)
include hf

/-- An equivariant linear map from an irreducible representation is zero or injective. -/
theorem injective_or_eq_zero_of_equivariant
    (hM : ∀ W : Submodule R M, (∀ (g : G), ∀ w ∈ W, g • w ∈ W) → W = ⊥ ∨ W = ⊤) :
    Function.Injective f ∨ f = 0 := by
  rw [← ker_eq_bot, ← ker_eq_top]
  exact hM _ fun g _ ↦ smul_mem_ker_of_equivariant hf g

/-- **Schur's lemma for semilinear representations.** An equivariant linear map between two
irreducible representations is zero or bijective. -/
theorem bijective_or_eq_zero_of_equivariant
    (hM : ∀ W : Submodule R M, (∀ (g : G), ∀ w ∈ W, g • w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hN : ∀ W : Submodule R N, (∀ (g : G), ∀ w ∈ W, g • w ∈ W) → W = ⊥ ∨ W = ⊤) :
    Function.Bijective f ∨ f = 0 := by
  obtain hinj | h := injective_or_eq_zero_of_equivariant hf hM
  · exact (surjective_or_eq_zero_of_equivariant hf hN).imp_left fun hsurj ↦ ⟨hinj, hsurj⟩
  · exact .inr h

end LinearMap
