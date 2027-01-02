/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
import TauCeti.RepresentationTheory.HeckeAlgebra.CoinducedCharacter

/-!
# The degree homomorphism on Hecke functions

Let `K` be a subgroup of a group `G` and `A` a commutative semiring. The sum of a Hecke function
over the left cosets of `K` is an algebra homomorphism from the algebra `𝓗(G, K; A)` of Hecke
functions to `A`, the *degree*. It is the character by which this algebra acts on the trivial
representation. The degree of the indicator of `K g K` is the number `[K : K ∩ g K g⁻¹]` of left
cosets of `K` in `K g K`. The subgroup `K` need not be commensurated by `G`.

The comparison with the degree homomorphism of the double-coset Hecke ring is in
`TauCeti.RepresentationTheory.HeckeAlgebra.HeckeRing`.

## Main definitions

* `Subgroup.HeckeFunctionAlgebra.deg K A`: the degree homomorphism `𝓗(G, K; A) →ₐ[A] A`.

## Main results

* `Subgroup.HeckeFunctionAlgebra.deg_apply`: the degree of `f` is `∑ q ∈ G ⧸ K, f q`.
* `Subgroup.HeckeFunctionAlgebra.deg_indicatorDoubleCoset`: the degree of the indicator of `K g K`
  is the number of left cosets in `K g K`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Chapter 3, §3.1.
-/

public section

noncomputable section

open scoped Pointwise

namespace Subgroup.HeckeFunctionAlgebra

variable {G : Type*} [Group G] (K : Subgroup G) (A : Type*) [CommSemiring A]

/-- **The degree homomorphism** on Hecke functions: the sum over the left cosets of `K`. It is the
character of the algebra of Hecke functions on the trivial representation. It sends the indicator
of `K g K` to the number of left cosets in `K g K`. -/
def deg : K.HeckeFunctionAlgebra A →ₐ[A] A :=
  (Representation.trivial A (⊤ : Subgroup G) A).coindHeckeCharacter
    (fun g ↦ ⟨g, mem_top g, 1, one_mem K, (mul_one g).symm⟩) fun _ _ ↦ by ext; simp

variable {K A}

/-- The degree of a Hecke function is its sum over the left cosets of `K`. -/
theorem deg_apply (f : K.HeckeFunctionAlgebra A) : deg K A f = ∑ᶠ q : G ⧸ K, f q.out := by
  rw [deg, Representation.coindHeckeCharacter_eq_finsum]
  refine finsum_congr fun q ↦ ?_
  simpa using congrArg (f q.out * ·) <|
    (Representation.trivial A (⊤ : Subgroup G) A).coindSphericalEquiv_symm_apply_mul
      _ (fun _ _ ↦ by ext; simp) 1 ⟨q.out, mem_top _⟩ (one_mem K)

/-- The degree of the indicator of `K g K` is the number `[K : K ∩ g K g⁻¹]` of left cosets in
`K g K`. -/
@[simp]
theorem deg_indicatorDoubleCoset (g : G) [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] :
    deg K A (indicatorDoubleCoset K A g) = ((ConjAct.toConjAct g • K).relIndex K : A) := by
  rw [deg_apply, finsum_indicatorDoubleCoset_out]

end Subgroup.HeckeFunctionAlgebra
