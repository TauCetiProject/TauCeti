/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps
import TauCeti.RingTheory.GradedAlgebra.Cotangent
import TauCeti.RingTheory.GradedAlgebra.Degree.Filtration
import TauCeti.RingTheory.Kaehler.Conormal

/-!
# Isomorphisms onto formally smooth graded algebras

A homomorphism `A → B` of `ℕ`-graded commutative `R`-algebras, with `B` formally smooth over `R`,
is bijective if it is so in degree zero and on the cotangent spaces `A₊ ⧸ A₊ ^ 2` of the irrelevant
ideals. No finiteness hypothesis is needed.

Surjectivity is the graded Nakayama lemma, and does not use smoothness. The kernel then lies in
`A₊ ^ 2`, and the powers of `A₊` have zero intersection. So
`AlgHom.injective_of_ker_le_sq_of_iInf_pow_eq_bot` gives injectivity.

## Main results

* `GradedAlgHom.bijective_of_bijective_mapCotangent`: the criterion.
-/

public section

open DirectSum HomogeneousIdeal

variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {ℬ : ℕ → Submodule R B} [GradedAlgebra ℬ]

/-- A homomorphism of `ℕ`-graded `R`-algebras with formally smooth target is bijective if it is
bijective in degree zero and on the cotangent spaces of the irrelevant ideals. -/
theorem GradedAlgHom.bijective_of_bijective_mapCotangent [Algebra.FormallySmooth R B]
    (φ : 𝒜 →ₐᵍ[R] ℬ) (h₀ : Set.BijOn φ (𝒜 0) (ℬ 0))
    (h : Function.Bijective ((irrelevant 𝒜).toIdeal.mapCotangent (irrelevant ℬ).toIdeal
      (φ : A →ₐ[R] B) (toIdeal_irrelevant_le_comap _ φ.map_mem))) : Function.Bijective φ := by
  have hsurj : Function.Surjective φ :=
    φ.surjective_of_surjective_mapCotangent h₀.surjOn h.surjective
  have hker : RingHom.ker ((φ : A →ₐ[R] B) : A →+* B) ≤ (irrelevant 𝒜).toIdeal ^ 2 := by
    intro x hx
    rw [RingHom.mem_ker, RingHom.coe_coe, GradedAlgHom.coe_toAlgHom] at hx
    have hx₀ : x ∈ (irrelevant 𝒜).toIdeal := by
      rw [HomogeneousIdeal.mem_iff, mem_irrelevant_iff, GradedRing.proj_apply]
      refine h₀.injOn (SetLike.coe_mem _) (zero_mem _) ?_
      rw [map_directSumDecompose 𝒜 ℬ, hx, decompose_zero,
        DirectSum.zero_apply, ZeroMemClass.coe_zero, map_zero]
    rw [← (irrelevant 𝒜).toIdeal.toCotangent_eq_zero ⟨x, hx₀⟩]
    refine h.injective ?_
    rw [map_zero, Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq_zero]
    simp [hx]
  exact ⟨(φ : A →ₐ[R] B).injective_of_ker_le_sq_of_iInf_pow_eq_bot hsurj hker
    (TauCeti.GradedAlgebra.iInf_irrelevant_pow_eq_bot 𝒜 (Nat.castAddMonoidHom ℤ) (by simp)), hsurj⟩
