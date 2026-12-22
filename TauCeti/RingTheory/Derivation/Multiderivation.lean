/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.LinearAlgebra.Alternating.RestrictScalars

/-!
# Alternating multiderivations

Let `A` be a commutative `R`-algebra and `N` an `A`-module. An `R`-alternating map
`D : A [⋀^ι]→ₗ[R] N` is an *alternating multiderivation* when it satisfies the Leibniz rule in
each argument, `D (…, a b, …) = a • D (…, b, …) + b • D (…, a, …)`. Degree-one multiderivations
are derivations, and in degree two these are the biderivations of Poisson geometry.

## Main definitions

* `AlternatingMap.multiderivations R A N ι`: the `A`-submodule of alternating multiderivations.
* `AlternatingMap.derivationAt`: a multiderivation with all arguments but one fixed, as a
  `Derivation`.

## Main results

* `AlternatingMap.mem_multiderivations_of_leibniz`: as the map is alternating, the Leibniz rule in
  one argument implies it in all of them.
* `AlternatingMap.restrictScalars_compLinearMap_mem_multiderivations`: an `A`-alternating map
  applied to the values of an `R`-linear derivation is a multiderivation. For instance a
  multivector field applied to differentials of functions.
-/

public section

open Function

namespace AlternatingMap

section Submodule

variable (R A N ι : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid N]
  [Module A N] [Module R N] [IsScalarTower R A N]

/-- The alternating multiderivations: the `R`-alternating maps `A [⋀^ι]→ₗ[R] N` satisfying the
Leibniz rule `D (…, a b, …) = a • D (…, b, …) + b • D (…, a, …)` in each argument. They form an
`A`-submodule. -/
def multiderivations : Submodule A (A [⋀^ι]→ₗ[R] N) where
  carrier := {D | ∀ [DecidableEq ι] (v : ι → A) (i : ι) (a b : A),
    D (update v i (a * b)) = a • D (update v i b) + b • D (update v i a)}
  add_mem' {D D'} hD hD' := by
    intro _ v i a b
    simp only [add_apply, hD v i a b, hD' v i a b, smul_add]
    abel
  zero_mem' := by
    intro _ v i a b
    simp
  smul_mem' c D hD := by
    intro _ v i a b
    simp only [smul_apply, hD v i a b, smul_add, smul_comm c a, smul_comm c b]

variable {R A N ι}

theorem mem_multiderivations {D : A [⋀^ι]→ₗ[R] N} :
    D ∈ multiderivations R A N ι ↔ ∀ [DecidableEq ι] (v : ι → A) (i : ι) (a b : A),
      D (update v i (a * b)) = a • D (update v i b) + b • D (update v i a) :=
  Iff.rfl

end Submodule

section DerivationAt

variable {R A N ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCancelCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]

variable (D : A [⋀^ι]→ₗ[R] N) (hD : D ∈ multiderivations R A N ι)

/-- A multiderivation as a derivation in its argument `i`, the other arguments being fixed to those
of `v`. -/
def derivationAt [DecidableEq ι] (v : ι → A) (i : ι) : Derivation R A N :=
  Derivation.mk' (D.toMultilinearMap.toLinearMap v i) fun a b ↦ by
    simpa using mem_multiderivations.1 hD v i a b

@[simp]
theorem derivationAt_apply [DecidableEq ι] (v : ι → A) (i : ι) (a : A) :
    derivationAt D hD v i a = D (update v i a) := by
  simp [derivationAt]

end DerivationAt

section Leibniz

variable {R A N ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommGroup N]
  [Module A N] [Module R N] [IsScalarTower R A N]

/-- **One argument suffices.** An alternating map that satisfies the Leibniz rule in the argument
`i₀` satisfies it in every argument, as the transposition of `i` and `i₀` only changes its sign. -/
theorem mem_multiderivations_of_leibniz [hι : DecidableEq ι] {D : A [⋀^ι]→ₗ[R] N} (i₀ : ι)
    (h : ∀ (v : ι → A) (a b : A),
      D (update v i₀ (a * b)) = a • D (update v i₀ b) + b • D (update v i₀ a)) :
    D ∈ multiderivations R A N ι := by
  rw [mem_multiderivations]
  intro inst v i a b
  -- The Leibniz rule does not depend on the choice of decidable equality on `ι`.
  obtain rfl : inst = hι := Subsingleton.elim _ _
  obtain rfl | hi := eq_or_ne i i₀
  · exact h v a b
  -- Swapping `i` and `i₀` moves the argument `i` to `i₀` and changes the sign of `D`.
  have hswap (c : A) : D (update v i c) = -D (update (v ∘ Equiv.swap i i₀) i₀ c) := by
    have hcomp : update (v ∘ Equiv.swap i i₀) i₀ c = update v i c ∘ Equiv.swap i i₀ := by
      rw [update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_left]
    rw [hcomp, D.map_swap _ hi, neg_neg]
  rw [hswap, hswap, hswap, h, neg_add, smul_neg, smul_neg]

end Leibniz

section Compose

variable {R A P N ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid P] [Module A P] [Module R P] [IsScalarTower R A P]
  [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- An `A`-alternating map applied to the values of a derivation `δ` is an alternating
multiderivation: `(a₁, …, aₖ) ↦ Φ (δ a₁, …, δ aₖ)`. -/
theorem restrictScalars_compLinearMap_mem_multiderivations (Φ : P [⋀^ι]→ₗ[A] N)
    (δ : Derivation R A P) :
    (Φ.restrictScalars R).compLinearMap (δ : A →ₗ[R] P) ∈ multiderivations R A N ι := by
  refine mem_multiderivations.2 fun v i a b ↦ ?_
  have hupd (c : A) : (fun j ↦ δ (update v i c j)) = update (fun j ↦ δ (v j)) i (δ c) := by
    ext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  simp only [compLinearMap_apply, restrictScalars_apply, Derivation.coeFn_coe, hupd,
    Derivation.leibniz, Φ.map_update_add, Φ.map_update_smul]

end Compose

end AlternatingMap
