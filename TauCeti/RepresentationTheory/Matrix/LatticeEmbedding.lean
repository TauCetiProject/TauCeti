/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Matrix.Lattice

/-!
# The equivariant embedding of a lattice

Let `K` be a commutative algebra over a commutative ring `O`, and `u : G →* Matrix n n O` a
lattice in `r : G →* Matrix n n K` (`MonoidHom.IsLatticeIn`): one `P ∈ GL n K` conjugates every
`r g` to the image of `u g`. Then `x ↦ P x` is an `O`-linear map `Oⁿ → Kⁿ` that carries the
standard basis to a `K`-basis of `Kⁿ` and the action of `u` to that of `r`. Through it, statements
about the representation `r` on `Kⁿ` descend to the lattice.

## Main results

* `MonoidHom.IsLatticeIn.exists_equivariant_embedding`: a lattice gives an `O`-linear map
  `Oⁿ → Kⁿ`, carrying the standard basis to a basis and `u` to `r`, that kills exactly the
  vectors whose entries vanish in `K`.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/New/Congruences/LocalLoss/LocalLattices.lean`,
`New.Selmer.IsLatticeIn.exists_equivariant_embedding`. There `O` is a subring of `ℚ_ℓᵃˡᵍ` and the
map is `ℤ_ℓ`-linear and semilinear over `O`; here `O` and `K` are any commutative rings and the map
is `O`-linear.
-/

public section

open Matrix

variable {G n : Type*} [Fintype n] [DecidableEq n]

namespace MonoidHom

variable {O K : Type*} [CommRing O] [CommRing K] [Algebra O K]

/-- If `u` is a lattice in `r`, there is an `O`-linear map `F : Oⁿ → Kⁿ` carrying the standard
basis to a `K`-basis of `Kⁿ` and the action of `u` to that of `r`. It is `x ↦ P (x)` for the
conjugating matrix `P`, so it kills exactly the vectors whose entries vanish in `K`. -/
theorem IsLatticeIn.exists_equivariant_embedding [Monoid G] {u : G →* Matrix n n O}
    {r : G →* Matrix n n K} (h : u.IsLatticeIn r) :
    ∃ (F : (n → O) →ₗ[O] (n → K)) (b : Module.Basis n K (n → K)),
      (∀ x, F x = 0 ↔ ∀ i, algebraMap O K (x i) = 0) ∧ (∀ i, F (Pi.single i 1) = b i) ∧
        ∀ g x, F (u g *ᵥ x) = r g *ᵥ F x := by
  obtain ⟨P, hP⟩ := isLatticeIn_iff.mp h
  let L : (n → K) ≃ₗ[K] (n → K) := (GeneralLinearGroup.toLin P).toLinearEquiv
  have hL (y : n → K) : L y = P.val *ᵥ y := rfl
  let F : (n → O) →ₗ[O] (n → K) :=
    L.toLinearMap.restrictScalars O ∘ₗ (Algebra.linearMap O K).compLeft n
  have hF (x : n → O) : F x = P.val *ᵥ (algebraMap O K ∘ x) := rfl
  refine ⟨F, (Pi.basisFun K n).map L, fun x ↦ ?_, fun i ↦ ?_, fun g x ↦ ?_⟩
  · rw [show F x = L (algebraMap O K ∘ x) from rfl, LinearEquiv.map_eq_zero_iff, funext_iff]
    rfl
  · rw [Module.Basis.map_apply, Pi.basisFun_apply, hF, hL]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · have hrP : r g * P.val = P.val * (u g).map (algebraMap O K) := by
      rw [← hP g, ← mul_assoc, ← mul_assoc, P.mul_inv, one_mul]
    rw [hF, hF, mulVec_mulVec, hrP, ← mulVec_mulVec]
    congr 1
    funext i
    exact (algebraMap O K).map_mulVec (u g) x i

end MonoidHom
