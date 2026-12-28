/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Matrix.Lattice.Basic
import TauCeti.Algebra.Group.Pi.Lemmas

/-!
# Equivariant linear maps from lattices

Let `K` be a commutative algebra over a commutative ring `O`, and `u : G →* Matrix n n O` a
lattice in `r : G →* Matrix n n K` (`MonoidHom.IsLatticeIn`): one `P ∈ GL n K` conjugates every
`r g` to the image of `u g`. Then `x ↦ P x` is an `O`-linear map `Oⁿ → Kⁿ` that carries the
standard basis to a `K`-basis of `Kⁿ` and the action of `u` to that of `r`. Its kernel consists of
the vectors whose entries vanish in `K`; when `algebraMap O K` is injective it is injective, and
identifies the lattice `Oⁿ` with its image in `Kⁿ`, compatibly with the actions.

## Main results

* `MonoidHom.IsLatticeIn.exists_equivariant_linearMap`: a lattice gives an `O`-linear map
  `Oⁿ → Kⁿ`, carrying the standard basis to a basis and `u` to `r`, that kills exactly the
  vectors whose entries vanish in `K`.
* `MonoidHom.IsLatticeIn.exists_equivariant_embedding`: if `algebraMap O K` is injective, this
  map is injective.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/New/Congruences/LocalLoss/LocalLattices.lean`,
`New.Selmer.IsLatticeIn.exists_equivariant_embedding`. There `O` is a subring of `ℚ_ℓᵃˡᵍ` and the
map is `ℤ_ℓ`-linear and semilinear over `O`; here `O` and `K` are any commutative rings, the map
is `O`-linear, and the general statement describes its kernel.
-/

public section

open Matrix

variable {G n : Type*} [Fintype n] [DecidableEq n]

namespace MonoidHom

variable {O K : Type*} [CommRing O] [CommRing K] [Algebra O K]

/-- If `u` is a lattice in `r`, there is an `O`-linear map `F : Oⁿ → Kⁿ` carrying the standard
basis to a `K`-basis of `Kⁿ` and the action of `u` to that of `r`. It is `x ↦ P (x)` for the
conjugating matrix `P`, so it kills exactly the vectors whose entries vanish in `K`. -/
theorem IsLatticeIn.exists_equivariant_linearMap [Monoid G] {u : G →* Matrix n n O}
    {r : G →* Matrix n n K} (h : u.IsLatticeIn r) :
    ∃ (F : (n → O) →ₗ[O] (n → K)) (b : Module.Basis n K (n → K)),
      (∀ x, F x = 0 ↔ ∀ i, algebraMap O K (x i) = 0) ∧ (∀ i, F (Pi.single i 1) = b i) ∧
        ∀ g x, F (u g *ᵥ x) = r g *ᵥ F x := by
  obtain ⟨P, hP⟩ := isLatticeIn_iff.mp h
  let L : (n → K) ≃ₗ[K] (n → K) := (GeneralLinearGroup.toLin P).toLinearEquiv
  have hL (y : n → K) : L y = P.val *ᵥ y := by simp [L]
  let F : (n → O) →ₗ[O] (n → K) :=
    L.toLinearMap.restrictScalars O ∘ₗ (Algebra.linearMap O K).compLeft n
  -- `compLeft` applies `algebraMap O K` coordinatewise, by definition.
  have hF (x : n → O) : F x = L (algebraMap O K ∘ x) := by
    simp only [F, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearEquiv.coe_toLinearMap]
    rfl
  refine ⟨F, (Pi.basisFun K n).map L, fun x ↦ ?_, fun i ↦ ?_, fun g x ↦ ?_⟩
  · rw [hF, LinearEquiv.map_eq_zero_iff, funext_iff]
    simp only [Function.comp_apply, Pi.zero_apply]
  · rw [Module.Basis.map_apply, Pi.basisFun_apply, hF, TauCeti.map_comp_single, map_one]
  · have hrP : r g * P.val = P.val * (u g).map (algebraMap O K) := by
      rw [← Units.inv_mul_eq_iff_eq_mul P, ← mul_assoc]
      exact hP g
    rw [hF, hF, hL, hL, mulVec_mulVec, hrP, ← mulVec_mulVec]
    congr 1
    funext i
    exact (algebraMap O K).map_mulVec (u g) x i

/-- If `u` is a lattice in `r` and `algebraMap O K` is injective, there is an injective `O`-linear
map `Oⁿ → Kⁿ` carrying the standard basis to a `K`-basis of `Kⁿ` and the action of `u` to that of
`r`. -/
theorem IsLatticeIn.exists_equivariant_embedding [Monoid G] {u : G →* Matrix n n O}
    {r : G →* Matrix n n K} (h : u.IsLatticeIn r) (hO : Function.Injective (algebraMap O K)) :
    ∃ (F : (n → O) →ₗ[O] (n → K)) (b : Module.Basis n K (n → K)), Function.Injective F ∧
      (∀ i, F (Pi.single i 1) = b i) ∧ ∀ g x, F (u g *ᵥ x) = r g *ᵥ F x := by
  obtain ⟨F, b, hker, hb, hF⟩ := h.exists_equivariant_linearMap
  refine ⟨F, b, (injective_iff_map_eq_zero F).2 fun x hx ↦ funext fun i ↦ ?_, hb, hF⟩
  exact hO (((hker x).1 hx i).trans (map_zero _).symm)

end MonoidHom
