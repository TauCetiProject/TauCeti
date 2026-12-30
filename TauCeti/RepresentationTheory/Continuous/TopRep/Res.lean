/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.TopRep

/-!
# Iterated restriction of topological representations

This file supplements Mathlib's restriction `TopRep.res φ` of a topological representation along a
monoid homomorphism `φ` with its behaviour under composition: restricting along `φ` and then along
`ψ` is restricting along `φ.comp ψ`, restricting along the identity does nothing, and so restricting
along a group isomorphism and then along its inverse gives the representation back. The topological
module underlying `TopRep.res φ X` is that of `X`, so it is discrete when that of `X` is.

## Main results

* `TopRep.res_res`: `Res_ψ (Res_φ X) = Res_{φ ∘ ψ} X`.
* `TopRep.res_id`: `Res_id X = X`.
* `TopRep.res_symm_res`: `Res_{e⁻¹} (Res_e X) = X` for `e : H ≃* G`.
* `TopRep.discreteTopology_res`: `Res_φ X` is discrete when `X` is.
-/

public section

namespace TopRep

variable {k G H K : Type*} [Ring k] [TopologicalSpace k] [Group G] [Group H] [Monoid K]

/-- Restricting along `φ` and then along `ψ` is restricting along the composite `φ.comp ψ`. -/
@[simp]
theorem res_res (φ : H →* G) (ψ : K →* H) (X : TopRep k G) :
    res ψ (res φ X) = res (φ.comp ψ) X :=
  rfl

/-- Restricting along the identity gives back the representation. -/
@[simp]
theorem res_id (X : TopRep k G) : res (MonoidHom.id G) X = X :=
  rfl

-- Not `@[simp]`: `simp` already proves it from `res_res`,
-- `MulEquiv.toMonoidHom_comp_toMonoidHom_symm` and `res_id`.
/-- Restricting along `e : H ≃* G` and then along `e⁻¹` gives back the representation. -/
theorem res_symm_res (e : H ≃* G) (X : TopRep k G) :
    res e.symm.toMonoidHom (res e.toMonoidHom X) = X := by
  simp

/-- The restriction of a discrete representation is discrete. -/
instance discreteTopology_res (φ : H →* G) (X : TopRep k G) [DiscreteTopology X.V] :
    DiscreteTopology (res φ X).V :=
  -- the underlying module of `res φ X` is that of `X`, by definition
  inferInstanceAs (DiscreteTopology X.V)

end TopRep
