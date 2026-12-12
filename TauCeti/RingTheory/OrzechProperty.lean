/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.OrzechProperty

/-!
# Kernels of surjections onto quotients over rings with the Orzech property

Over a ring with the Orzech property, a surjective endomorphism of a finitely generated module is
injective. This file records the form of that fact used to identify kernels: if a surjection
`φ : X ↠ P` onto a finitely generated module kills a submodule `L`, and `P` is abstractly isomorphic
to `X ⧸ L`, then the kernel of `φ` is exactly `L`.

## Main results

* `OrzechProperty.ker_eq_of_surjective`: a surjection `X ↠ P ≅ X ⧸ L` whose kernel contains `L`
  has kernel `L`.

## References

* [Stacks Project, Tag 05G8](https://stacks.math.columbia.edu/tag/05G8)
-/

public section

/-- A surjection `φ : X ↠ P` onto a finite module over a ring with the Orzech property, whose
kernel contains `L` and whose target is isomorphic to `X ⧸ L`, has kernel exactly `L`. -/
theorem OrzechProperty.ker_eq_of_surjective {R : Type*} [Ring R] [OrzechProperty R]
    {X P : Type*} [AddCommGroup X] [Module R X] [AddCommGroup P] [Module R P] [Module.Finite R P]
    {L : Submodule R X} {φ : X →ₗ[R] P} (hφ : Function.Surjective φ) (hL : L ≤ LinearMap.ker φ)
    (e : P ≃ₗ[R] X ⧸ L) : LinearMap.ker φ = L := by
  refine le_antisymm (fun x hx ↦ ?_) hL
  have hinj : Function.Injective (L.liftQ φ hL) :=
    injective_of_surjective_of_injective e.symm.toLinearMap _ e.symm.injective
      (by rw [← LinearMap.range_eq_top, Submodule.range_liftQ, LinearMap.range_eq_top]; exact hφ)
  rw [← Submodule.Quotient.mk_eq_zero]
  exact hinj (by simpa using hx)
