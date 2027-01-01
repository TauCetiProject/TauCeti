/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.FiniteType

/-!
# Surjective maps between quotients by monic polynomials

For monic `f` and `g` over a commutative ring `R`, the quotients `R[X] ⧸ (f)` and `R[X] ⧸ (g)` are
free `R`-modules of ranks `deg f` and `deg g`. By the Orzech property of commutative rings, a
surjective `R`-algebra map `R[X] ⧸ (f) → R[X] ⧸ (g)` with `deg f ≤ deg g` is therefore bijective.

## Main results

* `AdjoinRoot.bijective_of_surjective_of_natDegree_le`: a surjective algebra map between quotients
  by monic polynomials is bijective if the degree does not drop.
-/

public section

open Polynomial

namespace AdjoinRoot

/-- For monic `f` and `g` with `deg f ≤ deg g`, a surjective `R`-algebra map
`R[X] ⧸ (f) → R[X] ⧸ (g)` is bijective: it is a surjection from a free module of rank `deg f` onto
one of rank `deg g`. -/
theorem bijective_of_surjective_of_natDegree_le {R : Type*} [CommRing R] {f g : R[X]}
    (hf : f.Monic) (hg : g.Monic) (hdeg : f.natDegree ≤ g.natDegree)
    (φ : AdjoinRoot f →ₐ[R] AdjoinRoot g) (hφ : Function.Surjective φ) :
    Function.Bijective φ := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (AdjoinRoot f)
    exact ⟨Function.injective_of_subsingleton _, hφ⟩
  have := hf.finite_adjoinRoot
  have := hg.finite_adjoinRoot
  have := hf.free_adjoinRoot
  have := hg.free_adjoinRoot
  refine OrzechProperty.bijective_of_surjective_of_finrank_le φ.toLinearMap hφ ?_
  rwa [(powerBasis' hf).finrank, (powerBasis' hg).finrank, powerBasis'_dim, powerBasis'_dim]

end AdjoinRoot
