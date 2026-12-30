/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Grassmannian
public import TauCeti.Algebra.Category.CommAlgCat.Perfect

/-!
# Grassmannian functors on perfect algebras

Let `R` be a commutative ring and `M` an `R`-module. This file names the restriction of the
Grassmannian functor of `M` to the perfect `R`-algebras of characteristic `p`.

## Main definitions

* `TauCeti.Grassmannian.perfectFunctor p M k`: the Grassmannian functor of an `R`-module `M`,
  restricted to perfect `R`-algebras.
-/

public section

open CategoryTheory CommAlgCat Module.Grassmannian TauCeti.CommAlgCat

universe w v u

namespace TauCeti.Grassmannian

/-- The Grassmannian functor of an `R`-module `M` on perfect algebras: a perfect `R`-algebra `S` of
characteristic `p` goes to the quotients of `S ⊗ M` which are finite projective of rank `k` over
`S`. -/
noncomputable abbrev perfectFunctor (p : ℕ) {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M]
    [Module R M] (k : ℕ) : PerfectFpAlgCat.{w} p R ⥤ Type (max v w) :=
  (isPerfectFpAlgebra.{w} (R := R) p).ι ⋙ functor (R := R) (M := M) k

end TauCeti.Grassmannian
