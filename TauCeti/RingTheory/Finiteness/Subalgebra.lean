/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# Finiteness of an algebra spanned by products

An `R`-algebra `A` spanned by the products `m * n` of the elements of two finitely generated
`R`-submodules `M` and `N` (that is, with `M * N = ⊤`) is a finite `R`-module, because a product of
finitely generated submodules is finitely generated (`Submodule.FG.mul`). For instance, an algebra
spanned by the products of two finite-dimensional subalgebras is finite-dimensional.

## Main results

* `Module.Finite.of_mul_eq_top`: if `M * N = ⊤` for finitely generated `M` and `N`, then `A` is a
  finite `R`-module.
-/

public section

namespace Module.Finite

/-- An algebra spanned by the products of two finitely generated submodules is a finite module:
if `M` and `N` are finitely generated and `M * N = ⊤`, then `A` is finite over `R`. -/
theorem of_mul_eq_top {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {M N : Submodule R A} (hM : M.FG) (hN : N.FG) (h : M * N = ⊤) : Module.Finite R A :=
  Module.finite_def.mpr (h ▸ hM.mul hN)

end Module.Finite
