/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# Finiteness of subalgebras and of an algebra spanned by products

An `R`-algebra `A` spanned by the products `m * n` of the elements of two finitely generated
`R`-submodules `M` and `N` (that is, with `M * N = ⊤`) is a finite `R`-module, because a product of
finitely generated submodules is finitely generated (`Submodule.FG.mul`). For instance, an algebra
spanned by the products of two finite subalgebras is a finite module. Over a field, a subalgebra
contained in a finite-dimensional subalgebra is finite-dimensional.

## Main results

* `Module.Finite.of_mul_eq_top`: if `M * N = ⊤` for finitely generated `M` and `N`, then `A` is a
  finite `R`-module.
* `Module.Finite.of_toSubmodule_mul_eq_top`: an algebra spanned by the products of two finite
  subalgebras is a finite module.
* `Subalgebra.finiteDimensional_of_le`: a subalgebra contained in a finite-dimensional subalgebra
  is finite-dimensional.
-/

public section

namespace Module.Finite

/-- An algebra spanned by the products of two finitely generated submodules is a finite module:
if `M` and `N` are finitely generated and `M * N = ⊤`, then `A` is finite over `R`. -/
theorem of_mul_eq_top {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {M N : Submodule R A} (hM : M.FG) (hN : N.FG) (h : M * N = ⊤) : Module.Finite R A :=
  Module.finite_def.mpr (h ▸ hM.mul hN)

/-- An algebra spanned by the products of two finite subalgebras is a finite module: if `S` and
`T` are finite over `R` and `toSubmodule S * toSubmodule T = ⊤`, then `A` is finite over `R`. -/
theorem of_toSubmodule_mul_eq_top {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {S T : Subalgebra R A} [Module.Finite R S] [Module.Finite R T]
    (h : Subalgebra.toSubmodule S * Subalgebra.toSubmodule T = ⊤) : Module.Finite R A :=
  -- The carrier types `↥(toSubmodule S)` and `↥S` agree by definition, so the instances on `S`
  -- and `T` are the finiteness of `toSubmodule S` and `toSubmodule T`.
  of_mul_eq_top (iff_fg.mp ‹Module.Finite R S›) (iff_fg.mp ‹Module.Finite R T›) h

end Module.Finite

namespace Subalgebra

/-- A subalgebra contained in a finite-dimensional subalgebra is finite-dimensional. -/
theorem finiteDimensional_of_le {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {S T : Subalgebra K A} [FiniteDimensional K T] (h : S ≤ T) : FiniteDimensional K S :=
  -- The carrier types `↥(toSubmodule T)` and `↥T` agree by definition, so the instance on `T` is
  -- the finite-dimensionality of `toSubmodule T`.
  Submodule.finiteDimensional_of_le (S₁ := toSubmodule S) (S₂ := toSubmodule T) h

end Subalgebra
