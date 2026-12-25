/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RepresentationTheory.Basic

/-!
# Tensor products of representations over a scalar extension

Let `A` be an algebra over a commutative ring `R`, let `ρ` be an `A`-linear representation of `G` on
`V` and `τ` an `R`-linear representation of `G` on `W`. The diagonal action
`g • (v ⊗ w) = ρ(g) v ⊗ τ(g) w` on `V ⊗[R] W` is `A`-linear for the action of `A` on `V`. For
`A = R` this is Mathlib's `Representation.tprod`.

The case `R = ℤ` twists an abelian group with an action of `G`, such as an ideal class group with
its Galois action, by an `A`-linear representation.

## Main definitions

* `Representation.towerTprod ρ τ`: the diagonal `A`-linear representation on `V ⊗[R] W`.
-/

public section

noncomputable section

open TensorProduct

namespace Representation

variable {R A G V W : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Monoid G]
  [AddCommMonoid V] [Module R V] [Module A V] [IsScalarTower R A V] [AddCommMonoid W] [Module R W]

/-- The diagonal representation `g • (v ⊗ w) = ρ(g) v ⊗ τ(g) w` on `V ⊗[R] W`, for an `A`-linear
representation `ρ` on `V` and an `R`-linear representation `τ` on `W`. It is `A`-linear, for the
action of `A` on `V`. -/
def towerTprod (ρ : Representation A G V) (τ : Representation R G W) :
    Representation A G (V ⊗[R] W) where
  toFun g := AlgebraTensorModule.map (ρ g) (τ g)
  map_one' := by rw [map_one, map_one, AlgebraTensorModule.map_one]
  map_mul' g h := by rw [map_mul, map_mul, AlgebraTensorModule.map_mul]

variable (ρ : Representation A G V) (τ : Representation R G W)

lemma towerTprod_apply (g : G) : towerTprod ρ τ g = AlgebraTensorModule.map (ρ g) (τ g) := (rfl)

@[simp]
lemma towerTprod_apply_tmul (g : G) (v : V) (w : W) :
    towerTprod ρ τ g (v ⊗ₜ w) = ρ g v ⊗ₜ τ g w := (rfl)

/-- The diagonal representation commutes with restriction of the acting monoid. -/
@[simp]
lemma towerTprod_comp {H : Type*} [Monoid H] (f : H →* G) :
    towerTprod (ρ.comp f) (τ.comp f) = (towerTprod ρ τ).comp f := (rfl)

/-- For `A = R` the representation `towerTprod` is Mathlib's `Representation.tprod`. -/
lemma towerTprod_eq_tprod {V : Type*} [AddCommMonoid V] [Module R V] (ρ : Representation R G V) :
    towerTprod ρ τ = ρ.tprod τ :=
  MonoidHom.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ by
    rw [towerTprod_apply_tmul, tprod_apply, TensorProduct.map_tmul]

end Representation
