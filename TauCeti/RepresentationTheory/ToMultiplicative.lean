/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RepresentationTheory.Basic

/-!
# Representations as multiplicative automorphisms

`Representation.toMulAut` views a representation of a group on a module
as an action by automorphisms on its multiplicative type tag. This lets the representation act
on exponents in a group algebra via `MonoidAlgebra.domCongrAut`.

It also gives the semidirect product `Multiplicative M ⋊[ρ.toMulAut] G`. An additive map commuting
with the actions of `G` induces a homomorphism of these, `AddMonoidHom.semidirectProductMap`.
-/

public section

namespace Representation

variable {R G M : Type*} [Semiring R] [Group G] [AddCommMonoid M] [Module R M]

/-- A representation, acting by automorphisms in multiplicative notation: `g` acts on
`Multiplicative M` by `ofAdd m ↦ ofAdd (ρ g m)`. -/
def toMulAut (ρ : Representation R G M) : G →* MulAut (Multiplicative M) where
  toFun g :=
    { toFun m := .ofAdd (ρ g m.toAdd)
      invFun m := .ofAdd (ρ g⁻¹ m.toAdd)
      left_inv m := by simp
      right_inv m := by simp
      map_mul' m n := map_add (ρ g) m.toAdd n.toAdd }
  map_one' := by ext; simp
  -- `simp` reduces the left side to `ofAdd (ρ g (ρ h m.toAdd))`; the right side is the
  -- composite of the two automorphisms just built, which agrees with it by definition.
  map_mul' g h := by ext; simp; rfl

/-- The multiplicative automorphism acts by the representation on the underlying module. -/
@[simp]
theorem toMulAut_apply (ρ : Representation R G M) (g : G) (m : Multiplicative M) :
    toMulAut ρ g m = .ofAdd (ρ g m.toAdd) :=
  (rfl)

/-- The inverse multiplicative automorphism acts by the representation of the inverse element. -/
@[simp]
theorem toMulAut_symm_apply (ρ : Representation R G M) (g : G) (m : Multiplicative M) :
    (toMulAut ρ g).symm m = .ofAdd (ρ g⁻¹ m.toAdd) :=
  (rfl)

/-- A faithful representation acts faithfully by multiplicative automorphisms. -/
theorem toMulAut_injective {ρ : Representation R G M} (hρ : Function.Injective ρ) :
    Function.Injective (toMulAut ρ) := fun g h hgh ↦
  hρ <| LinearMap.ext fun m ↦ by simpa using DFunLike.congr_fun hgh (.ofAdd m)

end Representation

namespace AddMonoidHom

open Multiplicative

variable {R S G M N : Type*} [Semiring R] [Semiring S] [Group G] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {ρ : Representation R G M} {σ : Representation S G N}

/-- An additive map `f : M → N` commuting with the actions of `G` induces a homomorphism
`M ⋊ G → N ⋊ G`, `(m, g) ↦ (f m, g)`. -/
def semidirectProductMap (f : M →+ N) (hf : ∀ g m, f (ρ g m) = σ g (f m)) :
    Multiplicative M ⋊[ρ.toMulAut] G →* Multiplicative N ⋊[σ.toMulAut] G :=
  SemidirectProduct.map f.toMultiplicative (MonoidHom.id G)
    fun g ↦ MonoidHom.ext fun m ↦ toAdd.injective (by simp [hf])

/-- The module component of `f.semidirectProductMap` is the image under `f`. -/
@[simp]
theorem semidirectProductMap_left (f : M →+ N) (hf : ∀ g m, f (ρ g m) = σ g (f m))
    (x : Multiplicative M ⋊[ρ.toMulAut] G) :
    (f.semidirectProductMap hf x).left = ofAdd (f x.left.toAdd) :=
  (rfl)

/-- `f.semidirectProductMap` fixes the group component. -/
@[simp]
theorem semidirectProductMap_right (f : M →+ N) (hf : ∀ g m, f (ρ g m) = σ g (f m))
    (x : Multiplicative M ⋊[ρ.toMulAut] G) : (f.semidirectProductMap hf x).right = x.right :=
  (rfl)

/-- `f.semidirectProductMap` is `f` on the module. -/
@[simp]
theorem semidirectProductMap_inl (f : M →+ N) (hf : ∀ g m, f (ρ g m) = σ g (f m))
    (m : Multiplicative M) :
    f.semidirectProductMap hf (SemidirectProduct.inl m) =
      SemidirectProduct.inl (ofAdd (f m.toAdd)) :=
  SemidirectProduct.map_inl ..

/-- `f.semidirectProductMap` is the identity on the group. -/
@[simp]
theorem semidirectProductMap_inr (f : M →+ N) (hf : ∀ g m, f (ρ g m) = σ g (f m)) (g : G) :
    f.semidirectProductMap hf (SemidirectProduct.inr g) = SemidirectProduct.inr g :=
  SemidirectProduct.map_inr ..

end AddMonoidHom
