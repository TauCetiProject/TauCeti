/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.RestrictScalars
public import Mathlib.RepresentationTheory.Intertwining

/-!
# A representation over its own endomorphism ring

Let `ρ` be a representation of a monoid `G` on a `k`-module `V`. The ring
`IntertwiningMap ρ ρ` of equivariant endomorphisms acts on `V` by evaluation, `f • v = f v`, just
as `Module.End k V` does (`Module.End.applyModule`). Every operator `ρ g` commutes with this action,
so `ρ` is also a representation of `G` over `IntertwiningMap ρ ρ`, and restricting its scalars back
to `k` recovers `ρ`.

This is of most use for an irreducible representation over a field `k` whose endomorphism ring `E`
is a finite extension field of `k`: over `E` the representation has only scalar endomorphisms.

## Main definitions

* `Representation.IntertwiningMap.instModuleSelf`: the action of `IntertwiningMap ρ ρ` on `V`.
* `Representation.overEnd`: the representation `ρ` over the ring `IntertwiningMap ρ ρ`.

## Main results

* `Representation.restrictScalars_overEnd`: restricting the scalars of `ρ.overEnd` to `k` gives `ρ`.
-/

public section

namespace Representation

variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  {ρ : Representation k G V}

namespace IntertwiningMap

/-- The tautological action of the equivariant endomorphisms of `ρ` on the space of `ρ`, by
`f • v = f v`. This is the equivariant analogue of `Module.End.applyModule`. -/
instance instModuleSelf : Module (IntertwiningMap ρ ρ) V where
  smul f v := f v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero f := map_zero f
  smul_add f := map_add f
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

/-- An equivariant endomorphism acts on a vector by evaluation. -/
@[simp]
theorem smul_def (f : IntertwiningMap ρ ρ) (v : V) : f • v = f v :=
  rfl

/-- The action of `k` on `V` factors through the scalar endomorphisms. -/
instance instIsScalarTowerSelf : IsScalarTower k (IntertwiningMap ρ ρ) V where
  smul_assoc _ _ _ := rfl

/-- Equivariant endomorphisms commute with the scalars of `k`. -/
instance instSMulCommClassSelf : SMulCommClass (IntertwiningMap ρ ρ) k V where
  smul_comm f c v := map_smul f c v

end IntertwiningMap

variable (ρ) in
/-- The representation `ρ` over the ring `IntertwiningMap ρ ρ` of its own endomorphisms, acting on
`V` by evaluation. The operators are those of `ρ`. -/
def overEnd : Representation (IntertwiningMap ρ ρ) G V where
  toFun g :=
    { __ := (ρ g).toAddMonoidHom
      map_smul' f v := (f.isIntertwining _ _ g v).symm }
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

/-- The operators of `ρ.overEnd` are those of `ρ`. -/
@[simp]
theorem overEnd_apply (g : G) (v : V) : ρ.overEnd g v = ρ g v :=
  (rfl)

/-- Restricting the scalars of `ρ.overEnd` back to `k` recovers `ρ`. -/
@[simp]
theorem restrictScalars_overEnd : ρ.overEnd.restrictScalars k = ρ := by
  ext; simp

end Representation
