/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Semilinear.Conj
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

/-!
# Twisting a semilinear action by a cocycle with values in linear automorphisms

Let a group `G` act on a semiring `L`, and semilinearly on an `L`-module `V`. Then `G` acts on
the group `V ≃ₗ[L] V` by conjugation, through the scoped instance
`LinearEquiv.conjMulDistribMulAction`. A cocycle `f` of `G` with values in `V ≃ₗ[L] V` twists the
action of `G` on `V`: the element `g` sends `v` to `f g (g • v)`.

The twisted space is the one-field structure `f.Twist` around `V`, so that `V` keeps its own
action of `G`. It is `V` again as an `L`-module, through `f.toTwist`, and the twisted action is
again semilinear.

## Main definitions

* `TauCeti.NonabelianH1.Cocycle.Twist`: the space `V` with the action twisted by a cocycle.
* `TauCeti.NonabelianH1.Cocycle.toTwist`: the `L`-linear equivalence between `V` and `f.Twist`.
-/

public section

open scoped LinearEquiv

namespace TauCeti.NonabelianH1.Cocycle

section Twist

variable {G L V : Type*} [Group G] [Semiring L] [MulAction G L]
  [AddCommMonoid V] [Module L V] [DistribMulAction G V] [SMulDistribClass G L V]
  [TopologicalSpace G] [TopologicalSpace (V ≃ₗ[L] V)]

/-- The space `V` with the action of `G` twisted by a cocycle `f` with values in `V ≃ₗ[L] V`. It is
a one-field structure around `V`, so that `V` keeps its own action of `G`. Use `toTwist` to pass
between `V` and `f.Twist`. -/
structure Twist (f : Cocycle G (V ≃ₗ[L] V)) where
  /-- The element of `f.Twist` with underlying vector `v`. -/
  ofVec ::
  /-- The underlying vector of an element of `f.Twist`. -/
  vec : V

variable (f : Cocycle G (V ≃ₗ[L] V))

/-- The bijection between `f.Twist` and `V`. All structure on `f.Twist` comes from it. Use
`f.toTwist` in place of it: the instances need a public declaration. -/
def equivTwist : f.Twist ≃ V where
  toFun := Twist.vec
  invFun := Twist.ofVec
  left_inv _ := by simp
  right_inv _ := by simp

/-- The bijection `f.equivTwist` sends an element of `f.Twist` to its underlying vector. -/
@[simp]
theorem equivTwist_apply (w : f.Twist) : f.equivTwist w = w.vec := (rfl)

/-- The inverse of `f.equivTwist` sends `v` to the element of `f.Twist` with underlying vector
`v`. -/
@[simp]
theorem equivTwist_symm_apply (v : V) : f.equivTwist.symm v = Twist.ofVec v := (rfl)

/-- The additive monoid of `f.Twist` is that of `V`. -/
instance : AddCommMonoid f.Twist := f.equivTwist.addCommMonoid

/-- The additive group of `f.Twist` is that of `V`. -/
instance {V : Type*} [AddCommGroup V] [Module L V] [DistribMulAction G V] [SMulDistribClass G L V]
    [TopologicalSpace (V ≃ₗ[L] V)] (f : Cocycle G (V ≃ₗ[L] V)) : AddCommGroup f.Twist :=
  f.equivTwist.addCommGroup

/-- The `L`-module structure of `f.Twist` is that of `V`. -/
instance : Module L f.Twist := f.equivTwist.addEquiv.module L

/-- `f.Twist` is `V` again as an `L`-module: only the action of `G` is new. -/
def toTwist : V ≃ₗ[L] f.Twist := (f.equivTwist.addEquiv.linearEquiv L).symm

/-- The underlying vector of `f.toTwist v` is `v`. -/
@[simp]
theorem vec_toTwist (v : V) : (f.toTwist v).vec = v := by
  rw [toTwist, AddEquiv.linearEquiv_symm_apply, Equiv.addEquiv_symm_apply]
  simp

/-- The inverse of `f.toTwist` sends an element of `f.Twist` to its underlying vector. -/
@[simp]
theorem toTwist_symm_apply (w : f.Twist) : f.toTwist.symm w = w.vec := by
  rw [← f.vec_toTwist (f.toTwist.symm w), LinearEquiv.apply_symm_apply]

/-- The element `f.toTwist w.vec` is `w`. -/
@[simp]
theorem toTwist_vec (w : f.Twist) : f.toTwist w.vec = w := by
  rw [← toTwist_symm_apply, LinearEquiv.apply_symm_apply]

/-- The twisted action: the element `g` sends `v` to `f g (g • v)`. -/
instance : SMul G f.Twist where
  smul g w := f.toTwist (f g (g • w.vec))

/-- In the twisted action, the element `g` sends `v` to `f g (g • v)`. -/
@[simp]
theorem smul_toTwist (g : G) (v : V) : g • f.toTwist v = f.toTwist (f g (g • v)) :=
  congrArg (fun w ↦ f.toTwist (f g (g • w))) (f.vec_toTwist v)

/-- In the twisted action, the underlying vector of `g • w` is `f g (g • w.vec)`. -/
@[simp]
theorem vec_smul (g : G) (w : f.Twist) : (g • w).vec = f g (g • w.vec) :=
  f.vec_toTwist _

/-- The twisted action is an action by additive automorphisms. -/
instance : DistribMulAction G f.Twist where
  one_smul := f.toTwist.surjective.forall.2 fun v ↦ by simp [apply_one]
  mul_smul g h := f.toTwist.surjective.forall.2 fun v ↦ by simp [apply_mul, mul_smul]
  smul_zero g := by rw [← map_zero f.toTwist, smul_toTwist, smul_zero, map_zero, map_zero]
  smul_add g := f.toTwist.surjective.forall₂.2 fun v w ↦ by
    rw [← map_add, smul_toTwist]
    simp

/-- The twisted action is semilinear: `g • a • v = (g • a) • g • v`. -/
instance : SMulDistribClass G L f.Twist where
  smul_distrib_smul g a := f.toTwist.surjective.forall.2 fun v ↦ by
    rw [← f.toTwist.map_smul, smul_toTwist]
    simp [smul_distrib_smul]

end Twist

end TauCeti.NonabelianH1.Cocycle
