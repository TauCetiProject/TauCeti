/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Semilinear.Conj
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.RepresentationTheory.GaloisDescent.InvariantBasis

/-!
# Hilbert's Theorem 90 for general linear groups, in nonabelian cohomology

Let a group `G` act on a field `L`, and semilinearly on an `L`-vector space `V`. Then `G` acts on
the group `V ≃ₗ[L] V` of linear automorphisms by conjugation. If `G` is finite and acts faithfully
on `L`, then the nonabelian cohomology `H¹(G, V ≃ₗ[L] V)` is trivial: a cocycle twists the action
on `V`, and Galois descent gives invariant bases for both actions. The space `V` can have infinite
dimension.

The conjugation action is the scoped instance `LinearEquiv.conjMulDistribMulAction`. The twisted
space is defined for a semiring `L` and an additive monoid `V`.

## Main results

* `TauCeti.NonabelianH1.Cocycle.Twist`: the space `V` with the action twisted by a cocycle.
* `TauCeti.GaloisDescent.subsingleton_nonabelianH1_linearEquiv`: `H¹(G, V ≃ₗ[L] V)` is trivial.

## References

* J.-P. Serre, *Local Fields*, Chapter X, §1.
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

/-- The bijection between `f.Twist` and `V`. All structure on `f.Twist` comes from it. -/
def equivTwist : f.Twist ≃ V where
  toFun := Twist.vec
  invFun := Twist.ofVec
  left_inv _ := by simp
  right_inv _ := by simp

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
theorem vec_toTwist (v : V) : (f.toTwist v).vec = v := (rfl)

/-- The inverse of `f.toTwist` sends an element of `f.Twist` to its underlying vector. -/
@[simp]
theorem toTwist_symm_apply (w : f.Twist) : f.toTwist.symm w = w.vec := (rfl)

/-- The twisted action: the element `g` sends `v` to `f g (g • v)`. -/
instance : SMul G f.Twist where
  smul g w := f.toTwist (f g (g • w.vec))

/-- In the twisted action, the element `g` sends `v` to `f g (g • v)`. -/
@[simp]
theorem smul_toTwist (g : G) (v : V) : g • f.toTwist v = f.toTwist (f g (g • v)) :=
  congrArg (fun w ↦ f.toTwist (f g (g • w))) (f.vec_toTwist v)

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

namespace TauCeti.GaloisDescent

open NonabelianH1

variable {G L V : Type*} [Group G] [Field L] [MulSemiringAction G L]
  [AddCommGroup V] [Module L V] [DistribMulAction G V] [SMulDistribClass G L V]

/-- **Hilbert's Theorem 90 for general linear groups.** Let a finite group `G` act faithfully on
the field `L` and semilinearly on an `L`-vector space `V`. Then the nonabelian cohomology
`H¹(G, V ≃ₗ[L] V)` is trivial, for the action by conjugation and for all topologies. -/
instance subsingleton_nonabelianH1_linearEquiv [Finite G] [FaithfulSMul G L]
    [TopologicalSpace G] [TopologicalSpace (V ≃ₗ[L] V)] :
    Subsingleton (NonabelianH1 G (V ≃ₗ[L] V)) := by
  suffices h : ∀ f : Cocycle G (V ≃ₗ[L] V), mk f = 1 from
    ⟨fun x y ↦ x.induction_on fun f ↦ y.induction_on fun f' ↦ by rw [h, h]⟩
  intro f
  obtain ⟨s, e, he⟩ := exists_linearEquiv_finsupp_forall_smul G L f.Twist
  obtain ⟨s₀, e₀, he₀⟩ := exists_linearEquiv_finsupp_forall_smul G L V
  let σ := (Module.Basis.ofRepr (f.toTwist ≪≫ₗ e)).indexEquiv (Module.Basis.ofRepr e₀)
  let a : V ≃ₗ[L] V := f.toTwist ≪≫ₗ e ≪≫ₗ Finsupp.domLCongr σ ≪≫ₗ e₀.symm
  -- In coordinates, `a` reads the `σ`-renamed coordinates of `f.toTwist w`.
  have ha (w : V) (j : s₀) : e₀ (a w) j = e (f.toTwist w) (σ.symm j) := by
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply,
      LinearEquiv.trans_apply, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_apply]
  refine mk_eq_one_iff.2 ⟨a, fun g ↦ LinearEquiv.ext fun v ↦ ?_⟩
  rw [mul_apply_eq_comp, LinearEquiv.conj_smul_apply, LinearEquiv.coe_inv,
    LinearEquiv.eq_symm_apply]
  refine e₀.injective (Finsupp.ext fun j ↦ ?_)
  have hj := he g (f.toTwist (g⁻¹ • v)) (σ.symm j)
  rw [Cocycle.smul_toTwist, smul_inv_smul] at hj
  rw [ha, he₀, ha, hj]

end TauCeti.GaloisDescent
