/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

The conjugation action is a scoped instance in the namespace `LinearEquiv`. Mathlib already lets
the units of a ring of scalars act on linear equivalences by `(a • e) v = a • e v`, so a global
instance could give two different actions of one group.

## Main results

* `LinearEquiv.conjMulDistribMulAction`: the action of `G` on `V ≃ₗ[L] V` by conjugation.
* `TauCeti.NonabelianH1.Cocycle.Twist`: the space `V` with the action twisted by a cocycle.
* `TauCeti.GaloisDescent.subsingleton_nonabelianH1_linearEquiv`: `H¹(G, V ≃ₗ[L] V)` is trivial.

## References

* J.-P. Serre, *Local Fields*, Chapter X, §1.
-/

public section

variable {G L V : Type*} [Group G] [Field L] [MulSemiringAction G L]
  [AddCommGroup V] [Module L V] [DistribMulAction G V] [SMulDistribClass G L V]

namespace LinearEquiv

/-- A group that acts semilinearly on `V` acts on the `L`-linear automorphisms of `V` by
conjugation, `(g • e) v = g • e (g⁻¹ • v)`. -/
scoped instance conjSMul : SMul G (V ≃ₗ[L] V) where
  smul g e :=
    { toFun v := g • e (g⁻¹ • v)
      invFun v := g • e.symm (g⁻¹ • v)
      map_add' v w := by rw [smul_add, map_add, smul_add]
      map_smul' a v := by
        rw [smul_distrib_smul, map_smul, smul_distrib_smul, smul_inv_smul, RingHom.id_apply]
      left_inv v := by simp
      right_inv v := by simp }

/-- The conjugation action: `g • e` sends `v` to `g • e (g⁻¹ • v)`. -/
@[simp]
theorem conj_smul_apply (g : G) (e : V ≃ₗ[L] V) (v : V) : (g • e) v = g • e (g⁻¹ • v) :=
  (rfl)

/-- The action of `G` on `V ≃ₗ[L] V` by conjugation is an action by group automorphisms. -/
scoped instance conjMulDistribMulAction : MulDistribMulAction G (V ≃ₗ[L] V) where
  one_smul e := ext fun v ↦ by simp
  mul_smul g h e := ext fun v ↦ by simp [mul_smul]
  smul_mul g e e' := ext fun v ↦ by simp
  smul_one g := ext fun v ↦ by simp

end LinearEquiv

open scoped LinearEquiv

namespace TauCeti.NonabelianH1.Cocycle

variable [TopologicalSpace G] [TopologicalSpace (V ≃ₗ[L] V)]

/-- The space `V` with the action of `G` twisted by a cocycle `f` with values in `V ≃ₗ[L] V`. It is
a type synonym for `V`, so that `V` keeps its own action of `G`. -/
-- Exposed because the compiler needs the body for the instances of this file
-- (`TauCeti/RepresentationTheory/GaloisDescent/NonabelianH1.lean`).
@[expose]
def Twist (_f : Cocycle G (V ≃ₗ[L] V)) : Type _ := V

variable (f : Cocycle G (V ≃ₗ[L] V))

/-- The additive group of `f.Twist` is that of `V`. -/
instance : AddCommGroup f.Twist := inferInstanceAs (AddCommGroup V)

/-- The `L`-vector space structure of `f.Twist` is that of `V`. -/
instance : Module L f.Twist := inferInstanceAs (Module L V)

/-- `f.Twist` is `V` again as an `L`-vector space: only the action of `G` is new. -/
def toTwist : V ≃ₗ[L] f.Twist := LinearEquiv.refl L V

/-- The twisted action: the element `g` sends `v` to `f g (g • v)`. -/
instance : SMul G f.Twist where
  smul g v := f.toTwist (f g (g • f.toTwist.symm v))

/-- In the twisted action, the element `g` sends `v` to `f g (g • v)`. -/
@[simp]
theorem smul_toTwist (g : G) (v : V) : g • f.toTwist v = f.toTwist (f g (g • v)) :=
  congrArg (fun w ↦ f.toTwist (f g (g • w))) (f.toTwist.symm_apply_apply v)

/-- The twisted action is an action by additive automorphisms. -/
instance : DistribMulAction G f.Twist where
  one_smul := f.toTwist.surjective.forall.2 fun v ↦ by simp [apply_one]
  mul_smul g h := f.toTwist.surjective.forall.2 fun v ↦ by simp [apply_mul, mul_smul]
  smul_zero g := by rw [← map_zero f.toTwist, smul_toTwist, smul_zero, map_zero]
  smul_add g := f.toTwist.surjective.forall₂.2 fun v w ↦ by
    rw [← map_add, smul_toTwist]
    simp

/-- The twisted action is semilinear: `g • a • v = (g • a) • g • v`. -/
instance : SMulDistribClass G L f.Twist where
  smul_distrib_smul g a := f.toTwist.surjective.forall.2 fun v ↦ by
    rw [← f.toTwist.map_smul, smul_toTwist]
    simp [smul_distrib_smul]

end TauCeti.NonabelianH1.Cocycle

namespace TauCeti.GaloisDescent

open NonabelianH1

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
  let σ := (Module.Basis.ofRepr e).indexEquiv (Module.Basis.ofRepr e₀)
  let a : V ≃ₗ[L] V := f.toTwist ≪≫ₗ e ≪≫ₗ Finsupp.domLCongr σ ≪≫ₗ e₀.symm
  refine mk_eq_one_iff.2 ⟨a, fun g ↦ LinearEquiv.ext fun v ↦ ?_⟩
  rw [mul_apply_eq_comp, LinearEquiv.conj_smul_apply, LinearEquiv.coe_inv,
    LinearEquiv.eq_symm_apply]
  refine e₀.injective (Finsupp.ext fun j ↦ ?_)
  have hj := he g (f.toTwist (g⁻¹ • v)) (σ.symm j)
  rw [Cocycle.smul_toTwist, smul_inv_smul] at hj
  simpa [a, he₀] using hj

end TauCeti.GaloisDescent
