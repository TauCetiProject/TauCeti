/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.OrzechProperty
public import TauCeti.LinearAlgebra.Dual.Opposite.Actions

/-!
# Flasque rings

A ring `R` is *flasque* if there is an `(R, R)`-bimodule `M`, finitely generated and projective as
a right module, with an isomorphism of bimodules `R × M ≃ M`. Tensoring with `M` then absorbs the
identity functor, so the K-theory of `R` vanishes by the Eilenberg swindle.

Following Weibel, the finiteness condition is on the right module. The condition on left modules is
obtained from the right dual `M* = Hom_{-R}(M, R)`, an `(R, R)`-bimodule which is finitely generated
and projective as a left module and satisfies `R × M* ≃ M*`
(`TauCeti.FlasqueData.dualEquiv`).

The condition is a strong failure of finiteness: no nontrivial ring over which surjective
endomorphisms of finitely generated right modules are injective is flasque, so for instance no
nontrivial commutative ring is flasque.

## Main definitions

* `TauCeti.FlasqueData R`: a bimodule `M` with an isomorphism `R × M ≃ M` as above.
* `TauCeti.IsFlasqueRing R`: the ring `R` is flasque.
* `TauCeti.FlasqueData.dualEquiv`: the isomorphism of bimodules `R × M* ≃ M*`.

## Main results

* `TauCeti.isFlasqueRing_of_subsingleton`: the zero ring is flasque.
* `TauCeti.not_isFlasqueRing`: a nontrivial ring `R` such that `Rᵐᵒᵖ` has the Orzech property is not
  flasque.

## References

* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter II, Example 2.1.3, p. 69.
-/

public section

universe u

open MulOpposite

namespace TauCeti

/-- **Flasque data** on a ring `R`: an `(R, R)`-bimodule, finitely generated and projective as a
right module, with an isomorphism of bimodules from its direct sum with `R` to itself. -/
structure FlasqueData (R : Type u) [Ring R] where
  /-- The underlying type of the bimodule. -/
  carrier : Type u
  /-- The bimodule is an abelian group. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The left action. -/
  [module : Module R carrier]
  /-- The right action. -/
  [rightModule : Module Rᵐᵒᵖ carrier]
  /-- The two actions commute. -/
  [smulCommClass : SMulCommClass R Rᵐᵒᵖ carrier]
  /-- The bimodule is finitely generated as a right module. -/
  [finite : Module.Finite Rᵐᵒᵖ carrier]
  /-- The bimodule is projective as a right module. -/
  [projective : Module.Projective Rᵐᵒᵖ carrier]
  /-- The isomorphism from the direct sum with `R`, as a map of left modules. -/
  equiv : (R × carrier) ≃ₗ[R] carrier
  /-- The isomorphism commutes with the right actions. -/
  equiv_op_smul (r : R) (x : R × carrier) : equiv (op r • x) = op r • equiv x

/-- **Flasque rings**: rings `R` with an `(R, R)`-bimodule `M`, finitely generated and projective
as a right module, such that `R × M ≃ M` as bimodules. -/
class IsFlasqueRing (R : Type u) [Ring R] : Prop where
  /-- There is a bimodule exhibiting `R` as flasque. -/
  nonempty_flasqueData (R) : Nonempty (FlasqueData R)

namespace FlasqueData

attribute [simp] equiv_op_smul
attribute [instance] addCommGroup module rightModule smulCommClass finite projective

variable {R : Type u} [Ring R]

theorem isFlasqueRing (D : FlasqueData R) : IsFlasqueRing R := ⟨⟨D⟩⟩

variable (D : FlasqueData R)

/-- The isomorphism `R × M ≃ M` as a map of right modules. -/
def opEquiv : (R × D.carrier) ≃ₗ[Rᵐᵒᵖ] D.carrier where
  __ := D.equiv.toAddEquiv
  map_smul' r x := D.equiv_op_smul r.unop x

@[simp]
theorem opEquiv_apply (x : R × D.carrier) : D.opEquiv x = D.equiv x := (rfl)

@[simp]
theorem opEquiv_symm_apply (m : D.carrier) : D.opEquiv.symm m = D.equiv.symm m := (rfl)

/-- The right dual `M* = Hom_{-R}(M, R)` of the bimodule of flasque data. Its left action is that
on values, and its right action is precomposition with the left action of `M`. -/
abbrev Dual : Type u := D.carrier →ₗ[Rᵐᵒᵖ] R

attribute [local instance] OppositeDual.rightDualModule

/-- **The dual of flasque data.** The right dual `M*` also satisfies `R × M* ≃ M*`: the pair
`(r, φ)` is sent to the functional whose value at the image of `(s, m) : R × M` is `r s + φ m`. -/
def dualEquiv : (R × D.Dual) ≃ₗ[R] D.Dual where
  toFun x := ((x.1 • LinearMap.id).coprod x.2) ∘ₗ D.opEquiv.symm.toLinearMap
  invFun ψ := (ψ (D.equiv (1, 0)), ψ ∘ₗ D.opEquiv.toLinearMap ∘ₗ .inr Rᵐᵒᵖ R D.carrier)
  map_add' x y := by ext m; simp [add_mul, add_add_add_comm]
  map_smul' r x := by ext m; simp [mul_add, mul_assoc]
  left_inv x := by ext <;> simp
  right_inv ψ := by
    ext m
    obtain ⟨⟨r, m⟩, rfl⟩ := D.equiv.surjective m
    have h : D.equiv (r, m) = op r • D.equiv (1, 0) + D.equiv (0, m) := by
      simp [← D.equiv_op_smul, ← map_add, -equiv_op_smul]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, opEquiv_symm_apply,
      LinearEquiv.symm_apply_apply, h]
    simp

@[simp]
theorem dualEquiv_apply_equiv (r : R) (φ : D.Dual) (x : R × D.carrier) :
    D.dualEquiv (r, φ) (D.equiv x) = r * x.1 + φ x.2 := by
  simp [dualEquiv]

/-- The isomorphism `R × M* ≃ M*` commutes with the right actions. -/
theorem dualEquiv_op_smul (r : R) (x : R × D.Dual) :
    D.dualEquiv (op r • x) = op r • D.dualEquiv x := by
  obtain ⟨s, φ⟩ := x
  ext m
  obtain ⟨y, rfl⟩ := D.equiv.surjective m
  rw [OppositeDual.rightDualModule_op_smul_apply, ← map_smul, Prod.smul_mk,
    dualEquiv_apply_equiv, dualEquiv_apply_equiv]
  simp [mul_assoc]

end FlasqueData

variable (R : Type u) [Ring R]

/-- **The zero ring is flasque**, through the zero bimodule. -/
instance isFlasqueRing_of_subsingleton [Subsingleton R] : IsFlasqueRing R :=
  FlasqueData.isFlasqueRing
    { carrier := PUnit.{u + 1}
      equiv := 0
      equiv_op_smul := fun _ _ ↦ rfl }

/-- **Nontrivial rings with a finiteness condition are not flasque.** Suppose that surjective maps
from submodules of finitely generated right `R`-modules onto the module are injective, as for
commutative and for right noetherian rings. If `R × M ≃ M` with `M` finitely generated, then the
projection `M ≃ R × M → M` is surjective, hence injective, and so `R = 0`. -/
theorem not_isFlasqueRing [OrzechProperty Rᵐᵒᵖ] [Nontrivial R] : ¬ IsFlasqueRing R := by
  intro h
  obtain ⟨D⟩ := h.nonempty_flasqueData
  have h : Function.Injective (LinearMap.snd Rᵐᵒᵖ R D.carrier ∘ₗ D.opEquiv.symm.toLinearMap) :=
    OrzechProperty.injective_of_surjective_endomorphism
      (LinearMap.snd Rᵐᵒᵖ R D.carrier ∘ₗ D.opEquiv.symm.toLinearMap)
      (Prod.snd_surjective.comp D.opEquiv.symm.surjective)
  have h₁ : D.equiv (1, 0) = 0 := h (by simp)
  simp at h₁

end TauCeti
