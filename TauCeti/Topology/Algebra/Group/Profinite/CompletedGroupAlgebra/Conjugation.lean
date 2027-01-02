/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map

/-!
# Conjugation on the completed group algebra of a normal subgroup

Let `H` be a normal subgroup of a topological group `Γ`. Conjugation by an element of `Γ` is a
continuous automorphism of `H`, so `Γ` acts on the completed group algebra `R[[H]]` by algebra
automorphisms. Neither openness nor finite index of `H` is needed.

## Main definitions

* `TauCeti.completedGroupAlgebra.conjNormalAlgEquiv`: the action, as a homomorphism from `Γ` to the
  algebra automorphisms of `R[[H]]`.
-/

public section

noncomputable section

namespace TauCeti.completedGroupAlgebra

variable (R : Type*) [CommRing R] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  [SeparatelyContinuousMul Γ] {H : Subgroup Γ} [H.Normal]

/-- The action of `Γ` on the completed group algebra of a normal subgroup by conjugation. -/
def conjNormalAlgEquiv :
    Γ →* (completedGroupAlgebra R H ≃ₐ[R] completedGroupAlgebra R H) where
  toFun g := domCongr R (ContinuousAut.conjNormal g)
  map_one' := AlgEquiv.ext fun x ↦ by
    have h : ((1 : ContinuousAut H) : H →* H) = MonoidHom.id H := MonoidHom.ext fun a ↦ by simp
    simp only [map_one, coe_domCongr, h, map_id, AlgHom.id_apply, AlgEquiv.one_apply]
  map_mul' g h := AlgEquiv.ext fun x ↦ by
    simp only [AlgEquiv.mul_apply, coe_domCongr, ← AlgHom.comp_apply, ← map_comp]
    congr 2
    exact MonoidHom.ext fun a ↦ by simp

/-- An element `g` acts by the automorphism of `R[[H]]` induced by conjugation by `g`. -/
@[simp]
theorem conjNormalAlgEquiv_apply (g : Γ) :
    conjNormalAlgEquiv R (H := H) g = domCongr R (ContinuousAut.conjNormal g) :=
  (rfl)

end TauCeti.completedGroupAlgebra
