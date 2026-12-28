/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Uniformization
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Group.End

/-!
# Endomorphisms act on a uniformization

Let `A` be a commutative group scheme and `e : V → A(R)` a uniformization of its points
(`TauCeti.SchemePointTopology.IsUniformization`). Every endomorphism of `A` lifts uniquely to a
complex-linear endomorphism of `V` (`IsUniformization.linearLift`); the lifts form a ring
homomorphism `End A →+* Module.End ℂ V`, compatible through `e` with the action of `End A` on
points (`TauCeti.SchemePointTopology.pointsEndRingHom`). So a ring acting on `A` acts linearly on
`V`: for an abelian scheme with multiplication by the ring of integers `𝓞_E` of a number field,
this is the linear action of `𝓞_E` on the uniformizing space.

## Main definitions

* `TauCeti.SchemePointTopology.IsUniformization.endRingHom`: the ring homomorphism of linear lifts.

## Provenance

The proof of `New.Variety.exists_torusModel` (through `exists_expMap_apply_cmEmbedding_eq_smul`) in
`src/Lib/Shimura/Uniformisation/ModelExists.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean) lifts only the elements of an integral basis.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.SchemePointTopology.IsUniformization

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] [Algebra k ℂ] [Algebra R ℂ]
  [IsScalarTower k R ℂ] {A : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {e : V →+ Additive (Points (R := R) A.hom)}

/-- **Endomorphisms act on a uniformization.** For a uniformization `e` of a commutative group
scheme `A`, the linear lift (`IsUniformization.linearLift`) of each endomorphism of `A`, as a ring
homomorphism to the complex-linear endomorphisms of `V`. -/
noncomputable def endRingHom (he : IsUniformization e) :
    End (CommGrp.mk A) →+* Module.End ℂ V where
  toFun f := he.linearLift he f.asHom.hom.hom.hom
  map_one' := by
    simp only [End.one_asHom, CommGrp.id_hom, Grp.id', Mon.id_hom']
    exact he.linearLift_id
  map_mul' f g := by
    simp only [End.mul_asHom, CommGrp.comp_hom, Grp.comp', Mon.comp_hom']
    exact he.linearLift_comp he he _ _
  map_zero' := (he.eq_linearLift he _ (F := 0) fun v ↦ by
    simp [End.zero_asHom]).symm
  map_add' f g := by
    -- the product of the underlying morphisms is that of the sum, a homomorphism
    have : IsMonHom (f.asHom.hom.hom.hom * g.asHom.hom.hom.hom) :=
      CommGrp.add_hom_hom_hom f.asHom g.asHom ▸ inferInstance
    simp only [End.add_asHom, CommGrp.add_hom_hom_hom]
    exact he.linearLift_mul he _ _

/-- The action of an endomorphism on `V` is its linear lift. -/
theorem endRingHom_apply (he : IsUniformization e) (f : End (CommGrp.mk A)) :
    he.endRingHom f = he.linearLift he f.asHom.hom.hom.hom :=
  (rfl)

/-- The action of an endomorphism `f` on `V` covers the action of `f` on points. -/
@[simp]
theorem apply_endRingHom (he : IsUniformization e) (f : End (CommGrp.mk A)) (v : V) :
    e (he.endRingHom f v) = pointsEndRingHom R A f (e v) := by
  rw [endRingHom_apply, apply_linearLift, pointsEndRingHom_apply]

end TauCeti.SchemePointTopology.IsUniformization
