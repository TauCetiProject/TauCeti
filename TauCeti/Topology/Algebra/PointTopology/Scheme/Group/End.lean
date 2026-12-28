/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.Group
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp

/-!
# Endomorphisms of commutative group schemes act on points

Let `A` be a commutative group scheme over `Spec k` and `R` a `k`-algebra. Every endomorphism of
`A` induces a homomorphism of the group of `R`-points (`TauCeti.SchemePointTopology.mapMonoidHom`),
and these form a ring homomorphism from `End A` to the additive endomorphisms of the points. So a
ring acting on `A` acts on its points, and these become a module over it.

## Main definitions

* `TauCeti.SchemePointTopology.pointsEndRingHom`: the ring homomorphism
  `End A →+* AddMonoid.End (Additive (Points A))`.

## Provenance

The proof of `New.Variety.exists_torusModel` in `src/Lib/Shimura/Uniformisation/ModelExists.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean) works with the module of points of its group
scheme over the ring of integers directly.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.SchemePointTopology

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {A : Over (Spec (.of k))}
  [GrpObj A] [IsCommMonObj A]

variable (R A) in
/-- **Endomorphisms act on points.** The action of the endomorphisms of a commutative group
scheme `A` over `Spec k` on its `R`-points, as a ring homomorphism to the additive endomorphisms:
the module structure of the morphisms `Spec R ⟶ A` over `End A` by postcomposition
(`CategoryTheory.CommGrp.instModuleEndAdditiveHom`), moved to the points by `overHomMulEquiv`. -/
noncomputable def pointsEndRingHom :
    End (CommGrp.mk A) →+* AddMonoid.End (Additive (Points (R := R) A.hom)) :=
  letI : Module (End (CommGrp.mk A)) (Additive (Over.mk (Spec.algebraMap k R) ⟶ A)) :=
    CommGrp.instModuleEndAdditiveHom (CommGrp.mk A) _
  letI := (overHomMulEquiv R A).symm.toAdditive.module (End (CommGrp.mk A))
  Module.toAddMonoidEnd _ _

/-- An endomorphism acts on a point by composition. -/
@[simp]
theorem pointsEndRingHom_apply (f : End (CommGrp.mk A)) (p : Additive (Points (R := R) A.hom)) :
    pointsEndRingHom R A f p = .ofMul (map f.asHom.hom.hom.hom.left (Over.w _) p.toMul) := by
  let _ : Module (End (CommGrp.mk A)) (Additive (Over.mk (Spec.algebraMap k R) ⟶ A)) :=
    CommGrp.instModuleEndAdditiveHom (CommGrp.mk A) _
  let _ := (overHomMulEquiv R A).symm.toAdditive.module (End (CommGrp.mk A))
  -- `pointsEndRingHom R A f` is the action of `f` in the transported module structure
  change f • p = _
  rw [Equiv.smul_def]
  apply Additive.toMul.injective
  simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulEquiv.toAdditive_apply_apply,
    coe_overHomMulEquiv_symm, AddEquiv.coe_toEquiv_symm, MulEquiv.toAdditive_apply_symm_apply,
    MulEquiv.symm_symm, coe_overHomMulEquiv, toMul_ofMul]
  -- `f` acts on a morphism by postcomposition (`CommGrp.toMul_end_smul`, which holds by `rfl`)
  exact (overHomEquiv_comp _ _).trans (congrArg _ ((overHomEquiv R A).apply_symm_apply _))

end TauCeti.SchemePointTopology
