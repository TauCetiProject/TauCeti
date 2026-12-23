/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.Group
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp

/-!
# Endomorphisms and sections of group schemes on points

Let `A` be a group scheme over `Spec k` and `R` a `k`-algebra. This file records two ways in which
morphisms of schemes give `R`-points of `A` (`TauCeti.SchemePointTopology.Points`):

* when `A` is commutative, its endomorphisms act additively on the `R`-points, and this action is
  a ring homomorphism from `End A` to the additive endomorphisms of the points; so a ring acting
  on `A` acts on its points, and these become a module;
* a section of `A` over `Spec k`, that is a morphism from the monoidal unit of `Over (Spec k)`, is
  a `k`-point of `A`, multiplicatively.

## Main definitions

* `TauCeti.SchemePointTopology.pointsEndRingHom`: the ring homomorphism
  `End A →+* AddMonoid.End (Additive (Points A))`.
* `TauCeti.SchemePointTopology.sectionPointHom`: the monoid homomorphism from sections of `A` to
  `k`-points of `A`.

## Provenance

Written for AbelianSchemesWithThetaStructures 6.3; the proof of `New.Variety.exists_torusModel` in
`src/Lib/Shimura/Uniformisation/ModelExists.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean) works with the module of points of its group
scheme over the ring of integers directly.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.SchemePointTopology

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] {A : Over (Spec (.of k))}

section End

variable [GrpObj A] [IsCommMonObj A]

variable (R A) in
/-- **Endomorphisms act on points.** The action of the endomorphisms of a commutative group
scheme `A` over `Spec k` on its `R`-points, as a ring homomorphism to the additive endomorphisms. -/
@[expose] noncomputable def pointsEndRingHom :
    End (CommGrp.mk A) →+* AddMonoid.End (Additive (Points (R := R) A.hom)) where
  toFun f :=
    { toFun p := .ofMul (map f.asHom.hom.hom.hom.left (Over.w _) p.toMul)
      map_zero' := by rw [toMul_zero, ← mapMonoidHom_apply, map_one, ofMul_one]
      map_add' p q := by
        rw [toMul_add, ← mapMonoidHom_apply, map_mul, mapMonoidHom_apply, mapMonoidHom_apply,
          ofMul_mul] }
  map_one' := AddMonoidHom.ext fun p ↦
    (congrArg Additive.ofMul (Subtype.ext (by simp))).trans (ofMul_toMul p)
  map_mul' f g := AddMonoidHom.ext fun p ↦ by
    change Additive.ofMul (map _ _ p.toMul) = Additive.ofMul (map _ _ (map _ _ p.toMul))
    exact congrArg Additive.ofMul (Subtype.ext (by simp [End.mul_asHom]))
  map_zero' := AddMonoidHom.ext fun p ↦ by
    simp [End.zero_asHom]
    rfl
  map_add' f g := AddMonoidHom.ext fun p ↦ by
    simp [End.add_asHom]
    rfl

/-- An endomorphism acts on a point by composition. -/
theorem pointsEndRingHom_apply (f : End (CommGrp.mk A)) (p : Additive (Points (R := R) A.hom)) :
    pointsEndRingHom R A f p = .ofMul (map f.asHom.hom.hom.hom.left (Over.w _) p.toMul) :=
  rfl

end End

section Section

variable [MonObj A]

variable (A) in
/-- **Sections are points.** A section of `A` over `Spec k` as a `k`-point of `A`. -/
noncomputable def sectionPointHom : (𝟙_ (Over (Spec (.of k))) ⟶ A) →* Points (R := k) A.hom :=
  (overHomMulEquiv k A).toMonoidHom.comp
    { toFun s := toUnit _ ≫ s
      map_one' := MonObj.comp_one _
      map_mul' _ _ := MonObj.comp_mul _ _ _ }

/-- The point of a section is its underlying morphism. -/
@[simp]
theorem sectionPointHom_val (s : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    (sectionPointHom A s).val = s.left := by
  simp only [sectionPointHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    coe_overHomMulEquiv, overHomEquiv_apply_val, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left,
    Over.toUnit_left, Over.mk_hom]
  rw [show Spec.algebraMap k k = 𝟙 _ by simp [Spec.algebraMap]]
  exact Category.id_comp _

/-- The point of a section composed with a morphism `f` is the image of its point under `f`. -/
theorem sectionPointHom_comp {B : Over (Spec (.of k))} [MonObj B] (s : 𝟙_ (Over (Spec (.of k))) ⟶ A)
    (f : A ⟶ B) : sectionPointHom B (s ≫ f) = map f.left (Over.w f) (sectionPointHom A s) :=
  Subtype.ext (by simp)

end Section

end TauCeti.SchemePointTopology
