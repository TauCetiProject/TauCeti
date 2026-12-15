/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Equivariant.Basic
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous

/-!
# Equivariant vector bundles over a point

A `G`-vector bundle over a point is the same thing as a continuous finite-dimensional
representation of `G`: its only fibre carries the action of `G`, and joint continuity of the action
on the total space is continuity of the matrix coefficients. This file makes the comparison
precise and deduces that the equivariant `K`-group of a point is the representation ring,
`K_G(pt) ≃ R(G)`, as additive groups.

## Main definitions

* `TauCeti.FiniteRankAtlas.fiberHomeomorphTotalSpace`: over a point, the only fibre of a
  variable-rank atlas is homeomorphic to its reconstructed total space.
* `TauCeti.EquivariantFiniteRankAtlas.pointRep A`: the continuous representation of `G` on the
  fibre of a `G`-vector bundle `A` over a point.
* `TauCeti.EquivariantFiniteRankAtlas.pointHomEquiv`: morphisms of `G`-vector bundles over a point
  are the continuous intertwining maps between their fibre representations.
* `TauCeti.EquivariantFiniteRankAtlas.pointFunctor`: the fibre functor to the category
  `TauCeti.ContFDRep 𝕜 G` of continuous finite-dimensional representations, and
  `TauCeti.EquivariantFiniteRankAtlas.pointEquivalence`, the resulting equivalence of categories.
* `TauCeti.EquivariantFiniteRankAtlas.splitK0PointEquiv`: the isomorphism of split Grothendieck
  groups `K_G(pt) ≃+ R(G)` with the continuous representation ring `TauCeti.contRepRing 𝕜 G`.

## Main results

* `TauCeti.EquivariantFiniteRankAtlas.continuous_pointRep`: the fibre representation is
  continuous, as a map from `G` to the operators on the fibre.
* `TauCeti.EquivariantFiniteRankAtlas.pointFunctor` is fully faithful (via `pointHomEquiv`) and
  essentially surjective: every continuous finite-dimensional representation is, after choosing a
  basis, the fibre of the trivial `G`-vector bundle `TauCeti.EquivariantFiniteRankAtlas.trivial`
  over the point.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2, for `K_G(pt) = R(G)`.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.6.
-/

public section

open Bundle CategoryTheory ContRepresentation

namespace TauCeti

universe u v w

namespace FiniteRankAtlas

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]

/-- Over a point, the only fibre of a variable-rank atlas is homeomorphic to the reconstructed
total space, by the fibre inclusion. -/
def fiberHomeomorphTotalSpace (A : FiniteRankAtlas 𝕜 PUnit.{u + 1}) :
    A.Fiber PUnit.unit ≃ₜ TotalSpace Unit A.Fiber :=
  Equiv.toHomeomorphOfIsInducing
    { toFun v := ⟨PUnit.unit, v⟩
      invFun p := p.snd
      left_inv _ := rfl
      right_inv _ := rfl }
    (A.isInducing_mk PUnit.unit)

@[simp]
theorem fiberHomeomorphTotalSpace_apply (A : FiniteRankAtlas 𝕜 PUnit.{u + 1})
    (v : A.Fiber PUnit.unit) : A.fiberHomeomorphTotalSpace v = ⟨PUnit.unit, v⟩ := (rfl)

@[simp]
theorem fiberHomeomorphTotalSpace_symm_apply (A : FiniteRankAtlas 𝕜 PUnit.{u + 1})
    (p : TotalSpace Unit A.Fiber) : A.fiberHomeomorphTotalSpace.symm p = p.snd := (rfl)

end FiniteRankAtlas

namespace EquivariantFiniteRankAtlas

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {G : Type w} [Monoid G] [TopologicalSpace G]

/-! ### The fibre representation -/

/-- The representation of `G` on the only fibre of a `G`-vector bundle over a point. -/
noncomputable def pointRep (A : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1}) :
    ContRepresentation 𝕜 G (A.Fiber PUnit.unit) :=
  -- Every point of `PUnit` is `PUnit.unit`, so `g • PUnit.unit` and `PUnit.unit` have the same
  -- fibre, and the unit and multiplication laws on the total space are equalities in that fibre.
  .ofMonoidHom
    { toFun g := LinearMap.toContinuousLinearMap (A.action.act g PUnit.unit)
      map_one' := ContinuousLinearMap.ext fun v ↦
        TotalSpace.mk_inj.1 (A.action.mk_act_one PUnit.unit v)
      map_mul' g h := ContinuousLinearMap.ext fun v ↦
        TotalSpace.mk_inj.1 (A.action.mk_act_mul g h PUnit.unit v) }

@[simp]
theorem pointRep_apply (A : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1}) (g : G)
    (v : A.Fiber PUnit.unit) : A.pointRep g v = A.action.act g PUnit.unit v := (rfl)

/-- The fibre representation of a `G`-vector bundle over a point is continuous. -/
theorem continuous_pointRep (A : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1}) :
    Continuous A.pointRep :=
  continuous_clm_apply.2 fun v ↦
    (A.fiberHomeomorphTotalSpace.symm.continuous.comp
      (A.action.continuous_act.comp (continuous_id.prodMk
        (continuous_const (y := (⟨PUnit.unit, v⟩ : TotalSpace Unit A.Fiber)))))).congr fun _ ↦ rfl

/-! ### Morphisms over a point -/

variable {A D : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1}}

/-- The fibre map of a morphism of `G`-vector bundles over a point, as a continuous intertwining
map of the fibre representations. -/
noncomputable def pointHom (f : A ⟶ D) : A.pointRep →ⁱL D.pointRep where
  toContinuousLinearMap := f.hom.fiberCLM PUnit.unit
  isIntertwining' g := ContinuousLinearMap.ext fun v ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      FiniteRankAtlas.Hom.fiberCLM_apply, FiniteRankAtlas.Hom.fiberCLM_apply, pointRep_apply,
      pointRep_apply]
    -- The fibre over `g • PUnit.unit` is the fibre over `PUnit.unit`, as `PUnit` has one point.
    exact f.comm g PUnit.unit v

@[simp]
theorem pointHom_apply (f : A ⟶ D) (v : A.Fiber PUnit.unit) :
    pointHom f v = f.hom.fiberMap PUnit.unit v :=
  f.hom.fiberCLM_apply PUnit.unit v

/-- A continuous intertwining map of the fibre representations, as a morphism of `G`-vector
bundles over a point. -/
noncomputable def ofPointHom (φ : A.pointRep →ⁱL D.pointRep) : A ⟶ D where
  hom :=
    { fiberMap _ := φ.toContinuousLinearMap.toLinearMap
      continuous_totalSpaceMap := D.fiberHomeomorphTotalSpace.continuous.comp
        (φ.cont.comp A.fiberHomeomorphTotalSpace.symm.continuous) }
  comm g _ v := φ.isIntertwining g v

@[simp]
theorem fiberMap_ofPointHom (φ : A.pointRep →ⁱL D.pointRep) (x : PUnit.{u + 1})
    (v : A.Fiber x) : (ofPointHom φ).hom.fiberMap x v = φ v := (rfl)

/-- **Morphisms of `G`-vector bundles over a point are intertwining maps.** A morphism is
determined by its map on the only fibre, and every continuous intertwining map of the fibre
representations arises. -/
noncomputable def pointHomEquiv : (A ⟶ D) ≃ (A.pointRep →ⁱL D.pointRep) where
  toFun := pointHom
  invFun := ofPointHom
  left_inv f := hom_ext <| FiniteRankAtlas.hom_ext fun _ ↦ LinearMap.ext fun v ↦
    (fiberMap_ofPointHom _ _ v).trans (pointHom_apply f v)
  right_inv φ := ContIntertwiningMap.ext <| ContinuousLinearMap.ext fun v ↦
    (pointHom_apply _ v).trans (fiberMap_ofPointHom φ _ v)

@[simp]
theorem pointHomEquiv_apply (f : A ⟶ D) : pointHomEquiv f = pointHom f := (rfl)

@[simp]
theorem pointHomEquiv_symm_apply (φ : A.pointRep →ⁱL D.pointRep) :
    pointHomEquiv.symm φ = ofPointHom φ := (rfl)

/-! ### The fibre functor -/

variable (𝕜 G) in
/-- The fibre functor from `G`-vector bundles over a point to continuous finite-dimensional
representations of `G`. -/
-- Expose the object assignment so that the images of bundles are the representation objects
-- `ContFDRep.ofContRepresentation` and their morphisms are read by
-- `ContFDRep.homOfContRepresentationLinearEquiv`.
@[expose]
noncomputable def pointFunctor : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1} ⥤ ContFDRep 𝕜 G where
  obj A := ContFDRep.ofContRepresentation A.pointRep A.continuous_pointRep
  map f := (ContFDRep.homOfContRepresentationLinearEquiv _ _).symm (pointHom f)
  map_id A := by
    rw [LinearEquiv.symm_apply_eq]
    ext v
    simp
  map_comp f g := by
    rw [LinearEquiv.symm_apply_eq]
    ext v
    simp

@[simp]
theorem pointFunctor_obj (A : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1}) :
    (pointFunctor 𝕜 G).obj A = ContFDRep.ofContRepresentation A.pointRep A.continuous_pointRep :=
  (rfl)

/-- The continuous intertwining map of the image of a morphism under the fibre functor is its
fibre map. -/
@[simp]
theorem homOfContRepresentationLinearEquiv_pointFunctor_map (f : A ⟶ D) :
    ContFDRep.homOfContRepresentationLinearEquiv _ _ ((pointFunctor 𝕜 G).map f) = pointHom f :=
  LinearEquiv.apply_symm_apply _ _

/-- The fibre functor is fully faithful. -/
noncomputable def pointFunctorFullyFaithful : (pointFunctor.{u} 𝕜 G).FullyFaithful where
  preimage φ := ofPointHom (ContFDRep.homOfContRepresentationLinearEquiv _ _ φ)
  map_preimage φ := (ContFDRep.homOfContRepresentationLinearEquiv _ _).injective <| by
    rw [homOfContRepresentationLinearEquiv_pointFunctor_map, ← pointHomEquiv_apply,
      ← pointHomEquiv_symm_apply, Equiv.apply_symm_apply]
  preimage_map f := by
    rw [homOfContRepresentationLinearEquiv_pointFunctor_map, ← pointHomEquiv_apply,
      ← pointHomEquiv_symm_apply, Equiv.symm_apply_apply]

instance : (pointFunctor.{u} 𝕜 G).Full := pointFunctorFullyFaithful.full

instance : (pointFunctor.{u} 𝕜 G).Faithful := pointFunctorFullyFaithful.faithful

/-- **Every continuous finite-dimensional representation is the fibre of a `G`-vector bundle over
a point**: after choosing a basis, that of a trivial bundle. -/
instance : (pointFunctor.{u} 𝕜 G).EssSurj where
  mem_essImage X := by
    obtain ⟨σ, hσ, ⟨e⟩⟩ := ContFDRep.exists_iso_ofContRepresentation X
    have : ContinuousSMul G PUnit.{u + 1} := ⟨continuous_const⟩
    refine ⟨trivial PUnit.{u + 1} σ.toRepresentation (hσ.fst'.clm_apply continuous_snd),
      ⟨?_ ≪≫ e.symm⟩⟩
    -- The fibre representation of the trivial bundle of `σ` is `σ` itself, on the same space.
    exact ContFDRep.ofContRepresentationIso (LinearEquiv.refl 𝕜 _) (fun _ _ ↦ rfl) _ hσ

instance : (pointFunctor.{u} 𝕜 G).IsEquivalence where

variable (𝕜 G) in
/-- **`G`-vector bundles over a point are continuous representations.** The fibre functor is an
equivalence between `G`-vector bundles over a point and continuous finite-dimensional
representations of `G`. -/
noncomputable def pointEquivalence : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1} ≌ ContFDRep 𝕜 G :=
  (pointFunctor 𝕜 G).asEquivalence

@[simp]
theorem pointEquivalence_functor : (pointEquivalence.{u} 𝕜 G).functor = pointFunctor 𝕜 G := (rfl)

/-! ### The equivariant `K`-group of a point -/

variable (𝕜 G) in
/-- **The equivariant `K`-group of a point is the representation ring**, `K_G(pt) ≃ R(G)`: the
split Grothendieck group of `G`-vector bundles over a point is isomorphic, as an additive group, to
the continuous representation ring `TauCeti.contRepRing 𝕜 G`, by taking the fibre. -/
noncomputable def splitK0PointEquiv :
    (SplitK0 (EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1}) : Type (max u v w)) ≃+
      contRepRing 𝕜 G :=
  SplitK0.mapEquiv (pointEquivalence 𝕜 G)

@[simp]
theorem splitK0PointEquiv_of (A : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1}) :
    splitK0PointEquiv 𝕜 G (SplitK0.of A) =
      SplitK0.of (ContFDRep.ofContRepresentation A.pointRep A.continuous_pointRep) :=
  SplitK0.mapEquiv_of _ A

end EquivariantFiniteRankAtlas

end TauCeti
