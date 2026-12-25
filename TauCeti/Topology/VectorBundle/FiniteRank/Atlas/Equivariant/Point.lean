/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Equivariant.Restriction
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous.Restriction
public import TauCeti.Topology.Algebra.MulAction.Discrete
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Continuous.Basic

/-!
# Equivariant vector bundles over a point

A `G`-vector bundle over a point is the same thing as a continuous finite-dimensional
representation of `G`: its only fibre carries the action of `G`, and joint continuity of the action
on the total space is continuity of the matrix coefficients. This file makes the comparison
precise and deduces that the equivariant `K`-ring of a point is the representation ring,
`K_G(pt) ≃ R(G)`.

The isomorphism is one of rings: the fibre functor takes the diagonal action on a tensor product of
`G`-vector bundles to the tensor product of the fibre representations
(`TauCeti.EquivariantFiniteRankAtlas.pointFunctorTensorIso`), reading the Kronecker coordinates of
the fibre of a tensor product as coordinates of a tensor of vectors (`TauCeti.piTensorEquiv`), and
it takes the trivial line bundle to the trivial representation on `𝕜`
(`TauCeti.EquivariantFiniteRankAtlas.pointFunctorTensorUnitIso`).

The isomorphism `K_G(pt) ≃+* R(G)` is natural in `G`: it takes the restriction of `G`-vector
bundles along a continuous homomorphism `φ : H →ₜ* G`
(`TauCeti.EquivariantFiniteRankAtlas.resFunctor`) to the restriction `TauCeti.contRepRingRes` of
representations (`TauCeti.EquivariantFiniteRankAtlas.splitK0PointEquiv_mapRingHom_resFunctor`).

## Main definitions

* `TauCeti.EquivariantFiniteRankAtlas.pointRep A`: the continuous representation of `G` on the
  fibre of a `G`-vector bundle `A` over a point.
* `TauCeti.EquivariantFiniteRankAtlas.pointHomEquiv`: morphisms of `G`-vector bundles over a point
  are the continuous intertwining maps between their fibre representations.
* `TauCeti.EquivariantFiniteRankAtlas.pointFunctor`: the fibre functor to the category
  `TauCeti.ContFDRep 𝕜 G` of continuous finite-dimensional representations, and
  `TauCeti.EquivariantFiniteRankAtlas.pointEquivalence`, the resulting equivalence of categories.
* `TauCeti.EquivariantFiniteRankAtlas.pointFunctorTensorIso` and
  `TauCeti.EquivariantFiniteRankAtlas.pointFunctorTensorUnitIso`: the fibre functor preserves
  tensor products and the tensor unit.
* `TauCeti.EquivariantFiniteRankAtlas.splitK0PointEquiv`: the ring isomorphism
  `K_G(pt) ≃+* R(G)` of split Grothendieck rings with the continuous representation ring
  `TauCeti.contRepRing 𝕜 G`.

## Main results

* `TauCeti.EquivariantFiniteRankAtlas.continuous_pointRep`: the fibre representation is
  continuous, as a map from `G` to the operators on the fibre.
* `TauCeti.EquivariantFiniteRankAtlas.pointFunctor` is fully faithful (via `pointHomEquiv`) and
  essentially surjective: every continuous finite-dimensional representation is, after choosing a
  basis, the fibre of the trivial `G`-vector bundle `TauCeti.EquivariantFiniteRankAtlas.trivial`
  over the point.
* `TauCeti.EquivariantFiniteRankAtlas.pointRep_tensor`: on the fibre of a tensor product the group
  acts by the Kronecker product of its actions on the fibres of the factors.
* `TauCeti.EquivariantFiniteRankAtlas.splitK0PointEquiv_mapRingHom_resFunctor`: naturality of
  `K_G(pt) ≃+* R(G)` under restriction.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2, for `K_G(pt) = R(G)` as
  rings, and §1 for the restriction homomorphisms along `H → G`.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.6.
-/

public section

open Bundle CategoryTheory MonoidalCategory ContRepresentation

namespace TauCeti

universe u v w w'

namespace EquivariantFiniteRankAtlas

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
  {G : Type w} [Monoid G] [TopologicalSpace G]

/-! ### The fibre representation -/

/-- The representation of `G` on the only fibre of a `G`-vector bundle over a point. -/
noncomputable def pointRep (A : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1}) :
    ContRepresentation 𝕜 G (A.Fiber PUnit.unit) :=
  -- Every point of `PUnit` is `PUnit.unit`, so `g • PUnit.unit` and `PUnit.unit` have the same
  -- fibre, and the unit and multiplication laws on the total space are equalities in that fibre.
  .ofMonoidHom
    { toFun g := A.action.actCLM g PUnit.unit
      map_one' := ContinuousLinearMap.ext fun v ↦
        (A.action.actCLM_apply 1 PUnit.unit v).trans
          (TotalSpace.mk_inj.1 (A.action.mk_act_one PUnit.unit v))
      map_mul' g h := ContinuousLinearMap.ext fun v ↦ by
        simpa only [mul_apply_eq_comp, FiniteRankAtlas.LinearAction.actCLM_apply]
          using TotalSpace.mk_inj.1 (A.action.mk_act_mul g h PUnit.unit v) }

@[simp]
theorem pointRep_apply (A : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1}) (g : G)
    (v : A.Fiber PUnit.unit) : A.pointRep g v = A.action.act g PUnit.unit v :=
  A.action.actCLM_apply g PUnit.unit v

/-- The fibre representation of a `G`-vector bundle over a point is continuous. -/
theorem continuous_pointRep [CompleteSpace 𝕜] (A : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1}) :
    Continuous A.pointRep :=
  continuous_clm_apply.2 fun v ↦
    (A.fiberHomeomorphTotalSpace.symm.continuous.comp
      (A.action.continuous_act.comp (continuous_id.prodMk
        (continuous_const (y := (⟨PUnit.unit, v⟩ : TotalSpace Unit A.Fiber)))))).congr fun _ ↦ by
      simp

/-! ### Morphisms over a point -/

variable {A D : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1}}

/-- The fibre map of a morphism of `G`-vector bundles over a point, as a continuous intertwining
map of the fibre representations. -/
noncomputable def pointHom (f : A ⟶ D) : A.pointRep →ⁱL D.pointRep where
  toContinuousLinearMap := f.hom.fiberCLM PUnit.unit
  -- The fibre over `g • PUnit.unit` is the fibre over `PUnit.unit`, as `PUnit` has one point.
  isIntertwining' g := FiniteRankAtlas.LinearAction.forall_fiberMap_act_iff.1 f.comm g PUnit.unit

@[simp]
theorem pointHom_apply (f : A ⟶ D) (v : A.Fiber PUnit.unit) :
    pointHom f v = f.hom.fiberMap PUnit.unit v :=
  f.hom.fiberCLM_apply PUnit.unit v

/-- A continuous intertwining map of the fibre representations, as a morphism of `G`-vector
bundles over a point. -/
noncomputable def ofPointHom (φ : A.pointRep →ⁱL D.pointRep) : A ⟶ D where
  -- Every point of `PUnit` is `PUnit.unit`, so every fibre, including the fibre over `g • x`, is
  -- the fibre `A.Fiber PUnit.unit` of `pointRep`, and the total-space map is `φ` read through
  -- `fiberHomeomorphTotalSpace`.
  hom :=
    { fiberMap _ := φ.toContinuousLinearMap.toLinearMap
      continuous_totalSpaceMap := (D.fiberHomeomorphTotalSpace.continuous.comp
        (φ.cont.comp A.fiberHomeomorphTotalSpace.symm.continuous)).congr fun ⟨⟨⟩, _⟩ ↦ by simp }
  comm g _ v := by simpa using φ.isIntertwining g v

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

variable [CompleteSpace 𝕜]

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
    rw [homOfContRepresentationLinearEquiv_pointFunctor_map]
    exact pointHomEquiv.apply_symm_apply _
  preimage_map f := by
    rw [homOfContRepresentationLinearEquiv_pointFunctor_map]
    exact pointHomEquiv.symm_apply_apply f

instance : (pointFunctor.{u} 𝕜 G).Full := pointFunctorFullyFaithful.full

instance : (pointFunctor.{u} 𝕜 G).Faithful := pointFunctorFullyFaithful.faithful

/-- **Every continuous finite-dimensional representation is the fibre of a `G`-vector bundle over
a point**: after choosing a basis, that of a trivial bundle. -/
instance : (pointFunctor.{u} 𝕜 G).EssSurj where
  mem_essImage X := by
    obtain ⟨σ, hσ, ⟨e⟩⟩ := ContFDRep.exists_iso_ofContRepresentation X
    refine ⟨trivial PUnit.{u + 1} σ.toRepresentation (hσ.fst'.clm_apply continuous_snd),
      ⟨?_ ≪≫ e.symm⟩⟩
    -- The fibre representation of the trivial bundle of `σ` is `σ` itself, on the same space.
    exact ContFDRep.ofContRepresentationIso (LinearEquiv.refl 𝕜 _)
      (fun g v ↦ (pointRep_apply _ g v).trans (trivial_action_act ..)) _ hσ

instance : (pointFunctor.{u} 𝕜 G).IsEquivalence where

variable (𝕜 G) in
/-- **`G`-vector bundles over a point are continuous representations.** The fibre functor is an
equivalence between `G`-vector bundles over a point and continuous finite-dimensional
representations of `G`. -/
noncomputable def pointEquivalence : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1} ≌ ContFDRep 𝕜 G :=
  (pointFunctor 𝕜 G).asEquivalence

@[simp]
theorem pointEquivalence_functor : (pointEquivalence.{u} 𝕜 G).functor = pointFunctor 𝕜 G := (rfl)

/-! ### Tensor products over a point -/

section Tensor

/-- The fibre functor is additive, being an equivalence of categories. -/
instance : (pointFunctor.{u} 𝕜 G).Additive :=
  Functor.additive_of_preserves_binary_products _

omit [CompleteSpace 𝕜] in
/-- On the fibre of a tensor product of `G`-vector bundles over a point, the group acts by the
Kronecker product of its actions on the fibres of the factors. -/
theorem pointRep_tensor (A D : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1}) (g : G) :
    (A ⊗ D).pointRep g = (A.pointRep g).kronecker (D.pointRep g) := by
  have hA : A.pointRep g = A.action.actCLM g PUnit.unit :=
    ContinuousLinearMap.ext fun v ↦
      (pointRep_apply A g v).trans (FiniteRankAtlas.LinearAction.actCLM_apply _ g _ v).symm
  have hD : D.pointRep g = D.action.actCLM g PUnit.unit :=
    ContinuousLinearMap.ext fun v ↦
      (pointRep_apply D g v).trans (FiniteRankAtlas.LinearAction.actCLM_apply _ g _ v).symm
  rw [hA, hD]
  exact ContinuousLinearMap.ext fun v ↦ (pointRep_apply (A ⊗ D) g v).trans (act_tensorObj A D g _ v)

/-- The fibre representation of a tensor product of `G`-vector bundles over a point is the tensor
product of the fibre representations, by the coordinates `TauCeti.piTensorEquiv` of a tensor of
coordinate vectors, which turn Kronecker products into tensor products of maps. -/
noncomputable def pointRepTensorEquiv (A D : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1}) :
    Representation.Equiv (A ⊗ D).pointRep.toRepresentation
      (A.pointRep.toRepresentation.tprod D.pointRep.toRepresentation) :=
  .mk (piTensorEquiv 𝕜 _ _).symm fun g ↦ LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, Representation.tprod_apply,
      ContRepresentation.toRepresentation_apply,
      pointRep_tensor]
    exact ContinuousLinearMap.piTensorEquiv_symm_kronecker_apply _ _ v

omit [CompleteSpace 𝕜] in
/-- The linear equivalence underlying `TauCeti.EquivariantFiniteRankAtlas.pointRepTensorEquiv` is
the inverse of the tensor coordinates `TauCeti.piTensorEquiv`. -/
@[simp]
theorem toLinearEquiv_pointRepTensorEquiv (A D : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1}) :
    (pointRepTensorEquiv A D).toLinearEquiv = (piTensorEquiv 𝕜 _ _).symm := (rfl)

/-- **The fibre functor preserves tensor products**: the representation on the fibre of a tensor
product of `G`-vector bundles over a point is the tensor product of the fibre representations. -/
noncomputable def pointFunctorTensorIso (A D : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1}) :
    (pointFunctor 𝕜 G).obj (A ⊗ D) ≅ (pointFunctor 𝕜 G).obj A ⊗ (pointFunctor 𝕜 G).obj D :=
  let E := ((ContFDRep.ofContRepresentationEquiv (A ⊗ D).continuous_pointRep).trans
    (pointRepTensorEquiv A D)).trans
      (((ContFDRep.ofContRepresentationEquiv A.continuous_pointRep).symm.tprod
        (ContFDRep.ofContRepresentationEquiv D.continuous_pointRep).symm).trans
          (FDRep.tprodEquiv _ _).symm)
  (FDRep.isContinuous 𝕜 G).isoMk <| E.toLinearEquiv.toFDRepIso fun g x ↦
    Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap g x

/-- The isomorphism `TauCeti.EquivariantFiniteRankAtlas.pointFunctorTensorIso` reads a vector of
the fibre of `A ⊗ D` in tensor coordinates (`TauCeti.piTensorEquiv`), as a tensor of vectors of the
fibres of `A` and `D`. -/
-- Not `@[simp]`: simp first rewrites the tensor product in the type of the coercion to a function
-- (`ObjectProperty.tensorObj_obj`, `Action.tensorObj_V`), after which the left-hand side no longer
-- matches.
theorem pointFunctorTensorIso_hom_apply (A D : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1})
    (v : ((pointFunctor 𝕜 G).obj (A ⊗ D)).obj) :
    (pointFunctorTensorIso A D).hom.hom.hom.hom v =
      (FDRep.tprodEquiv _ _).symm
        (((ContFDRep.ofContRepresentationEquiv A.continuous_pointRep).symm.tprod
          (ContFDRep.ofContRepresentationEquiv D.continuous_pointRep).symm)
          ((piTensorEquiv 𝕜 _ _).symm
            (ContFDRep.ofContRepresentationEquiv (A ⊗ D).continuous_pointRep v))) := by
  simp only [pointFunctorTensorIso]
  exact LinearEquiv.toFDRepIso_hom_hom_hom _ _ v

omit [CompleteSpace 𝕜] in
/-- The group acts trivially on the fibre of the tensor unit over a point. -/
-- Not `@[simp]`: `pointRep_apply` already rewrites the left-hand side.
theorem pointRep_tensorUnit_apply (g : G)
    (v : (𝟙_ (EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1})).Fiber PUnit.unit) :
    (𝟙_ (EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1})).pointRep g v = v := by
  rw [pointRep_apply, ← FiniteRankAtlas.LinearAction.actCLM_apply, actCLM_tensorUnit]
  -- The fibres of the tensor unit are `Fin 1 → 𝕜` only up to unfolding, so
  -- `ContinuousLinearMap.id_apply` does not rewrite; the identity map applies by `rfl`.
  rfl

variable (𝕜 G) in
/-- **The fibre functor preserves the tensor unit**: the fibre of the trivial line bundle over a
point is the trivial representation on `𝕜`. -/
noncomputable def pointFunctorTensorUnitIso :
    (pointFunctor 𝕜 G).obj (𝟙_ (EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1})) ≅
      𝟙_ (ContFDRep 𝕜 G) :=
  let E := (ContFDRep.ofContRepresentationEquiv
      (continuous_pointRep (𝟙_ (EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1})))).trans
    (Representation.Equiv.mk (σ := (ContRepresentation.trivial 𝕜 G 𝕜).toRepresentation)
      (LinearEquiv.funUnique (Fin 1) 𝕜 𝕜) fun g ↦ LinearMap.ext fun v ↦
        congrArg (fun w : Fin 1 → 𝕜 ↦ w 0) (pointRep_tensorUnit_apply g v))
  (FDRep.isContinuous 𝕜 G).isoMk <| E.toLinearEquiv.toFDRepIso fun g x ↦
    Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap g x

/-- The isomorphism `TauCeti.EquivariantFiniteRankAtlas.pointFunctorTensorUnitIso` identifies the
fibre `Fin 1 → 𝕜` of the trivial line bundle with `𝕜` by `LinearEquiv.funUnique`. -/
-- Not `@[simp]`: simp first rewrites the tensor unit in the type of the coercion to a function
-- (`ObjectProperty.tensorUnit_obj`, `Action.tensorUnit_V`), after which the left-hand side no
-- longer matches.
theorem pointFunctorTensorUnitIso_hom_apply
    (v : ((pointFunctor 𝕜 G).obj (𝟙_ (EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1}))).obj) :
    (pointFunctorTensorUnitIso.{u} 𝕜 G).hom.hom.hom.hom v =
      LinearEquiv.funUnique (Fin 1) 𝕜 𝕜
        (ContFDRep.ofContRepresentationEquiv (continuous_pointRep _) v :
          (𝟙_ (EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1})).Fiber PUnit.unit) := by
  simp only [pointFunctorTensorUnitIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom]
  exact LinearEquiv.toFDRepIso_hom_hom_hom _ _ v

end Tensor

/-! ### The equivariant `K`-ring of a point -/

variable (𝕜 G) in
/-- **The equivariant `K`-ring of a point is the representation ring**, `K_G(pt) ≃ R(G)`: taking
the fibre is an isomorphism of rings from the split Grothendieck ring of `G`-vector bundles over a
point onto the continuous representation ring `TauCeti.contRepRing 𝕜 G`. -/
noncomputable def splitK0PointEquiv :
    (SplitK0 (EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1}) : Type (max u v w)) ≃+*
      contRepRing 𝕜 G :=
  { SplitK0.mapEquiv (pointEquivalence.{u} 𝕜 G) with
    map_mul' x y := by
      -- As an additive map, this is the ring homomorphism induced by the fibre functor, which
      -- preserves the tensor unit and tensor products.
      have h : ∀ z, SplitK0.mapEquiv (pointEquivalence.{u} 𝕜 G) z =
          SplitK0.mapRingHomOfIso (pointFunctor.{u} 𝕜 G) ⟨pointFunctorTensorUnitIso 𝕜 G⟩
            (fun A D ↦ ⟨pointFunctorTensorIso A D⟩) z := fun z ↦ DFunLike.congr_fun
        ((SplitK0.mapEquiv_toAddMonoidHom (pointEquivalence.{u} 𝕜 G)).trans
          (SplitK0.mapRingHomOfIso_toAddMonoidHom (pointFunctor.{u} 𝕜 G) _ _).symm) z
      simp only [AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, EquivLike.coe_coe]
      rw [h, h, h, map_mul] }

@[simp]
theorem splitK0PointEquiv_of (A : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1}) :
    splitK0PointEquiv 𝕜 G (SplitK0.of A) =
      SplitK0.of (ContFDRep.ofContRepresentation A.pointRep A.continuous_pointRep) :=
  SplitK0.mapEquiv_of (pointEquivalence.{u} 𝕜 G) A

/-- The inverse of `TauCeti.EquivariantFiniteRankAtlas.splitK0PointEquiv` takes the class of a
continuous representation to the class of the corresponding `G`-vector bundle over a point. -/
@[simp]
theorem splitK0PointEquiv_symm_of (V : ContFDRep 𝕜 G) :
    (splitK0PointEquiv.{u} 𝕜 G).symm (SplitK0.of V) =
      SplitK0.of ((pointEquivalence.{u} 𝕜 G).inverse.obj V) :=
  SplitK0.mapEquiv_symm_of (pointEquivalence.{u} 𝕜 G) V

/-! ### Naturality of `K_G(pt) ≃ R(G)` -/

section Restriction

variable {H : Type w'} [Monoid H] [TopologicalSpace H]

omit [CompleteSpace 𝕜] in
/-- Over a point, the fibre representation of the restriction of a `G`-vector bundle along `φ` is
the restriction along `φ` of its fibre representation. -/
theorem pointRep_res (A : EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1}) (φ : H →ₜ* G) (h : H) :
    (A.res (φ := φ) fun _ _ ↦ rfl).pointRep h = A.pointRep (φ h) :=
  -- The identification of the fibres of a bundle over a point is a transport along a definitional
  -- equality, so the action is unchanged.
  ContinuousLinearMap.ext fun v ↦ (pointRep_apply _ h v).trans <|
    (act_res _ h PUnit.unit v).trans <|
      (fiberCast_apply (R := 𝕜) (E := A.Fiber) _ _).trans (pointRep_apply A (φ h) v).symm

/-- **`K_G(pt) ≃ R(G)` is natural in `G`**: restricting `G`-vector bundles over a point along a
continuous homomorphism `φ : H →ₜ* G` corresponds to restricting representations along `φ`. -/
theorem splitK0PointEquiv_mapRingHom_resFunctor (φ : H →ₜ* G)
    (a : SplitK0.{max u v w} (EquivariantFiniteRankAtlas 𝕜 G PUnit.{u + 1})) :
    splitK0PointEquiv 𝕜 H (SplitK0.mapRingHom (resFunctor 𝕜 φ fun _ _ ↦ rfl) a) =
      contRepRingRes 𝕜 φ (splitK0PointEquiv 𝕜 G a) := by
  induction a using SplitK0.induction_on with
  | zero => simp only [map_zero]
  | of A =>
    rw [SplitK0.mapRingHom_of, splitK0PointEquiv_of, splitK0PointEquiv_of, contRepRingRes_of,
      resFunctor_obj]
    exact SplitK0.of_congr <| ContFDRep.ofContRepresentationIso (LinearEquiv.refl 𝕜 _)
        (fun h v ↦ DFunLike.congr_fun (pointRep_res A φ h) v) _
        ((continuous_pointRep A).comp φ.continuous) ≪≫
      (ContFDRep.resObjOfContRepresentationIso φ A.pointRep (continuous_pointRep A)).symm
  | add a b ha hb => simp only [map_add, ha, hb]
  | neg a ha => simp only [map_neg, ha]

end Restriction

end EquivariantFiniteRankAtlas

end TauCeti
