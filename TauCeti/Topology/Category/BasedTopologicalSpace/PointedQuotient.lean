/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.BasedTopologicalSpace.PairQuotient
import TauCeti.Topology.Category.TopPair
import TauCeti.Topology.Homotopy.Extension.Pushout

/-!
# The based quotient of a pair as a left adjoint

The quotient `X/A` of a pair of spaces, based at the collapsed point, is a functor
`TopPair.pointedQuotient` from pairs to based spaces. It is left adjoint to the functor
`Y ↦ (Y, *)` (`TopPair.pointedQuotientAdjunction`): a based map `X/A ⟶ Y` is a map of pairs
`(X, A) ⟶ (Y, *)`. The unit of the adjunction is the collapse `(X, A) ⟶ (X/A, *)`, and its counit
`Y/* ⟶ Y` is the identity on the image of `Y`.

For `A` empty the quotient is `X` with a disjoint basepoint
(`TopPair.pointedQuotientInclIso`).

Both functors preserve homotopies. Homotopic maps of pairs `(X, A) ⟶ (Y, B)` induce maps
`X/A ⟶ Y/B` which are homotopic relative to the basepoint (`TopPair.Homotopic.pointedQuotient_map`),
and based maps which are homotopic relative to the basepoint induce homotopic maps of pairs
(`ContinuousMap.HomotopicRel.toTopPair_map`). The first statement holds for all pairs of spaces,
since homotopies descend to pushouts.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (quotient spaces).
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti Topology

namespace TopPair

/-- The functor `(X, A) ↦ X/A` from pairs of spaces to based spaces. The quotient is based at the
collapsed point. -/
@[expose, implicit_reducible] def pointedQuotient : TopPair.{u} ⥤ BasedTopologicalSpace.{u} where
  obj P := ⟨P.ordinaryPairQuotient, P.ordinaryPairQuotientBasepoint⟩
  map f := ⟨(ordinaryPairQuotientMap f).hom, ordinaryPairQuotientMap_basepoint f⟩
  map_id P := by
    refine BasedTopologicalSpace.Hom.ext ?_
    rw [BasedTopologicalSpace.id_eq_hom_id, BasedTopologicalSpace.Hom.toContinuousMap_id]
    exact congrArg TopCat.Hom.hom (ordinaryPairQuotientMap_id P)
  map_comp f g := by
    refine BasedTopologicalSpace.Hom.ext ?_
    rw [BasedTopologicalSpace.comp_eq_hom_comp, BasedTopologicalSpace.Hom.toContinuousMap_comp]
    exact congrArg TopCat.Hom.hom (ordinaryPairQuotientMap_comp f g)

@[simp]
lemma pointedQuotient_obj_carrier (P : TopPair.{u}) :
    (pointedQuotient.obj P).carrier = P.ordinaryPairQuotient := rfl

@[simp]
lemma pointedQuotient_obj_basepoint (P : TopPair.{u}) :
    (pointedQuotient.obj P).basepoint = P.ordinaryPairQuotientBasepoint := rfl

@[simp]
lemma pointedQuotient_map_toContinuousMap {P Q : TopPair.{u}} (f : P ⟶ Q) :
    (pointedQuotient.map f).toContinuousMap = (ordinaryPairQuotientMap f).hom := rfl

/-- The based map `X/A ⟶ Y/B` induced by a map of pairs `f : (X, A) ⟶ (Y, B)` is `f` on the image
of `X`.

The coercion is that of based maps, the form produced by
`TauCeti.BasedTopologicalSpace.Hom.coe_toContinuousMap`, so that `simp` can match it. -/
@[simp]
lemma pointedQuotient_map_apply_π {P Q : TopPair.{u}} (f : P ⟶ Q) (x : P.fst) :
    DFunLike.coe (F := BasedTopologicalSpace.Hom (pointedQuotient.obj P) (pointedQuotient.obj Q))
      (α := P.ordinaryPairQuotient) (pointedQuotient.map f) (P.ordinaryPairQuotientπ x) =
        Q.ordinaryPairQuotientπ (Hom.fst f x) :=
  ordinaryPairQuotientπ_naturality_apply f x

/-- For a subspace of a based space the quotient is
`TauCeti.BasedTopologicalSpace.pairQuotient`. -/
lemma pointedQuotient_obj_ofSubset (X : BasedTopologicalSpace.{u}) (A : Set X.carrier) :
    pointedQuotient.obj (ofSubset (X := TopCat.of X.carrier) A) = X.pairQuotient A := rfl

/-! ### The adjunction -/

/-- Based maps `X/A ⟶ Y` are maps of pairs `(X, A) ⟶ (Y, *)`. -/
def pointedQuotientHomEquiv (P : TopPair.{u}) (Y : BasedTopologicalSpace.{u}) :
    (pointedQuotient.obj P ⟶ Y) ≃ (P ⟶ BasedTopologicalSpace.toTopPair.obj Y) where
  toFun f := TopPair.ofHom (P.ordinaryPairQuotientπ ≫ TopCat.ofHom f.toContinuousMap)
    (TopCat.ofHom (ContinuousMap.const _ PUnit.unit)) <| by
      ext a
      exact ((congrArg f.toContinuousMap (P.ordinaryPairQuotientπ_map a)).trans
        f.map_basepoint).symm
  invFun g := ⟨(P.ordinaryPairQuotientDesc (Hom.fst g) Y.basepoint fun a ↦
    (Hom.w_apply g a).symm).hom, P.ordinaryPairQuotientDesc_basepoint _ _ _⟩
  left_inv f := BasedTopologicalSpace.Hom.ext <| congrArg TopCat.Hom.hom <|
    ordinaryPairQuotient_hom_ext (g := TopCat.ofHom f.toContinuousMap)
      (P.ordinaryPairQuotientπ_desc _ _ _)
      ((P.ordinaryPairQuotientDesc_basepoint _ _ _).trans f.map_basepoint.symm)
  right_inv g := hom_ext_of_fst _ (P.ordinaryPairQuotientπ_desc _ _ _)

@[simp]
lemma fst_pointedQuotientHomEquiv_apply (P : TopPair.{u}) (Y : BasedTopologicalSpace.{u})
    (f : pointedQuotient.obj P ⟶ Y) : Hom.fst (pointedQuotientHomEquiv P Y f) =
      P.ordinaryPairQuotientπ ≫ TopCat.ofHom f.toContinuousMap := (rfl)

/-- The based map `X/A ⟶ Y` of a map of pairs `g : (X, A) ⟶ (Y, *)` is `g` on the image of `X`.
The coercion is that of based maps, as in `pointedQuotient_map_apply_π`. -/
@[simp]
lemma pointedQuotientHomEquiv_symm_apply_π (P : TopPair.{u}) (Y : BasedTopologicalSpace.{u})
    (g : P ⟶ BasedTopologicalSpace.toTopPair.obj Y) (x : P.fst) :
    DFunLike.coe (F := BasedTopologicalSpace.Hom (pointedQuotient.obj P) Y)
      (α := P.ordinaryPairQuotient) ((pointedQuotientHomEquiv P Y).symm g)
        (P.ordinaryPairQuotientπ x) = Hom.fst g x :=
  ordinaryPairQuotientπ_desc_apply _ _ _ _ x

/-- Based maps out of `X/A` agree if they agree on the image of `X`. -/
@[ext]
lemma pointedQuotient_hom_ext {P : TopPair.{u}} {Y : BasedTopologicalSpace.{u}}
    {f g : pointedQuotient.obj P ⟶ Y}
    (h : ∀ x, f.toContinuousMap (P.ordinaryPairQuotientπ x) =
      g.toContinuousMap (P.ordinaryPairQuotientπ x)) : f = g :=
  (pointedQuotientHomEquiv P Y).injective <| hom_ext_of_fst _ <| TopCat.ext h

/-- **The based quotient of a pair is left adjoint to `Y ↦ (Y, *)`.** -/
def pointedQuotientAdjunction :
    pointedQuotient.{u} ⊣ BasedTopologicalSpace.toTopPair.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := pointedQuotientHomEquiv
      homEquiv_naturality_left_symm {P Q Y} f g := pointedQuotient_hom_ext fun x ↦ by
        refine (pointedQuotientHomEquiv_symm_apply_π P Y (f ≫ g) x).trans ?_
        rw [BasedTopologicalSpace.comp_eq_hom_comp]
        exact ((BasedTopologicalSpace.Hom.comp_apply _ _ _).trans <|
          (congrArg ((pointedQuotientHomEquiv Q Y).symm g).toContinuousMap
            (pointedQuotient_map_apply_π f x)).trans <|
              pointedQuotientHomEquiv_symm_apply_π Q Y g _).symm
      homEquiv_naturality_right {P Y Z} f g := hom_ext_of_fst _ <| by
        rw [fst_pointedQuotientHomEquiv_apply, BasedTopologicalSpace.comp_eq_hom_comp,
          BasedTopologicalSpace.Hom.toContinuousMap_comp]
        -- Both sides are the map `x ↦ g (f (π x))` of underlying spaces.
        rfl }

@[simp]
lemma pointedQuotientAdjunction_homEquiv (P : TopPair.{u}) (Y : BasedTopologicalSpace.{u}) :
    pointedQuotientAdjunction.homEquiv P Y = pointedQuotientHomEquiv P Y := by
  rw [pointedQuotientAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- The unit `(X, A) ⟶ (X/A, *)` of the adjunction is the collapse map. -/
@[simp]
lemma fst_pointedQuotientAdjunction_unit_app (P : TopPair.{u}) :
    Hom.fst (pointedQuotientAdjunction.unit.app P) = P.ordinaryPairQuotientπ := by
  rw [← Adjunction.homEquiv_id, pointedQuotientAdjunction_homEquiv,
    fst_pointedQuotientHomEquiv_apply, BasedTopologicalSpace.id_eq_hom_id,
    BasedTopologicalSpace.Hom.toContinuousMap_id]
  exact Category.comp_id _

/-- The counit `Y/* ⟶ Y` of the adjunction is the identity on the image of `Y`.

The source of the collapse map is written as `Y.carrier`, the form to which `simp` brings the
ambient space of `BasedTopologicalSpace.toTopPair.obj Y`. -/
@[simp]
lemma _root_.TauCeti.BasedTopologicalSpace.pointedQuotientAdjunction_counit_app_π
    (Y : BasedTopologicalSpace.{u}) (y : Y.carrier) :
    DFunLike.coe
      (F := BasedTopologicalSpace.Hom
        (pointedQuotient.obj (BasedTopologicalSpace.toTopPair.obj Y)) Y)
      (α := (BasedTopologicalSpace.toTopPair.obj Y).ordinaryPairQuotient)
      (β := fun _ : (BasedTopologicalSpace.toTopPair.obj Y).ordinaryPairQuotient ↦ Y.carrier)
      (pointedQuotientAdjunction.counit.app Y)
        (DFunLike.coe
          (F := C(Y.carrier, (BasedTopologicalSpace.toTopPair.obj Y).ordinaryPairQuotient))
          (α := Y.carrier)
          (β := fun _ ↦ (BasedTopologicalSpace.toTopPair.obj Y).ordinaryPairQuotient)
          (ConcreteCategory.hom (BasedTopologicalSpace.toTopPair.obj Y).ordinaryPairQuotientπ) y) =
      y := by
  rw [← Adjunction.homEquiv_symm_id, pointedQuotientAdjunction_homEquiv]
  exact pointedQuotientHomEquiv_symm_apply_π _ Y (𝟙 _) y

/-! ### The quotient by the empty subspace -/

/-- The quotient of `X` by the empty subspace is `X` with a disjoint basepoint, naturally in `X`. On
spaces it is `TopPair.ordinaryPairQuotientEmptyHomeomorph`, whose values have the basepoint in the
second summand, followed by the exchange `Homeomorph.sumComm` of the two summands. -/
def pointedQuotientInclIso :
    incl ⋙ pointedQuotient.{u} ≅ BasedTopologicalSpace.addBasepoint :=
  NatIso.ofComponents (fun X ↦
    let e : (incl.obj X).ordinaryPairQuotient ≃ₜ PUnit.{u + 1} ⊕ X :=
      (incl.obj X).ordinaryPairQuotientEmptyHomeomorph.trans (Homeomorph.sumComm _ _)
    { hom := ⟨⟨e, e.continuous⟩, congrArg Sum.swap
        (incl.obj X).ordinaryPairQuotientEmptyHomeomorph_basepoint⟩
      inv := ⟨⟨e.symm, e.symm.continuous⟩,
        (incl.obj X).ordinaryPairQuotientEmptyHomeomorph_symm_inr PUnit.unit⟩
      hom_inv_id := BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun x ↦
        (BasedTopologicalSpace.Hom.comp_apply _ _ _).trans <|
          (e.symm_apply_apply x).trans (BasedTopologicalSpace.Hom.id_apply _).symm
      inv_hom_id := BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun x ↦
        (BasedTopologicalSpace.Hom.comp_apply _ _ _).trans <|
          (e.apply_symm_apply x).trans (BasedTopologicalSpace.Hom.id_apply _).symm })
    fun {X Y} f ↦ pointedQuotient_hom_ext fun x ↦
      (BasedTopologicalSpace.Hom.comp_apply _ _ _).trans <| .trans
        (congrArg Sum.swap <|
          (congrArg (incl.obj Y).ordinaryPairQuotientEmptyHomeomorph
            (pointedQuotient_map_apply_π (incl.map f) x)).trans
              ((incl.obj Y).ordinaryPairQuotientEmptyHomeomorph_π (f x)))
        (.symm <| (BasedTopologicalSpace.Hom.comp_apply _ _ _).trans <|
          congrArg (fun y ↦ (BasedTopologicalSpace.addBasepoint.map f).toContinuousMap (Sum.swap y))
            ((incl.obj X).ordinaryPairQuotientEmptyHomeomorph_π x))

/-- On the image of `X` the isomorphism `X/∅ ≅ X₊` is the inclusion of `X`. -/
@[simp]
lemma _root_.TopCat.pointedQuotientInclIso_hom_app_π (X : TopCat.{u}) (x : X) :
    DFunLike.coe
      (F := BasedTopologicalSpace.Hom (pointedQuotient.obj (ofTopCat X))
        (BasedTopologicalSpace.addBasepoint.obj X))
      (α := (ofTopCat X).ordinaryPairQuotient) (pointedQuotientInclIso.hom.app X)
        ((ofTopCat X).ordinaryPairQuotientπ x) = .inr x := by
  rw [pointedQuotientInclIso]
  exact congrArg Sum.swap ((incl.obj X).ordinaryPairQuotientEmptyHomeomorph_π x)

/-- On `X` the inverse of the isomorphism `X/∅ ≅ X₊` is the collapse map `X ⟶ X/∅`. -/
@[simp]
lemma _root_.TopCat.pointedQuotientInclIso_inv_app_inr (X : TopCat.{u}) (x : X) :
    DFunLike.coe
      (F := BasedTopologicalSpace.Hom (BasedTopologicalSpace.addBasepoint.obj X)
        (pointedQuotient.obj (ofTopCat X)))
      (α := PUnit.{u + 1} ⊕ X) (pointedQuotientInclIso.inv.app X) (.inr x) =
        (ofTopCat X).ordinaryPairQuotientπ x := by
  rw [pointedQuotientInclIso]
  exact (incl.obj X).ordinaryPairQuotientEmptyHomeomorph_symm_inl x

/-! ### Homotopies -/

/-- Homotopic maps of pairs `(X, A) ⟶ (Y, B)` induce maps `X/A ⟶ Y/B` which are homotopic relative
to the basepoint. -/
lemma Homotopic.pointedQuotient_map {P Q : TopPair.{u}} {f g : P ⟶ Q} (h : Homotopic f g) :
    (pointedQuotient.map f).toContinuousMap.HomotopicRel (pointedQuotient.map g).toContinuousMap
      {(pointedQuotient.obj P).basepoint} := by
  obtain ⟨H⟩ := h
  have hH (t) (x : P.fst) (hx : x ∈ Set.range P.map) :
      Q.ordinaryPairQuotientπ (H.fst (t, x)) = Q.ordinaryPairQuotientBasepoint := by
    obtain ⟨a, rfl⟩ := hx
    exact (congrArg _ (H.w_apply' a t)).trans (Q.ordinaryPairQuotientπ_map _)
  have hπ (k : P ⟶ Q) : (ordinaryPairQuotientMap k).hom.comp P.ordinaryPairQuotientπ.hom =
      Q.ordinaryPairQuotientπ.hom.comp (Hom.fst k).hom :=
    congrArg TopCat.Hom.hom (ordinaryPairQuotientπ_naturality k)
  have key := P.isPushout_ordinaryPairQuotient.homotopicRel_of_homotopicRel_comp_inl
    (f := (ordinaryPairQuotientMap f).hom) (g := (ordinaryPairQuotientMap g).hom)
    (fun _ ↦ (ordinaryPairQuotientMap_basepoint f).trans (ordinaryPairQuotientMap_basepoint g).symm)
    (by
      rw [hπ f, hπ g]
      exact ⟨{ toHomotopy := (ContinuousMap.Homotopy.refl Q.ordinaryPairQuotientπ.hom).comp H.fst
               prop' := fun t x hx ↦ (hH t x hx).trans <| .symm <|
                 (congrArg Q.ordinaryPairQuotientπ (H.fst.apply_zero x)).symm.trans (hH 0 x hx) }⟩)
  have hr : Set.range (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1}
      P.ordinaryPairQuotientBasepoint)) = {P.ordinaryPairQuotientBasepoint} := Set.range_const
  rwa [hr] at key

end TopPair
