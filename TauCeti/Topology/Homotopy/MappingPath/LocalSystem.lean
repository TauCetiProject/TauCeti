/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.CategoryTheory.MorphismProperty.IsInvertedBy
public import TauCeti.Topology.Category.TopCat.WeakEquivalence
public import TauCeti.Topology.Homotopy.HomotopyPullback.Cartesian
import TauCeti.AlgebraicTopology.FundamentalGroupoid.Basic
import TauCeti.Topology.Homotopy.MappingPath.MovingEndpoint

/-!
# Local systems on homotopy fibres

Given a map `p : E → B`, apply a homotopy-invariant functor `F` to its mapping-path fibres.
Transport along a path appends it to the path coordinate of a point in the fibre. The resulting
functor on the fundamental groupoid of `B` retains monodromy even for a disconnected base.
Taking `F` to be a degree of unreduced generalized homology gives the local coefficients for
the corresponding row of the Serre spectral sequence.

A square commuting up to a specified homotopy gives a morphism into the pullback local system.
The homotopy matters here, since its trace supplies the first segment of the new path.
Pasting squares composes these morphisms. A homotopy of strictly commutative squares identifies
the induced morphisms via the trace on the base. For a functor inverting weak equivalences,
homotopy-cartesian squares give isomorphisms of local systems.

The construction uses `TauCeti.MappingPathFiber.transport` and the mapping-path fibre criterion
for homotopy-cartesian squares. See A. Hatcher, *Algebraic Topology*, §3.H for local coefficients
and §4.3, Proposition 4.61, for transport between fibres.
-/

public noncomputable section

open CategoryTheory TauCeti

universe u v w

variable {E B E' B' E'' B'' : Type u} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace E'] [TopologicalSpace B'] [TopologicalSpace E''] [TopologicalSpace B'']
  {D : Type w} [Category.{v} D]
  (F : TopCat.{u} ⥤ D)
  (hF : ∀ ⦃X Y : TopCat.{u}⦄ ⦃f g : X ⟶ Y⦄, f.hom.Homotopic g.hom → F.map f = F.map g)

namespace ContinuousMap

variable (p : C(E, B))

/-- The local system on `B` obtained by applying `F` to the homotopy fibres of `p`. -/
def homotopyFiberLocalSystem : FundamentalGroupoid B ⥤ D where
  obj b := F.obj (TopCat.of (MappingPathFiber p b.as))
  map := Quotient.lift (fun γ ↦ F.map (TopCat.ofHom (MappingPathFiber.transport p γ)))
    (fun _ _ h ↦ hF ((MappingPathFiber.transport_homotopicWith p h).map
      HomotopyWith.toHomotopy))
  map_id b := by
    -- The identity is represented by the constant path.
    exact (hF (f := TopCat.ofHom (MappingPathFiber.transport p (Path.refl b.as)))
      (g := 𝟙 _) ((MappingPathFiber.transport_refl_homotopicWith p b.as).map
        HomotopyWith.toHomotopy)).trans (F.map_id _)
  map_comp f g := by
    induction f using Path.Homotopic.Quotient.ind with | mk γ =>
    induction g using Path.Homotopic.Quotient.ind with | mk δ =>
    -- Composition in the fundamental groupoid is represented by concatenation.
    exact (hF (f := TopCat.ofHom (MappingPathFiber.transport p (γ.trans δ)))
      (g := TopCat.ofHom (MappingPathFiber.transport p γ) ≫
        TopCat.ofHom (MappingPathFiber.transport p δ))
      ((MappingPathFiber.transport_trans_homotopicWith p γ δ).map HomotopyWith.toHomotopy)).trans
        (F.map_comp _ _)

/-- The value at a point is `F` of the mapping-path fibre there. -/
def homotopyFiberLocalSystemObjIso (b : FundamentalGroupoid B) :
    (p.homotopyFiberLocalSystem F hF).obj b ≅ F.obj (TopCat.of (MappingPathFiber p b.as)) :=
  Iso.refl _

/-- The class of a path acts by appending it to the path coordinate. -/
@[simp]
theorem homotopyFiberLocalSystem_map_mk {x y : FundamentalGroupoid B} (γ : Path x.as y.as) :
    (p.homotopyFiberLocalSystem F hF).map (Path.Homotopic.Quotient.mk γ) =
      (p.homotopyFiberLocalSystemObjIso F hF x).hom ≫
        F.map (TopCat.ofHom (MappingPathFiber.transport p γ)) ≫
          (p.homotopyFiberLocalSystemObjIso F hF y).inv := by
  simp only [homotopyFiberLocalSystemObjIso, homotopyFiberLocalSystem, Iso.refl_hom, Iso.refl_inv,
    Category.id_comp, Category.comp_id]
  -- On the class of γ, Quotient.lift evaluates the transport on γ itself.
  rfl

variable {G : TopCat.{u} ⥤ D}
  (hG : ∀ ⦃X Y : TopCat.{u}⦄ ⦃f g : X ⟶ Y⦄, f.hom.Homotopic g.hom → G.map f = G.map g)

/-- Change the functor on fibres by a natural transformation, for instance a map of
homology theories in a fixed degree. -/
def homotopyFiberLocalSystemMapCoeff (η : F ⟶ G) :
    p.homotopyFiberLocalSystem F hF ⟶ p.homotopyFiberLocalSystem G hG where
  app b := η.app (TopCat.of (MappingPathFiber p b.as))
  naturality {x y} q := by
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    rw [homotopyFiberLocalSystem_map_mk, homotopyFiberLocalSystem_map_mk]
    simp only [homotopyFiberLocalSystemObjIso, homotopyFiberLocalSystem, Iso.refl_hom, Iso.refl_inv,
      Category.id_comp, Category.comp_id]
    exact η.naturality (TopCat.ofHom (MappingPathFiber.transport p γ))

/-- The coefficient map acts componentwise on the homotopy fibres. -/
@[simp]
theorem homotopyFiberLocalSystemMapCoeff_app (η : F ⟶ G) (b : FundamentalGroupoid B) :
    (p.homotopyFiberLocalSystemMapCoeff F hF hG η).app b =
      (p.homotopyFiberLocalSystemObjIso F hF b).hom ≫
        η.app (TopCat.of (MappingPathFiber p b.as)) ≫
          (p.homotopyFiberLocalSystemObjIso G hG b).inv := by
  simp [homotopyFiberLocalSystemMapCoeff, homotopyFiberLocalSystemObjIso,
    homotopyFiberLocalSystem]

/-- The identity transformation acts trivially on local systems. -/
@[simp]
theorem homotopyFiberLocalSystemMapCoeff_id :
    p.homotopyFiberLocalSystemMapCoeff F hF hF (𝟙 F) = 𝟙 _ := by
  ext b
  simp

/-- Coefficient changes compose whenever the intermediate functor is homotopy invariant. -/
@[reassoc]
theorem homotopyFiberLocalSystemMapCoeff_comp {K : TopCat.{u} ⥤ D}
    (hK : ∀ ⦃X Y : TopCat.{u}⦄ ⦃f g : X ⟶ Y⦄, f.hom.Homotopic g.hom → K.map f = K.map g)
    (η : F ⟶ G) (θ : G ⟶ K) :
    p.homotopyFiberLocalSystemMapCoeff F hF hK (η ≫ θ) =
      p.homotopyFiberLocalSystemMapCoeff F hF hG η ≫
        p.homotopyFiberLocalSystemMapCoeff G hG hK θ := by
  ext b
  simp

end ContinuousMap

namespace ContinuousMap.Homotopy

variable {p : C(E, B)} {p' : C(E', B')} {a : C(E, E')} {g : C(B, B')}
  (H : (p'.comp a).Homotopy (g.comp p))

/-- A homotopy-commutative square induces a morphism of local systems over the source base.
The component over `b` applies `F` to the induced map of homotopy fibres. -/
def homotopyFiberLocalSystemMap :
    p.homotopyFiberLocalSystem F hF ⟶ FundamentalGroupoid.map g ⋙
      p'.homotopyFiberLocalSystem F hF where
  app b := F.map (TopCat.ofHom (H.mappingPathFiberSqMap b.as))
  naturality {x y} q := by
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    -- Evaluate both quotient lifts on the representative and its image under g.
    have he := hF
      (f := TopCat.ofHom (MappingPathFiber.transport p γ) ≫
        TopCat.ofHom (H.mappingPathFiberSqMap y.as))
      (g := TopCat.ofHom (H.mappingPathFiberSqMap x.as) ≫
        TopCat.ofHom (MappingPathFiber.transport p' (γ.map g.continuous)))
      ((H.mappingPathFiberSqMap_comp_transport_homotopicWith γ).map HomotopyWith.toHomotopy)
    rw [F.map_comp, F.map_comp] at he
    exact he

/-- Each component is induced by the map of homotopy fibres of the square. -/
@[simp]
theorem homotopyFiberLocalSystemMap_app (b : FundamentalGroupoid B) :
    (H.homotopyFiberLocalSystemMap F hF).app b =
      (p.homotopyFiberLocalSystemObjIso F hF b).hom ≫
        F.map (TopCat.ofHom (H.mappingPathFiberSqMap b.as)) ≫
          (p'.homotopyFiberLocalSystemObjIso F hF (.mk (g b.as))).inv := by
  simp only [homotopyFiberLocalSystemObjIso, homotopyFiberLocalSystem, Iso.refl_hom, Iso.refl_inv,
    Category.id_comp, Category.comp_id]
  -- Pullback along FundamentalGroupoid.map g evaluates the target fibre at g b.as.
  rfl

/-- On a strictly commutative square the constant homotopy gives the ordinary map of
mapping-path fibres, with no extra segment. -/
theorem homotopyFiberLocalSystemMap_refl_app (h : p'.comp a = g.comp p)
    (b : FundamentalGroupoid B) :
    (((Homotopy.refl (p'.comp a)).cast rfl h).homotopyFiberLocalSystemMap F hF).app b =
      (p.homotopyFiberLocalSystemObjIso F hF b).hom ≫
        F.map (TopCat.ofHom (MappingPathFiber.map a g h.symm (rfl : g b.as = _))) ≫
          (p'.homotopyFiberLocalSystemObjIso F hF (.mk (g b.as))).inv := by
  rw [homotopyFiberLocalSystemMap_app]
  congr 2
  exact hF (mappingPathFiberSqMap_refl_homotopic_map h b.as)

/-- The identity square acts as the identity at every point. Use this before the general
component rule `homotopyFiberLocalSystemMap_app` expands the square. -/
theorem homotopyFiberLocalSystemMap_id_app (p : C(E, B)) (b : FundamentalGroupoid B) :
    (((Homotopy.refl (p.comp (.id E))).cast rfl
      ((comp_id p).trans (id_comp p).symm)).homotopyFiberLocalSystemMap F hF).app b =
      𝟙 ((p.homotopyFiberLocalSystem F hF).obj b) := by
  rw [homotopyFiberLocalSystemMap_refl_app]
  simp only [MappingPathFiber.map_id, ContinuousMap.id_apply,
    homotopyFiberLocalSystemObjIso, homotopyFiberLocalSystem, FundamentalGroupoid.map,
    Functor.comp_obj, Iso.refl_hom, Iso.refl_inv, Category.id_comp]
  -- With the identity base map, the source and target are the same mapping-path fibre.
  erw [TopCat.ofHom_id, F.map_id, Category.id_comp]

/-- Pasting two squares acts by the composite on local coefficients. -/
theorem homotopyFiberLocalSystemMap_pasteHoriz_app
    {p'' : C(E'', B'')} {a' : C(E', E'')} {g' : C(B', B'')}
    (H' : (p''.comp a').Homotopy (g'.comp p')) (b : FundamentalGroupoid B) :
    ((H.pasteHoriz H').homotopyFiberLocalSystemMap F hF).app b =
      (H.homotopyFiberLocalSystemMap F hF).app b ≫
        (H'.homotopyFiberLocalSystemMap F hF).app (.mk (g b.as)) := by
  -- Evaluation of the pullback at b uses the composite base map.
  exact (hF (f := TopCat.ofHom ((H.pasteHoriz H').mappingPathFiberSqMap b.as))
    (g := TopCat.ofHom (H.mappingPathFiberSqMap b.as) ≫
      TopCat.ofHom (H'.mappingPathFiberSqMap (g b.as)))
    ((H.mappingPathFiberSqMap_pasteHoriz_homotopicWith H' b.as).map
      HomotopyWith.toHomotopy)).trans (F.map_comp _ _)

/-- The map associated to a square commutes with changes of the functor on fibres. -/
@[reassoc]
theorem homotopyFiberLocalSystemMap_naturality_coeff {G : TopCat.{u} ⥤ D}
    (hG : ∀ ⦃X Y : TopCat.{u}⦄ ⦃f g : X ⟶ Y⦄, f.hom.Homotopic g.hom → G.map f = G.map g)
    (η : F ⟶ G) :
    H.homotopyFiberLocalSystemMap F hF ≫
        Functor.whiskerLeft (FundamentalGroupoid.map g)
          (p'.homotopyFiberLocalSystemMapCoeff F hF hG η) =
      p.homotopyFiberLocalSystemMapCoeff F hF hG η ≫ H.homotopyFiberLocalSystemMap G hG := by
  ext b
  -- The target functor is pulled back along the map of fundamental groupoids.
  erw [NatTrans.comp_app, NatTrans.comp_app]
  simp only [Functor.whiskerLeft_app, homotopyFiberLocalSystemMap_app,
    homotopyFiberLocalSystemMapCoeff_app, Functor.comp_obj, FundamentalGroupoid.map,
    Category.assoc, Iso.inv_hom_id_assoc, NatTrans.naturality_assoc]

/-- Homotopy base change for the local system of a functor inverting weak equivalences. -/
theorem isIso_homotopyFiberLocalSystemMap (h : H.IsHomotopyCartesian)
    (hW : TauCeti.TopCat.weakEquivalences.IsInvertedBy F) :
    IsIso (H.homotopyFiberLocalSystemMap F hF) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro b
  simp only [homotopyFiberLocalSystemMap_app, Functor.comp_obj, FundamentalGroupoid.map,
    isIso_comp_left_iff, isIso_comp_right_iff]
  exact hW (TopCat.ofHom (H.mappingPathFiberSqMap b.as))
    ((TauCeti.TopCat.mem_weakEquivalences_iff _).mpr
      ((H.isHomotopyCartesian_iff_forall_mappingPathFiber.mp h) b.as))

/-- A homotopy of strictly commutative squares identifies the two maps of local systems
after transport along the base homotopy. This applies in particular to a lifted cellular
approximation of the base map. -/
@[reassoc]
theorem homotopyFiberLocalSystemMap_comp_homotopicMapsNatIso
    {a' : C(E, E')} {g' : C(B, B')}
    (A : a.Homotopy a') (G : g.Homotopy g')
    (hs : ∀ t x, G (t, p x) = p' (A (t, x))) :
    ((Homotopy.refl (p'.comp a)).cast rfl
      (ContinuousMap.ext fun x ↦ by simpa using (hs 0 x).symm :
        p'.comp a = g.comp p)).homotopyFiberLocalSystemMap F hF ≫
      Functor.whiskerRight (FundamentalGroupoidFunctor.homotopicMapsNatIso G)
        (p'.homotopyFiberLocalSystem F hF) =
    ((Homotopy.refl (p'.comp a')).cast rfl
      (ContinuousMap.ext fun x ↦ by simpa using (hs 1 x).symm :
        p'.comp a' = g'.comp p)).homotopyFiberLocalSystemMap F hF := by
  ext b
  simp only [NatTrans.comp_app, Functor.whiskerRight_app,
    FundamentalGroupoidFunctor.homotopicMapsNatIso_app, homotopyFiberLocalSystemMap_refl_app]
  -- The component of the whiskered transformation is the class of the trace.
  erw [homotopyFiberLocalSystem_map_mk F hF p' (G.evalAt b.as)]
  simp only [Functor.comp_obj, FundamentalGroupoid.map, Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  rw [← Category.assoc, ← F.map_comp]
  congr 1
  exact hF (MappingPathFiber.transport_comp_map_homotopic A G hs b.as)

end ContinuousMap.Homotopy
