/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.LinearAlgebra.Submodule.Relation.Regular.Graph
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Representation
public import TauCeti.RepresentationTheory.Quiver.Representation.WordRelation

/-!
# Recovering the Laurent parameter of a Kronecker band

The two arrows of the Kronecker representation attached to a Laurent module act by
`a = T` and `b = 1`. The period `b⁻¹a` traverses the first arrow and returns along
the second. Its relation is the graph of multiplication by `T`, so the periodic
filtration functor recovers the parameter naturally in maps of Laurent modules.

This is the two-arrow case of W. Crawley-Boevey, *Classification of modules for
infinite-dimensional string algebras*, Lemma 8.5(ii). We use `kroneckerRep` and
`QuiverRep.periodicFiltrationFunctor` over an arbitrary commutative ring.
`ModuleCat.kroneckerBandEquiv` upgrades `LinearEquiv.graphRelRegularEquiv` to a Laurent-linear map.

The band functor is fully faithful and linear over the coefficient ring. In the Kronecker
case of the cyclic overlap in H. Krause, *Maps between tree and band modules*, pp. 190–191,
the identity arrow identifies the two components of a morphism. The other arrow makes
their common value intertwine the Laurent variables. This argument works for arbitrary
Laurent modules, without a choice of Jordan form.
-/

public section

namespace TauCeti

open CategoryTheory LaurentPolynomial Submodule Quiver.Kronecker QuiverRep

universe u v

/-- The based period traversing arrow zero and returning along arrow one. -/
abbrev Quiver.Kronecker.bandPath :
    _root_.Quiver.Path (_root_.Quiver.Symmetrify.of.obj (src : Quiver.Kronecker (Fin 2)))
      (_root_.Quiver.Symmetrify.of.obj (src : Quiver.Kronecker (Fin 2))) :=
  (arrow (0 : Fin 2)).toPos.toPath.cons (arrow (1 : Fin 2)).toNeg

noncomputable section

variable (R : Type u) [CommRing R]

-- Restrict the scalars of each parameter along the coefficient inclusion.
attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

local notation "τ" V:max => DistribMulAction.toLinearEquiv R V (genericUnit R)

/-- The Kronecker representation with the underlying module at both vertices,
multiplication by `T` on arrow zero and the identity on arrow one. -/
-- Both vertices must reduce to `V` for the arrow and quotient formulas to typecheck.
@[expose]
def kroneckerBandFunctor : ModuleCat.{v} R[T;T⁻¹] ⥤ QuiverRep R (Quiver.Kronecker (Fin 2)) where
  obj V := kroneckerRep R (ModuleCat.of R V) (ModuleCat.of R V) fun i =>
    if i = 0 then ModuleCat.ofHom (τ V).toLinearMap else 𝟙 _
  map {V W} f := kroneckerRepHom (ModuleCat.ofHom (f.hom.restrictScalars R))
    (ModuleCat.ofHom (f.hom.restrictScalars R)) (by
      intro i
      by_cases h : i = 0
      · ext x
        simp [h]
      · simp [h])
  map_id V := by
    apply kroneckerRep_hom_ext <;> simp
  map_comp f g := by
    apply kroneckerRep_hom_ext <;> simp

variable {R} (V W : ModuleCat.{v} R[T;T⁻¹])

@[simp]
theorem _root_.ModuleCat.kroneckerBandFunctor_obj_obj_src :
    ((kroneckerBandFunctor R).obj V).obj src = ModuleCat.of R V := (rfl)

@[simp]
theorem _root_.ModuleCat.kroneckerBandFunctor_obj_obj_tgt :
    ((kroneckerBandFunctor R).obj V).obj tgt = ModuleCat.of R V := (rfl)

-- As for `kroneckerLineRep`, use the elementwise formulas for simplification
-- so the bundled maps do not rewrite inside their own application lemmas.
/-- Arrow zero acts by the Laurent variable and arrow one acts by the identity. -/
theorem _root_.ModuleCat.kroneckerBandFunctor_obj_map_arrowPath (i : Fin 2) :
    ((kroneckerBandFunctor R).obj V).map (arrowPath i) =
      if i = 0 then ModuleCat.ofHom (τ V).toLinearMap else 𝟙 _ :=
  kroneckerRep_map_arrowPath _ _ _ i

/-- The arrow action on vectors of the parameter module. -/
@[simp]
theorem _root_.ModuleCat.kroneckerBandFunctor_obj_map_arrowPath_apply (i : Fin 2) (x : V) :
    (((kroneckerBandFunctor R).obj V).map (arrowPath i)).hom x =
      if i = 0 then (T 1 : R[T;T⁻¹]) • x else x := by
  rw [ModuleCat.kroneckerBandFunctor_obj_map_arrowPath]
  split
  · exact genericUnit_smul R x
  · exact ModuleCat.id_apply (ModuleCat.of R V) x

variable {V W}

/-- The source component is the parameter map with scalars restricted to `R`. -/
theorem _root_.ModuleCat.Hom.kroneckerBandFunctor_map_app_src (f : V ⟶ W) :
    ((kroneckerBandFunctor R).map f).app src = ModuleCat.ofHom (f.hom.restrictScalars R) :=
  kroneckerRepHom_app_src _ _ _

/-- The target component is the same restricted map. -/
theorem _root_.ModuleCat.Hom.kroneckerBandFunctor_map_app_tgt (f : V ⟶ W) :
    ((kroneckerBandFunctor R).map f).app tgt = ModuleCat.ofHom (f.hom.restrictScalars R) :=
  kroneckerRepHom_app_tgt _ _ _

@[simp]
theorem _root_.ModuleCat.Hom.kroneckerBandFunctor_map_app_src_apply (f : V ⟶ W) (x : V) :
    (((kroneckerBandFunctor R).map f).app src).hom x = f.hom x := by
  erw [ModuleCat.Hom.kroneckerBandFunctor_map_app_src, ModuleCat.hom_ofHom,
    LinearMap.restrictScalars_apply]

@[simp]
theorem _root_.ModuleCat.Hom.kroneckerBandFunctor_map_app_tgt_apply (f : V ⟶ W) (x : V) :
    (((kroneckerBandFunctor R).map f).app tgt).hom x = f.hom x := by
  erw [ModuleCat.Hom.kroneckerBandFunctor_map_app_tgt, ModuleCat.hom_ofHom,
    LinearMap.restrictScalars_apply]

variable (V)

/-- One period gives the graph of multiplication by the Laurent variable. -/
theorem _root_.ModuleCat.wordRel_kroneckerBandFunctor_obj :
    wordRel ((kroneckerBandFunctor R).obj V) bandPath = (τ V).toLinearMap.graph := by
  -- The path uses vertices of the doubled quiver. The arrow maps use the same
  -- vertices as objects of the path category.
  erw [bandPath, wordRel_cons, wordRel_toPath, letterRel_inl, letterRel_inr]
  erw [toPath_arrow, toPath_arrow, ModuleCat.kroneckerBandFunctor_obj_map_arrowPath,
    ModuleCat.kroneckerBandFunctor_obj_map_arrowPath]
  simp only [↓reduceIte]
  erw [ModuleCat.hom_ofHom, ModuleCat.hom_id]
  erw [relInv_graph_id]
  exact relComp_graph_id _

/-- All vectors admit a bi-infinite trajectory along the band period. -/
@[simp]
theorem _root_.ModuleCat.relSharp_wordRel_kroneckerBandFunctor_obj :
    (wordRel ((kroneckerBandFunctor R).obj V) bandPath).relSharp = ⊤ := by
  erw [ModuleCat.wordRel_kroneckerBandFunctor_obj, LinearEquiv.relSharp_graph]

/-- The parameter of a Kronecker band, recovered by the periodic filtration. -/
def _root_.ModuleCat.kroneckerBandEquiv :
    (wordRel ((kroneckerBandFunctor R).obj V) bandPath).RelRegular ≃ₗ[R[T;T⁻¹]] V :=
  (relRegularLaurentCongr V.wordRel_kroneckerBandFunctor_obj).trans
    ((τ V).graphRelRegularLaurentEquiv fun x => by
      rw [DistribMulAction.toLinearEquiv_apply, genericUnit_smul])

/-- Recovery reads the vector representing a regular class. -/
@[simp]
theorem _root_.ModuleCat.kroneckerBandEquiv_apply_mk
    (x : (wordRel ((kroneckerBandFunctor R).obj V) bandPath).relSharp) :
    V.kroneckerBandEquiv (Submodule.Quotient.mk x) = x.val := by
  -- The quotient uses the vertex of the doubled path, definitionally the module `V`.
  erw [ModuleCat.kroneckerBandEquiv, LinearEquiv.trans_apply, relRegularLaurentCongr_apply,
    relRegularCongr_apply_mk, LinearEquiv.graphRelRegularLaurentEquiv_apply,
    LinearEquiv.graphRelRegularEquiv_apply_mk]

/-- The inverse sends a vector to its regular class. -/
@[simp]
theorem _root_.ModuleCat.kroneckerBandEquiv_symm_apply (x : V) :
    V.kroneckerBandEquiv.symm x =
      Submodule.Quotient.mk (⟨x, V.relSharp_wordRel_kroneckerBandFunctor_obj.ge mem_top⟩ :
        (wordRel ((kroneckerBandFunctor R).obj V) bandPath).relSharp) := by
  apply V.kroneckerBandEquiv.injective
  rw [LinearEquiv.apply_symm_apply, ModuleCat.kroneckerBandEquiv_apply_mk]

variable {V}

/-- A morphism of parameters acts by the same map on the recovered modules. -/
theorem _root_.ModuleCat.Hom.kroneckerBandEquiv_naturality (f : V ⟶ W)
    (x : (wordRel ((kroneckerBandFunctor R).obj V) bandPath).RelRegular) :
    W.kroneckerBandEquiv
      (((periodicFiltrationFunctor R bandPath).map ((kroneckerBandFunctor R).map f)).hom x) =
        f.hom (V.kroneckerBandEquiv x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  erw [periodicFiltrationFunctor_map_hom_apply, relRegularLaurentMap_apply,
    relRegularMap_apply_mk, ModuleCat.kroneckerBandEquiv_apply_mk,
    ModuleCat.kroneckerBandEquiv_apply_mk]
  dsimp only
  erw [homVertex_def, ModuleCat.Hom.kroneckerBandFunctor_map_app_src_apply]

/-- The periodic filtration is a left inverse to the Kronecker band functor
up to natural isomorphism. -/
def kroneckerBandPeriodicIso (R : Type u) [CommRing R] :
    kroneckerBandFunctor.{u, v} R ⋙ periodicFiltrationFunctor R bandPath ≅
      𝟭 (ModuleCat.{v} R[T;T⁻¹]) :=
  NatIso.ofComponents (fun V => V.kroneckerBandEquiv.toModuleIso) (by
    intro V W f
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp]
    exact LinearMap.ext f.kroneckerBandEquiv_naturality)

@[simp]
theorem _root_.ModuleCat.kroneckerBandPeriodicIso_hom_app (V : ModuleCat.{v} R[T;T⁻¹]) :
    (kroneckerBandPeriodicIso R).hom.app V = V.kroneckerBandEquiv.toModuleIso.hom := (rfl)

@[simp]
theorem _root_.ModuleCat.kroneckerBandPeriodicIso_inv_app (V : ModuleCat.{v} R[T;T⁻¹]) :
    (kroneckerBandPeriodicIso R).inv.app V = V.kroneckerBandEquiv.toModuleIso.inv := (rfl)

section Morphisms

open scoped ModuleCat.Algebra

/-- A morphism between Kronecker bands has the same component at both vertices. -/
theorem _root_.CategoryTheory.NatTrans.kroneckerBand_app_tgt
    (f : (kroneckerBandFunctor R).obj V ⟶ (kroneckerBandFunctor R).obj W) :
    f.app tgt = f.app src := by
  have h := f.naturality (arrowPath (1 : Fin 2))
  simp only [ModuleCat.kroneckerBandFunctor_obj_map_arrowPath, one_ne_zero, ↓reduceIte] at h
  exact (Category.id_comp _).symm.trans (h.trans (Category.comp_id _))

instance : (kroneckerBandFunctor.{u, v} R).Faithful :=
  Functor.Faithful.of_comp_iso (kroneckerBandPeriodicIso R)

/-- Every morphism between Kronecker bands comes from a map of Laurent modules. -/
instance : (kroneckerBandFunctor.{u, v} R).Full where
  map_surjective {V W} f := by
    let g : V →ₗ[R] W := (f.app src).hom
    have hg (x : V) : g ((T 1 : R[T;T⁻¹]) • x) = (T 1 : R[T;T⁻¹]) • g x := by
      have h : (f.app tgt).hom ((((kroneckerBandFunctor R).obj V).map (arrowPath 0)).hom x) =
          (((kroneckerBandFunctor R).obj W).map (arrowPath 0)).hom ((f.app src).hom x) :=
        NatTrans.naturality_apply f (arrowPath (0 : Fin 2)) x
      rw [f.kroneckerBand_app_tgt, ModuleCat.kroneckerBandFunctor_obj_map_arrowPath_apply] at h
      exact h.trans (W.kroneckerBandFunctor_obj_map_arrowPath_apply 0 _)
    let p : V →ₗ[R[T;T⁻¹]] W :=
      { toAddHom := g.toAddHom
        map_smul' := g.map_smul_of_map_T_one_smul (AlgHom.id R R[T;T⁻¹]) hg }
    -- Restricting the scalars of p recovers g with the same underlying additive map.
    refine ⟨ModuleCat.ofHom p, kroneckerRep_hom_ext ?_ ?_⟩
    · rw [ModuleCat.Hom.kroneckerBandFunctor_map_app_src]
      rfl
    · rw [ModuleCat.Hom.kroneckerBandFunctor_map_app_tgt, f.kroneckerBand_app_tgt]
      rfl

/-- The inverse on morphisms reads the source component. -/
@[simp]
theorem _root_.CategoryTheory.NatTrans.kroneckerBandFunctor_preimage_apply
    (f : (kroneckerBandFunctor R).obj V ⟶ (kroneckerBandFunctor R).obj W) (x : V) :
    ((kroneckerBandFunctor R).preimage f).hom x = (f.app src).hom x := by
  rw [← ModuleCat.Hom.kroneckerBandFunctor_map_app_src_apply, Functor.map_preimage]

instance : (kroneckerBandFunctor.{u, v} R).Additive where
  map_add := by
    intros
    apply kroneckerRep_hom_ext <;>
      simp only [NatTrans.kroneckerBand_app_tgt, NatTrans.app_add,
        ModuleCat.Hom.kroneckerBandFunctor_map_app_src, ModuleCat.hom_add,
        LinearMap.restrictScalars_add] <;> exact ModuleCat.ofHom_add _ _

instance : (kroneckerBandFunctor.{u, v} R).Linear R where
  map_smul f r := by
    apply kroneckerRep_hom_ext <;>
      simp only [NatTrans.kroneckerBand_app_tgt, NatTrans.app_smul,
        ModuleCat.Hom.kroneckerBandFunctor_map_app_src, ModuleCat.hom_smul,
        LinearMap.restrictScalars_smul] <;>
      exact ModuleCat.hom_ext
        (ModuleCat.hom_smul r (ModuleCat.ofHom (f.hom.restrictScalars R))).symm

end Morphisms

end

end TauCeti
