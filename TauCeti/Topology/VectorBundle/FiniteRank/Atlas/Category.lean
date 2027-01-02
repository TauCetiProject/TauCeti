/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Retract
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Topology.Algebra.Module.Equiv.Fin

/-!
# Morphisms of variable-rank bundle atlases

The objects `FiniteRankAtlas 𝕜 X` form a category whose morphisms are fibrewise linear
maps continuous on the reconstructed total spaces. The ranks of the source and target
may differ and need not be bounded. Neither compactness nor separation assumptions on
the base are needed.

`totalSpaceFunctor` faithfully realizes these morphisms as continuous maps, while
`fiberFunctor` evaluates them as linear maps. `isoMk` constructs bundle isomorphisms
from fibrewise linear equivalences with continuous forward and inverse total-space
maps. Conversely, applying these functors to an isomorphism gives a native
`ModuleCat` linear equivalence and a `TopCat` homeomorphism. In particular such an
isomorphism preserves rank. On the fibres themselves it is the continuous linear equivalence
`CategoryTheory.Iso.finiteRankAtlasFiberEquiv`. A retract of an atlas is, on every fibre, included
as the range of its idempotent (`CategoryTheory.Retract.finiteRankAtlas_range_fiberMap_i`), whose
dimension is therefore the rank of the retract
(`CategoryTheory.Retract.finiteRankAtlas_finrank_range_fiberMap_r_comp_i`).

The topology used here is the glued native vector-bundle-core topology from
`FiniteRankAtlas.totalSpaceHomeomorph`, not the product topology on the coordinates.
-/

public section

open Bundle CategoryTheory

namespace TauCeti.FiniteRankAtlas

universe u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
  {X : Type u} [TopologicalSpace X]

/-- A morphism of variable-rank bundle atlases is a linear map on each fibre whose
induced map on the reconstructed total spaces is continuous. -/
@[ext]
structure Hom (A D : FiniteRankAtlas 𝕜 X) where
  /-- The linear map on each actual reconstructed fibre. -/
  fiberMap (x : X) : A.Fiber x →ₗ[𝕜] D.Fiber x
  /-- Continuity is measured in the glued bundle topologies. -/
  continuous_totalSpaceMap : Continuous (fun p : TotalSpace Unit A.Fiber =>
    (⟨p.proj, fiberMap p.proj p.snd⟩ : TotalSpace Unit D.Fiber))

namespace Hom

variable {A D C : FiniteRankAtlas 𝕜 X}

/-- The continuous total-space map of a bundle morphism. -/
def totalSpaceMap (f : Hom A D) : C(TotalSpace Unit A.Fiber, TotalSpace Unit D.Fiber) :=
  ⟨_, f.continuous_totalSpaceMap⟩

@[simp] theorem totalSpaceMap_mk (f : Hom A D) (x : X) (v : A.Fiber x) :
    f.totalSpaceMap ⟨x, v⟩ = ⟨x, f.fiberMap x v⟩ := (rfl)

@[simp] theorem proj_totalSpaceMap (f : Hom A D) (p : TotalSpace Unit A.Fiber) :
    (f.totalSpaceMap p).proj = p.proj := (rfl)

end Hom

/-- The category of small variable-rank atlases with genuine continuous linear
bundle maps. For real or complex scalars both objects and morphisms lie in `Type u`. -/
instance : Category (FiniteRankAtlas 𝕜 X) where
  Hom := Hom
  id A :=
    { fiberMap _ := LinearMap.id
      continuous_totalSpaceMap := continuous_id }
  comp f g :=
    { fiberMap x := (g.fiberMap x).comp (f.fiberMap x)
      continuous_totalSpaceMap := g.continuous_totalSpaceMap.comp f.continuous_totalSpaceMap }
  id_comp f := by ext x v; rfl
  comp_id f := by ext x v; rfl
  assoc f g h := by ext x v; rfl

variable {A D C : FiniteRankAtlas 𝕜 X}

/-- Bundle morphisms are determined by their maps on every fibre. -/
@[ext] theorem hom_ext {f g : A ⟶ D}
    (h : ∀ x, f.fiberMap x = g.fiberMap x) : f = g :=
  Hom.ext (funext h)

@[simp] theorem fiberMap_id (A : FiniteRankAtlas 𝕜 X) (x : X) :
    (𝟙 A : A ⟶ A).fiberMap x = LinearMap.id := (rfl)

@[simp] theorem fiberMap_comp (f : A ⟶ D) (g : D ⟶ C) (x : X) :
    (f ≫ g).fiberMap x = (g.fiberMap x).comp (f.fiberMap x) := (rfl)

@[simp] theorem totalSpaceMap_id (A : FiniteRankAtlas 𝕜 X) :
    (𝟙 A : A ⟶ A).totalSpaceMap = ContinuousMap.id _ := (rfl)

@[simp] theorem totalSpaceMap_comp (f : A ⟶ D) (g : D ⟶ C) :
    (f ≫ g).totalSpaceMap = g.totalSpaceMap.comp f.totalSpaceMap := (rfl)

namespace Hom

/-- Every fibre map of an atlas morphism is continuous, without assuming completeness of `𝕜`. -/
@[continuity, fun_prop]
theorem continuous_fiberMap (f : A ⟶ D) (x : X) : Continuous (f.fiberMap x) :=
  (D.isInducing_mk x).continuous_iff.2 <|
    f.continuous_totalSpaceMap.comp (A.isInducing_mk x).continuous

/-- The continuous linear map on the fibre at `x` induced by an atlas morphism. -/
def fiberCLM (f : A ⟶ D) (x : X) : A.Fiber x →L[𝕜] D.Fiber x :=
  ⟨f.fiberMap x, f.continuous_fiberMap x⟩

@[simp] theorem coe_fiberCLM (f : A ⟶ D) (x : X) :
    (f.fiberCLM x : A.Fiber x →ₗ[𝕜] D.Fiber x) = f.fiberMap x := (rfl)

@[simp] theorem fiberCLM_apply (f : A ⟶ D) (x : X) (v : A.Fiber x) :
    f.fiberCLM x v = f.fiberMap x v := (rfl)

/-- The map on total spaces given by the continuous linear fibre maps of a morphism is
continuous. -/
theorem continuous_totalSpaceMk_fiberCLM (f : A ⟶ D) :
    Continuous fun p : TotalSpace Unit A.Fiber ↦
      TotalSpace.mk' (E := D.Fiber) Unit p.proj (f.fiberCLM p.proj p.snd) :=
  f.continuous_totalSpaceMap.congr fun p ↦ by rw [fiberCLM_apply]

end Hom

@[simp] theorem fiberCLM_id (A : FiniteRankAtlas 𝕜 X) (x : X) :
    Hom.fiberCLM (𝟙 A) x = ContinuousLinearMap.id 𝕜 (A.Fiber x) := (rfl)

@[simp] theorem fiberCLM_comp (f : A ⟶ D) (g : D ⟶ C) (x : X) :
    Hom.fiberCLM (f ≫ g) x = (g.fiberCLM x).comp (f.fiberCLM x) := (rfl)

/-- The bundle map given by an equality of atlases reindexes coordinates along the equality of ranks
on every fibre. -/
@[simp] theorem fiberCLM_eqToHom (h : A = D) (x : X) :
    Hom.fiberCLM (eqToHom h) x =
      (ContinuousLinearEquiv.piCongrLeft 𝕜 (fun _ : Fin (D.rank x) ↦ 𝕜)
        (finCongr (congrArg (fun B ↦ B.rank x) h))).toContinuousLinearMap := by
  subst h
  ext v i
  rw [eqToHom_refl, fiberCLM_id, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.piCongrLeft_finCongr_apply, Fin.cast_eq_self]

/-- Bundle morphisms are determined by their continuous linear maps on every fibre. -/
theorem hom_ext_fiberCLM {f g : A ⟶ D} (h : ∀ x, f.fiberCLM x = g.fiberCLM x) : f = g :=
  hom_ext fun x ↦ by rw [← Hom.coe_fiberCLM, h, Hom.coe_fiberCLM]

/-- Passing to the continuous maps of total spaces is faithful. -/
theorem totalSpaceMap_injective : Function.Injective (Hom.totalSpaceMap (A := A) (D := D)) := by
  intro f g h
  apply hom_ext
  intro x
  apply LinearMap.ext
  intro v
  have hp := congrArg (fun k => k ⟨x, v⟩) h
  exact (TotalSpace.mk_inj.mp hp)

/-- Realize bundle atlases and their morphisms as topological spaces and continuous maps. -/
-- Expose the object assignment so morphism types reduce to the reconstructed total spaces.
@[expose] def totalSpaceFunctor : FiniteRankAtlas 𝕜 X ⥤ TopCat.{max u v} where
  obj A := TopCat.of (TotalSpace Unit A.Fiber)
  map f := TopCat.ofHom f.totalSpaceMap

@[simp] theorem totalSpaceFunctor_obj (A : FiniteRankAtlas 𝕜 X) :
    totalSpaceFunctor.obj A = TopCat.of (TotalSpace Unit A.Fiber) := (rfl)

@[simp] theorem totalSpaceFunctor_map_apply (f : A ⟶ D) (p : TotalSpace Unit A.Fiber) :
    totalSpaceFunctor.map f p = f.totalSpaceMap p := (rfl)

instance : (totalSpaceFunctor (𝕜 := 𝕜) (X := X)).Faithful where
  map_injective h := totalSpaceMap_injective (congrArg TopCat.Hom.hom h)

/-- Evaluate an atlas and its morphisms on the fibre at a base point. -/
-- Expose the object assignment so evaluated morphisms act on the original coordinate fibres.
@[expose] def fiberFunctor (x : X) : FiniteRankAtlas 𝕜 X ⥤ ModuleCat.{v} 𝕜 where
  obj A := ModuleCat.of 𝕜 (A.Fiber x)
  map f := ModuleCat.ofHom (f.fiberMap x)

@[simp] theorem fiberFunctor_obj (x : X) (A : FiniteRankAtlas 𝕜 X) :
    (fiberFunctor x).obj A = ModuleCat.of 𝕜 (A.Fiber x) := (rfl)

@[simp] theorem fiberFunctor_map_apply (x : X) (f : A ⟶ D) (v : A.Fiber x) :
    (fiberFunctor x).map f v = f.fiberMap x v := (rfl)

end TauCeti.FiniteRankAtlas

namespace CategoryTheory.Iso

open TauCeti

universe u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
  {X : Type u} [TopologicalSpace X] {A D : FiniteRankAtlas 𝕜 X}

/-- Isomorphic atlases have the same locally constant rank, even on noncompact
or disconnected bases. -/
theorem finiteRankAtlas_rank_eq (e : A ≅ D) : A.rank = D.rank := by
  ext x
  calc
    A.rank x = Module.finrank 𝕜 ((FiniteRankAtlas.fiberFunctor x).obj A) :=
      (Module.finrank_fin_fun 𝕜).symm
    _ = Module.finrank 𝕜 ((FiniteRankAtlas.fiberFunctor x).obj D) :=
      ((FiniteRankAtlas.fiberFunctor x).mapIso e).toLinearEquiv.finrank_eq
    _ = D.rank x := Module.finrank_fin_fun 𝕜

/-- The isomorphism of fibres at `x` given by an isomorphism of atlases. -/
def finiteRankAtlasFiberEquiv (e : A ≅ D) (x : X) : A.Fiber x ≃L[𝕜] D.Fiber x :=
  .ofContinuousLinearMap (e.hom.fiberCLM x) (e.inv.fiberCLM x)
    (by rw [← FiniteRankAtlas.fiberCLM_comp, e.inv_hom_id, FiniteRankAtlas.fiberCLM_id])
    (by rw [← FiniteRankAtlas.fiberCLM_comp, e.hom_inv_id, FiniteRankAtlas.fiberCLM_id])

@[simp] theorem finiteRankAtlasFiberEquiv_apply (e : A ≅ D) (x : X) (v : A.Fiber x) :
    e.finiteRankAtlasFiberEquiv x v = e.hom.fiberMap x v := (rfl)

@[simp] theorem coe_finiteRankAtlasFiberEquiv (e : A ≅ D) (x : X) :
    (e.finiteRankAtlasFiberEquiv x : A.Fiber x →L[𝕜] D.Fiber x) = e.hom.fiberCLM x := (rfl)

@[simp] theorem finiteRankAtlasFiberEquiv_symm_apply (e : A ≅ D) (x : X) (v : D.Fiber x) :
    (e.finiteRankAtlasFiberEquiv x).symm v = e.inv.fiberMap x v := (rfl)

@[simp] theorem coe_finiteRankAtlasFiberEquiv_symm (e : A ≅ D) (x : X) :
    ((e.finiteRankAtlasFiberEquiv x).symm : D.Fiber x →L[𝕜] A.Fiber x) = e.inv.fiberCLM x := (rfl)

@[simp] theorem finiteRankAtlasFiberEquiv_symm (e : A ≅ D) (x : X) :
    e.symm.finiteRankAtlasFiberEquiv x = (e.finiteRankAtlasFiberEquiv x).symm := (rfl)

@[simp] theorem finiteRankAtlasFiberEquiv_refl (A : FiniteRankAtlas 𝕜 X) (x : X) :
    (Iso.refl A).finiteRankAtlasFiberEquiv x = .refl 𝕜 (A.Fiber x) := by
  refine ContinuousLinearEquiv.ext (funext fun v ↦ ?_)
  rw [finiteRankAtlasFiberEquiv_apply, refl_hom, FiniteRankAtlas.fiberMap_id, LinearMap.id_apply,
    ContinuousLinearEquiv.refl_apply]

@[simp] theorem finiteRankAtlasFiberEquiv_trans {C : FiniteRankAtlas 𝕜 X} (e : A ≅ D) (e' : D ≅ C)
    (x : X) : (e ≪≫ e').finiteRankAtlasFiberEquiv x =
      (e.finiteRankAtlasFiberEquiv x).trans (e'.finiteRankAtlasFiberEquiv x) := by
  refine ContinuousLinearEquiv.ext (funext fun v ↦ ?_)
  rw [ContinuousLinearEquiv.trans_apply]
  simp only [finiteRankAtlasFiberEquiv_apply, trans_hom, FiniteRankAtlas.fiberMap_comp,
    LinearMap.comp_apply]

/-- The inverse of an isomorphism of atlases undoes it on every fibre. -/
@[simp] theorem finiteRankAtlas_fiberMap_hom_inv_id (e : A ≅ D) (x : X) :
    e.inv.fiberMap x ∘ₗ e.hom.fiberMap x = LinearMap.id := by
  rw [← FiniteRankAtlas.fiberMap_comp, e.hom_inv_id, FiniteRankAtlas.fiberMap_id]

/-- An isomorphism of atlases undoes its inverse on every fibre. -/
@[simp] theorem finiteRankAtlas_fiberMap_inv_hom_id (e : A ≅ D) (x : X) :
    e.hom.fiberMap x ∘ₗ e.inv.fiberMap x = LinearMap.id :=
  e.symm.finiteRankAtlas_fiberMap_hom_inv_id x

/-- The inverse of an isomorphism of atlases undoes it on every vector. -/
@[simp] theorem finiteRankAtlas_fiberMap_hom_inv_id_apply (e : A ≅ D) (x : X) (v : A.Fiber x) :
    e.inv.fiberMap x (e.hom.fiberMap x v) = v :=
  LinearMap.congr_fun (e.finiteRankAtlas_fiberMap_hom_inv_id x) v

/-- An isomorphism of atlases undoes its inverse on every vector. -/
@[simp] theorem finiteRankAtlas_fiberMap_inv_hom_id_apply (e : A ≅ D) (x : X) (v : D.Fiber x) :
    e.hom.fiberMap x (e.inv.fiberMap x v) = v :=
  LinearMap.congr_fun (e.finiteRankAtlas_fiberMap_inv_hom_id x) v

end CategoryTheory.Iso

namespace CategoryTheory.Retract

open TauCeti

universe u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
  {X : Type u} [TopologicalSpace X] {A D : FiniteRankAtlas 𝕜 X}

/-- On every fibre, the retraction onto a retract of an atlas undoes the inclusion. -/
@[simp] theorem finiteRankAtlas_fiberMap_i_r_id (h : Retract A D) (x : X) :
    h.r.fiberMap x ∘ₗ h.i.fiberMap x = LinearMap.id := by
  rw [← FiniteRankAtlas.fiberMap_comp, h.retract, FiniteRankAtlas.fiberMap_id]

/-- The retraction onto a retract of an atlas undoes the inclusion on every vector. -/
@[simp] theorem finiteRankAtlas_fiberMap_i_r_id_apply (h : Retract A D) (x : X) (v : A.Fiber x) :
    h.r.fiberMap x (h.i.fiberMap x v) = v :=
  LinearMap.congr_fun (h.finiteRankAtlas_fiberMap_i_r_id x) v

/-- The inclusion of a retract of an atlas is injective on every fibre. -/
theorem finiteRankAtlas_fiberMap_i_injective (h : Retract A D) (x : X) :
    Function.Injective (h.i.fiberMap x) :=
  Function.LeftInverse.injective (h.finiteRankAtlas_fiberMap_i_r_id_apply x)

/-- The retraction onto a retract of an atlas is surjective on every fibre. -/
theorem finiteRankAtlas_fiberMap_r_surjective (h : Retract A D) (x : X) :
    Function.Surjective (h.r.fiberMap x) :=
  Function.LeftInverse.surjective (h.finiteRankAtlas_fiberMap_i_r_id_apply x)

/-- On every fibre, the inclusion of a retract of an atlas has the range of the idempotent of the
retract. -/
theorem finiteRankAtlas_range_fiberMap_i (h : Retract A D) (x : X) :
    (h.i.fiberMap x).range = ((h.r ≫ h.i).fiberMap x).range := by
  rw [FiniteRankAtlas.fiberMap_comp, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (h.finiteRankAtlas_fiberMap_r_surjective x))]

/-- The rank of a retract of an atlas is the rank of its idempotent on every fibre. -/
theorem finiteRankAtlas_finrank_range_fiberMap_r_comp_i (h : Retract A D) (x : X) :
    Module.finrank 𝕜 ((h.r ≫ h.i).fiberMap x).range = A.rank x := by
  rw [← h.finiteRankAtlas_range_fiberMap_i,
    LinearMap.finrank_range_of_inj (h.finiteRankAtlas_fiberMap_i_injective x)]
  -- The fibre of `A` at `x` is by definition `Fin (A.rank x) → 𝕜`.
  exact Module.finrank_fin_fun 𝕜

end CategoryTheory.Retract

namespace TauCeti.FiniteRankAtlas

universe u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
  {X : Type u} [TopologicalSpace X] {A D : FiniteRankAtlas 𝕜 X}

/-- Construct a bundle isomorphism from linear equivalences on the fibres, with
continuity of both induced total-space maps. -/
def isoMk (e : ∀ x, A.Fiber x ≃ₗ[𝕜] D.Fiber x)
    (h : Continuous (fun p : TotalSpace Unit A.Fiber =>
      (⟨p.proj, e p.proj p.snd⟩ : TotalSpace Unit D.Fiber)))
    (h' : Continuous (fun p : TotalSpace Unit D.Fiber =>
      (⟨p.proj, (e p.proj).symm p.snd⟩ : TotalSpace Unit A.Fiber))) : A ≅ D where
  hom := ⟨fun x => (e x).toLinearMap, h⟩
  inv := ⟨fun x => (e x).symm.toLinearMap, h'⟩
  hom_inv_id := by
    apply hom_ext
    intro x
    apply LinearMap.ext
    exact (e x).symm_apply_apply
  inv_hom_id := by
    apply hom_ext
    intro x
    apply LinearMap.ext
    exact (e x).apply_symm_apply

@[simp] theorem fiberMap_isoMk_hom (e : ∀ x, A.Fiber x ≃ₗ[𝕜] D.Fiber x) (h h') (x : X) :
    (isoMk e h h').hom.fiberMap x = (e x).toLinearMap := (rfl)

@[simp] theorem fiberMap_isoMk_inv (e : ∀ x, A.Fiber x ≃ₗ[𝕜] D.Fiber x) (h h') (x : X) :
    (isoMk e h h').inv.fiberMap x = (e x).symm.toLinearMap := (rfl)

end TauCeti.FiniteRankAtlas
