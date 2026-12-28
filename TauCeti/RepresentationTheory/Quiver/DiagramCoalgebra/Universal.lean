/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Exact
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiberCoact
public import TauCeti.CategoryTheory.Tannaka.Reconstruction.Equivalence
public import TauCeti.RepresentationTheory.Quiver.DiagramCoalgebra.Basic

/-!
# The universal property of Nori's diagram category

Let `T : D ⥤q ModuleCat K` be a representation of a quiver in finite-dimensional vector spaces
over a field `K`, and let `FGComoduleCat K A(D,T)` be Nori's diagram category, the finite right
comodules over the diagram coalgebra `A(D,T) = T.DiagramCoalgebra`, with the canonical lift
`T.diagramLift : D ⥤q FGComoduleCat K A(D,T)`.

Let `B` be an essentially small abelian `K`-linear category with a `K`-linear, exact and faithful
functor `U : B ⥤ ModuleCat K` with finite-dimensional values, and let `S : D ⥤q B` be a lift of
`T` through `U`: isomorphisms `e v : U (S v) ≅ T v`, natural along the edges of `D`. This file
constructs the exact faithful functor
`L = TauCeti.diagramUniversalFunctor e he : FGComoduleCat K A(D,T) ⥤ B`
together with the markings `L ⋙ U ≅ forget` (`TauCeti.diagramUniversalFunctorCompIso`) and
`L (T.diagramLift v) ≅ S v` (`TauCeti.diagramUniversalFunctorObjIso`), the latter natural along
edges (`TauCeti.diagramUniversalFunctor_map_diagramLift_map_comp`) and compatible with the
former (`TauCeti.diagramUniversalFunctorCompIso_hom_app_diagramLift_obj_hom_apply`).

This is the existence half of the universal property of the diagram category
(Huber–Müller-Stach, Theorem 7.1.13). The uniqueness half is
`TauCeti.isoDiagramUniversalFunctor`: any functor `L' : FGComoduleCat K A(D,T) ⥤ B` with a fibre
marking `L' ⋙ U ≅ forget` and diagram markings `L' (T.diagramLift v) ≅ S v` compatible with each
other and with `e` is isomorphic to `L`, by an isomorphism compatible with both markings
(`TauCeti.isoWhiskerRight_isoDiagramUniversalFunctor_trans`,
`TauCeti.isoDiagramUniversalFunctor_hom_app_diagramLift_obj_comp`), and this is the only
isomorphism compatible with the fibre markings (`TauCeti.eq_isoDiagramUniversalFunctor`). No
exactness or faithfulness of `L'` is needed.

The construction goes through the reconstruction of `B`. By
`CategoryTheory.Functor.reconstructionEquivalence`, `B` is equivalent to the finite comodules over
the coalgebra `B_U = U.ReconstructionCoalgebra`, the directed colimit of the duals of the
algebras `U.hullAlgebra X` of endomorphisms of `U X` coming from natural endomorphisms of `U` on
the hull of `X`. For a finite set `s` of vertices, let `X` be an object whose hull contains every
`S v`, `v ∈ s`. An element of `U.hullAlgebra X` acts on each `U (S v)`, these actions commute with
every `U (S f)`, and transported along `e` they form a compatible family of endomorphisms of the
`T v`: an algebra map `U.hullAlgebra X → End(T|s)`
(`TauCeti.hullAlgebraToCompatibleEnd`). Dualizing and passing to the colimits gives a
coalgebra map `A(D,T) → B_U` (`TauCeti.diagramCoalgebraToReconstruction`), under which the
comodule `T v` corestricts to the comodule `U (S v)`
(`TauCeti.map_inv_comp_lTensor_comp_diagramComodule_coact`). The functor `L` is corestriction
along this map followed by the inverse of the reconstruction equivalence
`U.toReconstructionComodule`. It is exact because
corestriction is computed on underlying vector spaces, and faithful because `L ⋙ U` is the
forgetful functor.

For uniqueness, both `L'` and `L` followed by `U.toReconstructionComodule` are functors into
finite comodules over `B_U` whose underlying vector spaces are identified with those of their
arguments. On a lifted vertex the two identifications differ by `U` of a morphism of `B`, so the
two coactions agree there; by
`TauCeti.FGComoduleCat.fiberCoactEq_iff_exists` and the closure of
`TauCeti.FGComoduleCat.fiberCoactEq` under finite sums and subquotients, they agree on every
comodule, since every comodule lies in the hull of a finite sum of lifted vertices
(`Prefunctor.exists_subquotientHull_diagramLift`). The comparison
`TauCeti.FGComoduleCat.isoOfFiberCoactEq` then lifts along the fully faithful
`U.toReconstructionComodule`.

## Main definitions

* `TauCeti.hullAlgebraToCompatibleEnd`: the algebra map `U.hullAlgebra X → End(T|s)`.
* `TauCeti.diagramCoalgebraToReconstruction`: the coalgebra map `A(D,T) → B_U`.
* `TauCeti.diagramUniversalFunctor`: the functor `L : FGComoduleCat K A(D,T) ⥤ B`.
* `TauCeti.diagramUniversalFunctorCompIso`: the marking `L ⋙ U ≅ forget`.
* `TauCeti.diagramUniversalFunctorObjIso`: the marking `L (T.diagramLift v) ≅ S v`.
* `TauCeti.isoDiagramUniversalFunctor`: the isomorphism from another marked functor `L'` to `L`.

## Main results

* `TauCeti.map_inv_comp_lTensor_comp_diagramComodule_coact`: `(e v)⁻¹` is a morphism from the
  corestriction of the comodule `T v` to the comodule `U (S v)`.
* `TauCeti.diagramCoalgebraToReconstruction_matrixCoefficient`: the coalgebra map on the matrix
  coefficients of the vertex comodules; by `TauCeti.eq_diagramCoalgebraToReconstruction` this
  formula determines it.
* `TauCeti.diagramUniversalFunctor_map_diagramLift_map_comp`: naturality of the diagram
  marking along edges.
* `TauCeti.diagramUniversalFunctorCompIso_hom_app_diagramLift_obj_hom_apply`: compatibility of
  the two markings.
* `L` preserves finite limits and finite colimits, and is faithful.
* `TauCeti.isoWhiskerRight_isoDiagramUniversalFunctor_trans` and
  `TauCeti.isoDiagramUniversalFunctor_hom_app_diagramLift_obj_comp`: `isoDiagramUniversalFunctor`
  is compatible with both markings; `TauCeti.eq_isoDiagramUniversalFunctor`: it is the only
  isomorphism compatible with the fibre markings.

## References

* A. Huber, S. Müller-Stach, *Periods and Nori motives*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete 65, Springer (2017), Theorem 7.1.13 and Propositions 7.4.1–7.4.2.
-/

public section

open CategoryTheory Limits TauCeti TauCeti.Tannaka
open scoped TensorProduct

universe u v w u₁ v₁

namespace TauCeti

attribute [local instance] Abelian.hasFiniteBiproducts

variable {K : Type u} [Field K] {D : Type u₁} [Quiver.{v₁} D] {T : D ⥤q ModuleCat.{u} K}
  {B : Type v} [Category.{w} B] {U : B ⥤ ModuleCat.{u} K} {S : D ⥤q B}
  (e : ∀ v, U.obj (S.obj v) ≅ T.obj v)
  (he : ∀ {a b : D} (f : a ⟶ b), U.map (S.map f) ≫ (e b).hom = (e a).hom ≫ T.map f)

variable [Abelian B] [U.Additive]

/-! ### The algebra maps of the stages -/

section HullAlgebra

variable [PreservesFiniteLimits U] [U.PreservesEpimorphisms]

include he

/-- For a set `s` of vertices and an object `X` of `B` whose hull contains every `S v` with
`v ∈ s`, the algebra map `U.hullAlgebra X → End(T|s)`: an element of `U.hullAlgebra X` acts on
`T v` through its action on `U (S v)` (`CategoryTheory.Functor.hullAction`), transported along
`e v`. These endomorphisms commute with every `T f`, because the action commutes with `U (S f)`
and `e` is natural. -/
noncomputable def hullAlgebraToCompatibleEnd {s : Set D} {X : B}
    (hX : ∀ v ∈ s, subquotientHull X (S.obj v)) :
    U.hullAlgebra X →ₐ[K] T.compatibleEnd s Set.univ :=
  AlgHom.codRestrict
    (AlgHom.pi fun v : s ↦
      ((e v).toLinearEquiv.conjAlgEquiv K).toAlgHom.comp (U.hullAction (hX v v.property)))
    _ fun x ↦ Prefunctor.mem_compatibleEnd_iff.2 fun ⟨a, b, f⟩ _ ha hb ↦ LinearMap.ext fun m ↦ by
      -- Move `T f` across `e` with the naturality of the marking, and across the action with
      -- `map_hullAction_apply`.
      have key : (T.map f).hom ((e a).hom.hom (U.hullAction (hX a ha) x ((e a).inv.hom m))) =
          (e b).hom.hom (U.hullAction (hX b hb) x ((e b).inv.hom ((T.map f).hom m))) := by
        have h₁ := congr($(he f).hom (U.hullAction (hX a ha) x ((e a).inv.hom m)))
        have h₂ := congr($((CommSq.mk (he f)).vert_inv.w).hom m)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₁ h₂
        rw [h₂, ← U.map_hullAction_apply (hX a ha) (hX b hb), h₁]
      simp only [AlgHom.pi_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Iso.toLinearEquiv_apply, Iso.toLinearEquiv_symm, Iso.symm_hom]
      exact key

/-- The components of `hullAlgebraToCompatibleEnd`: at a vertex `v ∈ s`, the action on `U (S v)`
transported along `e v`. -/
@[simp]
theorem coe_hullAlgebraToCompatibleEnd_apply {s : Set D} {X : B}
    (hX : ∀ v ∈ s, subquotientHull X (S.obj v)) (x : U.hullAlgebra X) (v : s) :
    (hullAlgebraToCompatibleEnd e he hX x : ∀ v : s, Module.End K (T.obj v)) v =
      (e v).hom.hom ∘ₗ U.hullAction (hX v v.property) x ∘ₗ (e v).inv.hom :=
  (rfl)

/-- Restricting to fewer vertices is restricting to a smaller hull: for `s ⊆ t`, `X` in the hull
of `Y`, and the hulls of `X` and `Y` containing `S v` for `v` in `s` and `t` respectively. -/
theorem compatibleEndRestrict_comp_hullAlgebraToCompatibleEnd {s t : Set D} (hst : s ⊆ t)
    {X Y : B} (hX : ∀ v ∈ s, subquotientHull X (S.obj v))
    (hY : ∀ v ∈ t, subquotientHull Y (S.obj v)) (hXY : subquotientHull Y X) :
    (T.compatibleEndRestrict hst subset_rfl).comp (hullAlgebraToCompatibleEnd e he hY) =
      (hullAlgebraToCompatibleEnd e he hX).comp (U.hullRestrict hXY) :=
  AlgHom.ext fun x ↦ Subtype.ext <| funext fun v ↦ by
    have h := AlgHom.congr_fun (U.hullAction_comp_hullRestrict hXY (hX v v.property)) x
    simp only [AlgHom.comp_apply] at h
    simp only [AlgHom.comp_apply, Prefunctor.coe_compatibleEndRestrict_apply,
      coe_hullAlgebraToCompatibleEnd_apply, h]

end HullAlgebra

/-! ### The coalgebra map -/

section Coalgebra

variable [EssentiallySmall.{u} B] [PreservesFiniteLimits U] [U.PreservesEpimorphisms]
  [∀ X, Module.Finite K (U.obj X)] [∀ v, Module.Finite K (T.obj v)]

open scoped Classical in
/-- The stage of the coalgebra of `U` indexed by the images in the small model of the `S v`,
`v ∈ s`. -/
private noncomputable def stageImage (S : D ⥤q B) (s : Finset D) : Finset (SmallModel.{u} B) :=
  s.image fun v ↦ (equivSmallModel B).functor.obj (S.obj v)

omit [Abelian B] in
private theorem stageImage_mono (S : D ⥤q B) {s t : Finset D} (h : s ≤ t) :
    stageImage S s ≤ stageImage S t := by
  classical
  exact Finset.image_subset_image h

private theorem subquotientHull_stageImage {s : Finset D} {v : D} (hv : v ∈ s) :
    subquotientHull (smallModelBiproduct B (stageImage S s)) (S.obj v) := by
  classical
  exact subquotientHull_smallModelBiproduct (Finset.mem_image_of_mem _ hv)

include he

/-- The algebra map of the stage `s`, out of the algebra of the stage `stageImage S s` of `U`. -/
private noncomputable def stageAlgHom (s : Finset D) :
    U.hullAlgebra (smallModelBiproduct B (stageImage S s)) →ₐ[K]
      T.compatibleEnd (s : Set D) Set.univ :=
  hullAlgebraToCompatibleEnd e he fun _ hv ↦ subquotientHull_stageImage hv

/-- The dual of `stageAlgHom`, from the stage `s` of `A(D,T)` to the stage `stageImage S s` of the
coalgebra of `U`. -/
private noncomputable def stageDualHom (s : Finset D) :
    T.DiagramStage s →ₗc[K] U.ReconstructionStage (stageImage S s) :=
  ConvolutionDual.coalgMap K (stageAlgHom e he s)

private theorem stageDualHom_apply_apply (s : Finset D) (φ : T.DiagramStage s)
    (x : U.hullAlgebra (smallModelBiproduct B (stageImage S s))) :
    (stageDualHom e he s φ).ofConv x = φ.ofConv (stageAlgHom e he s x) :=
  ConvolutionDual.coalgMap_apply_apply K _ φ x

/-- The coalgebra map out of the stage `s` of `A(D,T)`: `stageDualHom`, followed by the canonical
map of the coalgebra of `U`. -/
private noncomputable def stageCoalgHom (s : Finset D) :
    T.DiagramStage s →ₗc[K] U.ReconstructionCoalgebra :=
  (U.toReconstructionCoalgebra (stageImage S s)).comp (stageDualHom e he s)

private theorem stageCoalgHom_comp_diagramTransition {s t : Finset D} (h : s ≤ t) :
    (stageCoalgHom e he t).comp (T.diagramTransition h) = stageCoalgHom e he s := by
  have hst := stageImage_mono S h
  have hψ := compatibleEndRestrict_comp_hullAlgebraToCompatibleEnd e he (Finset.coe_subset.2 h)
    (fun _ hv ↦ subquotientHull_stageImage (S := S) hv)
    (fun _ hv ↦ subquotientHull_stageImage hv)
    (subquotientHull_smallModelBiproduct_of_le hst)
  refine CoalgHom.ext fun φ ↦ ?_
  rw [CoalgHom.comp_apply, stageCoalgHom, stageCoalgHom, CoalgHom.comp_apply, CoalgHom.comp_apply,
    ← U.toReconstructionCoalgebra_comp_reconstructionTransition hst, CoalgHom.comp_apply]
  congr 1
  -- Both sides are functionals on the algebra of the stage of `t`; evaluate them.
  refine WithConv.ext (LinearMap.ext fun x ↦ ?_)
  rw [Functor.reconstructionTransition_apply_apply, stageDualHom_apply_apply,
    stageDualHom_apply_apply, Prefunctor.diagramTransition_apply_apply]
  exact congrArg φ.ofConv (AlgHom.congr_fun hψ x)

/-- The coalgebra map `A(D,T) → U.ReconstructionCoalgebra` induced by the lift `S` of `T`: on
the stage `s` it is dual to the algebra map `hullAlgebraToCompatibleEnd` out of a stage of the
coalgebra of `U` whose hull contains the `S v`, `v ∈ s`. It carries the comodule `T v` to the
comodule `U (S v)` (`TauCeti.map_inv_comp_lTensor_comp_diagramComodule_coact`). -/
noncomputable def diagramCoalgebraToReconstruction :
    T.DiagramCoalgebra →ₗc[K] U.ReconstructionCoalgebra :=
  T.liftDiagramCoalgebra (stageCoalgHom e he) fun _ _ h ↦
    stageCoalgHom_comp_diagramTransition e he h

/-- On the stage `{v}`: the inverse of `e v` is a morphism from the stage comodule `T v`,
corestricted along `stageDualHom`, to the stage comodule `U (S v)`. -/
private theorem map_inv_comp_lTensor_stageDualHom_comp_coact (v : D) :
    TensorProduct.map (e v).inv.hom LinearMap.id ∘ₗ
        ((stageDualHom e he {v}).toLinearMap.lTensor (T.obj v) ∘ₗ
          (T.diagramStageComodule (Finset.mem_singleton_self v)).coact) =
      (U.reconstructionStageComodule
        (subquotientHull_stageImage (S := S) (Finset.mem_singleton_self v))).coact ∘ₗ
          (e v).inv.hom := by
  have hv := Finset.mem_singleton_self v
  have h := subquotientHull_stageImage (S := S) hv
  -- The comodule `T v` of the stage `{v}`, corestricted along `stageDualHom`, is the comodule of
  -- the transported action.
  have hc : (stageDualHom e he {v}).toLinearMap.lTensor (T.obj v) ∘ₗ
        (T.diagramStageComodule hv).coact =
      (Comodule.ofAlgebraAction ((T.compatibleEndEval (S := (({v} : Finset D) : Set D))
        ⟨v, hv⟩).comp (stageAlgHom e he {v}))).coact := by
    -- `Comodule.corestrict_ofAlgebraAction` is stated over `ConvolutionDual`; the final `exact`
    -- uses that `DiagramStage {v}` is by definition `ConvolutionDual K End(T|{v})`, and that
    -- `stageDualHom` is by definition `ConvolutionDual.coalgMap` of `stageAlgHom`.
    let : Comodule K (ConvolutionDual K (T.compatibleEnd (({v} : Finset D) : Set D) Set.univ))
      (T.obj v) := Comodule.ofAlgebraAction (T.compatibleEndEval ⟨v, hv⟩)
    have := congrArg (·.coact) (Comodule.corestrict_ofAlgebraAction (stageAlgHom e he {v})
      (T.compatibleEndEval (S := (({v} : Finset D) : Set D)) ⟨v, hv⟩))
    rw [Comodule.corestrict_coact, Comodule.corestrictCoact_eq_lTensor] at this
    rw [T.diagramStageComodule_eq hv]
    exact this
  rw [hc]
  -- The inverse of `e v` intertwines the transported action with the action on `U (S v)`.
  refine (Comodule.map_coact_ofAlgebraAction_iff
    ((T.compatibleEndEval (S := (({v} : Finset D) : Set D)) ⟨v, hv⟩).comp
      (stageAlgHom e he {v}))
    (U.hullAction h) (e v).inv.hom).2 fun x ↦ LinearMap.ext fun m ↦ ?_
  have := congr($((e v).hom_inv_id).hom (U.hullAction h x ((e v).inv.hom m)))
  simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
    LinearMap.id_coe, id_eq] at this
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.comp_apply,
    Prefunctor.compatibleEndEval_apply, stageAlgHom, coe_hullAlgebraToCompatibleEnd_apply]
  exact this

/-- **The vertex comodules.** The inverse of the marking `e v : U (S v) ≅ T v` is a morphism from
the comodule `T v`, corestricted along `diagramCoalgebraToReconstruction`, to the comodule
`U (S v)` of the coalgebra of `U`. -/
theorem map_inv_comp_lTensor_comp_diagramComodule_coact (v : D) :
    TensorProduct.map (e v).inv.hom LinearMap.id ∘ₗ
        ((diagramCoalgebraToReconstruction e he).toLinearMap.lTensor (T.obj v) ∘ₗ
          (T.diagramComodule v).coact) =
      (U.reconstructionComodule (S.obj v)).coact ∘ₗ (e v).inv.hom := by
  have hv := Finset.mem_singleton_self v
  have h := subquotientHull_stageImage (S := S) hv
  -- On the stage `{v}`, the coalgebra map is `stageCoalgHom`.
  have hl : (diagramCoalgebraToReconstruction e he).toLinearMap ∘ₗ
        (T.toDiagramCoalgebra {v}).toLinearMap =
      (U.toReconstructionCoalgebra (stageImage S {v})).toLinearMap ∘ₗ
        (stageDualHom e he {v}).toLinearMap :=
    LinearMap.ext fun x ↦
      CoalgHom.congr_fun (T.liftDiagramCoalgebra_comp_toDiagramCoalgebra _ _ {v}) x
  have hcomm : TensorProduct.map (e v).inv.hom LinearMap.id ∘ₗ
        (U.toReconstructionCoalgebra (stageImage S {v})).toLinearMap.lTensor (T.obj v) =
      (U.toReconstructionCoalgebra (stageImage S {v})).toLinearMap.lTensor _ ∘ₗ
        TensorProduct.map (e v).inv.hom LinearMap.id := by
    rw [LinearMap.map_comp_lTensor, LinearMap.lTensor_comp_map, LinearMap.id_comp,
      LinearMap.comp_id]
  -- Evaluate at `m`: factor the coalgebra map through the stage `{v}` (`hl`), move `(e v)⁻¹` past
  -- the canonical map of the coalgebra of `U` (`hcomm`), and conclude on the stage
  -- (`map_inv_comp_lTensor_stageDualHom_comp_coact`).
  have hl' := LinearMap.congr_fun (congrArg (·.lTensor (T.obj v)) hl)
  have hcomm' := LinearMap.congr_fun hcomm
  simp only [LinearMap.lTensor_comp, LinearMap.comp_apply] at hl' hcomm'
  refine LinearMap.ext fun m ↦ ?_
  have hci := LinearMap.congr_fun (map_inv_comp_lTensor_stageDualHom_comp_coact e he v) m
  simp only [LinearMap.comp_apply] at hci
  simp only [T.diagramComodule_coact hv, U.reconstructionComodule_coact h, LinearMap.comp_apply,
    hl', hcomm', hci]

/-- **Matrix coefficients.** `diagramCoalgebraToReconstruction` sends the matrix coefficient of the
comodule `T v` at a functional `φ` and a vector `x` to the matrix coefficient of the comodule
`U (S v)` at the functional and vector transported along `e v`. -/
theorem diagramCoalgebraToReconstruction_matrixCoefficient (v : D) (φ : Module.Dual K (T.obj v))
    (x : T.obj v) :
    diagramCoalgebraToReconstruction e he
        (letI := T.diagramComodule v
         Comodule.matrixCoefficient (C := T.DiagramCoalgebra) φ x) =
      (letI := U.reconstructionComodule (S.obj v)
       Comodule.matrixCoefficient (C := U.ReconstructionCoalgebra) (φ ∘ₗ (e v).hom.hom)
         ((e v).inv.hom x)) := by
  let := T.diagramComodule v
  let := U.reconstructionComodule (S.obj v)
  let : Comodule K U.ReconstructionCoalgebra (T.obj v) :=
    Comodule.Corestrict (diagramCoalgebraToReconstruction e he)
  let g : Comodule.Hom K U.ReconstructionCoalgebra (T.obj v) (U.obj (S.obj v)) :=
    ⟨(e v).inv.hom, by
      rw [Comodule.corestrict_coact, Comodule.corestrictCoact_eq_lTensor]
      exact map_inv_comp_lTensor_comp_diagramComodule_coact e he v⟩
  have hφ : (φ ∘ₗ (e v).hom.hom) ∘ₗ g.toLinearMap = φ := LinearMap.ext fun y ↦
    congrArg φ congr($((e v).inv_hom_id).hom y)
  rw [← (diagramCoalgebraToReconstruction e he).matrixCoefficient_corestrict]
  exact (congrArg (Comodule.matrixCoefficient (C := U.ReconstructionCoalgebra) · x) hφ).symm.trans
    (Comodule.matrixCoefficient_map g _ x).symm

/-- **Uniqueness.** `diagramCoalgebraToReconstruction` is the only linear map
`A(D,T) → U.ReconstructionCoalgebra` with the matrix coefficient formula
`TauCeti.diagramCoalgebraToReconstruction_matrixCoefficient`, since the matrix coefficients of
the vertex comodules span `A(D,T)`. -/
theorem eq_diagramCoalgebraToReconstruction
    {ψ : T.DiagramCoalgebra →ₗ[K] U.ReconstructionCoalgebra}
    (hψ : ∀ (v : D) (φ : Module.Dual K (T.obj v)) (x : T.obj v),
      ψ (letI := T.diagramComodule v
         Comodule.matrixCoefficient (C := T.DiagramCoalgebra) φ x) =
        (letI := U.reconstructionComodule (S.obj v)
         Comodule.matrixCoefficient (C := U.ReconstructionCoalgebra) (φ ∘ₗ (e v).hom.hom)
           ((e v).inv.hom x))) :
    ψ = (diagramCoalgebraToReconstruction e he).toLinearMap := by
  rw [← LinearMap.eqLocus_eq_top, eq_top_iff,
    ← T.iSup_matrixCoefficientSubmodule_diagramComodule_eq_top]
  refine iSup_le fun v ↦ ?_
  let := T.diagramComodule v
  exact Comodule.matrixCoefficientSubmodule_le fun φ x ↦ (hψ v φ x).trans
    (diagramCoalgebraToReconstruction_matrixCoefficient e he v φ x).symm

end Coalgebra

/-! ### The functor out of the diagram category -/

section Functor

variable [EssentiallySmall.{u} B] [PreservesFiniteLimits U] [U.PreservesEpimorphisms]
  [∀ X, Module.Finite K (U.obj X)] [∀ v, Module.Finite K (T.obj v)]
  [CategoryTheory.Linear K B] [U.Linear K] [U.Faithful]

include he

/-- **The functor out of Nori's diagram category** given by the existence half of its universal
property. For a lift `S` of `T` through an exact faithful fibre functor `U` on `B`, the functor
from the finite comodules over `A(D,T)` to `B`: corestriction along
`diagramCoalgebraToReconstruction` followed by the inverse of the equivalence
`U.toReconstructionComodule` of `CategoryTheory.Functor.reconstructionEquivalence`. It is exact
and faithful, and it is marked by `diagramUniversalFunctorCompIso` and
`diagramUniversalFunctorObjIso`. -/
@[expose] noncomputable def diagramUniversalFunctor :
    FGComoduleCat.{u, max u₁ u, u} K T.DiagramCoalgebra ⥤ B :=
  FGComoduleCat.corestrict (diagramCoalgebraToReconstruction e he) ⋙
    U.toReconstructionComodule.inv

/-- **The fibre marking.** The functor `diagramUniversalFunctor` followed by `U` is the forgetful
functor: `U` is the reconstruction functor `U.toReconstructionComodule` followed by the forgetful
functor (`CategoryTheory.Functor.toReconstructionComoduleCompForget₂Iso`), the counit of the
reconstruction equivalence cancels `U.toReconstructionComodule` against its inverse, and
corestriction followed by the forgetful functor is the forgetful functor
(`TauCeti.FGComoduleCat.corestrictCompForget₂Iso`). -/
noncomputable def diagramUniversalFunctorCompIso :
    diagramUniversalFunctor e he ⋙ U ≅
      forget₂ (FGComoduleCat.{u, max u₁ u, u} K T.DiagramCoalgebra) (ModuleCat.{u} K) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (FGComoduleCat.corestrict (diagramCoalgebraToReconstruction e he))
      (Functor.isoWhiskerLeft U.toReconstructionComodule.inv
          U.toReconstructionComoduleCompForget₂Iso.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight U.toReconstructionComodule.asEquivalence.counitIso _ ≪≫
        Functor.leftUnitor _) ≪≫
    FGComoduleCat.corestrictCompForget₂Iso _

/-- The components of the fibre marking `diagramUniversalFunctorCompIso`: on elements, its
component at `M` is the counit of the equivalence `U.toReconstructionComodule` at the
corestriction of `M`. -/
@[simp]
theorem diagramUniversalFunctorCompIso_hom_app_hom_apply
    (M : FGComoduleCat.{u, max u₁ u, u} K T.DiagramCoalgebra)
    (y : U.obj ((diagramUniversalFunctor e he).obj M)) :
    dsimp% ((diagramUniversalFunctorCompIso e he).hom.app M).hom y =
      U.toReconstructionComodule.asEquivalence.counit.app
        ((FGComoduleCat.corestrict (diagramCoalgebraToReconstruction e he)).obj M) y := by
  dsimp only [diagramUniversalFunctorCompIso, diagramUniversalFunctor, Functor.comp_obj] at y ⊢
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Iso.symm_hom, Functor.leftUnitor_hom_app,
    FGComoduleCat.corestrictCompForget₂Iso_hom_app, Functor.comp_obj, Functor.id_obj,
    Category.id_comp, Category.comp_id]
  -- The last identity, from `corestrictCompForget₂Iso`, has the corestriction of `M` as its domain
  -- and `M` as its codomain, so it is split off with `ModuleCat.hom_comp` by unification.
  refine (LinearMap.congr_fun (ModuleCat.hom_comp _ _) y).trans ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    Functor.toReconstructionComoduleCompForget₂Iso_inv_app_hom_apply]
  -- What is left is `forget₂` of the counit followed by that identity, applied to `y`; `forget₂`
  -- keeps the underlying map and the identity acts trivially, so both sides agree by `rfl`.
  rfl

/-- The marking on the vertices at the level of comodules: the corestriction of the comodule
`T v` is the comodule `U (S v)`. -/
private noncomputable def corestrictDiagramLiftIso (v : D) :
    (FGComoduleCat.corestrict (diagramCoalgebraToReconstruction e he)).obj (T.diagramLift.obj v) ≅
      U.toReconstructionComodule.obj (S.obj v) :=
  FGComoduleCat.isoOfLinearEquiv (e v).symm.toLinearEquiv
    (map_inv_comp_lTensor_comp_diagramComodule_coact e he v)

omit [CategoryTheory.Linear K B] [U.Linear K] [U.Faithful] in
/-- On elements, the comodule marking `corestrictDiagramLiftIso` is the inverse of `e v`. -/
private theorem corestrictDiagramLiftIso_hom_apply (v : D)
    (m : (FGComoduleCat.corestrict (diagramCoalgebraToReconstruction e he)).obj
      (T.diagramLift.obj v)) :
    (corestrictDiagramLiftIso e he v).hom m = (e v).inv.hom m :=
  (FGComoduleCat.isoOfLinearEquiv_hom_apply _ _ m).trans ((e v).symm.toLinearEquiv_apply m)

/-- **The diagram marking.** The functor `diagramUniversalFunctor` sends the lift
`T.diagramLift v` of a vertex to `S v`. -/
noncomputable def diagramUniversalFunctorObjIso (v : D) :
    (diagramUniversalFunctor e he).obj (T.diagramLift.obj v) ≅ S.obj v :=
  U.toReconstructionComodule.inv.mapIso (corestrictDiagramLiftIso e he v) ≪≫
    U.toReconstructionComodule.asEquivalence.unitIso.symm.app (S.obj v)

/-- The diagram marking is natural along the edges of `D`. -/
theorem diagramUniversalFunctor_map_diagramLift_map_comp {a b : D} (f : a ⟶ b) :
    (diagramUniversalFunctor e he).map (T.diagramLift.map f) ≫
        (diagramUniversalFunctorObjIso e he b).hom =
      (diagramUniversalFunctorObjIso e he a).hom ≫ S.map f := by
  have h : (FGComoduleCat.corestrict (diagramCoalgebraToReconstruction e he)).map
        (T.diagramLift.map f) ≫ (corestrictDiagramLiftIso e he b).hom =
      (corestrictDiagramLiftIso e he a).hom ≫ U.toReconstructionComodule.map (S.map f) :=
    FGComoduleCat.hom_ext_toLinearMap <| LinearMap.ext fun m ↦
      congr($((CommSq.mk (he f)).vert_inv.w).hom m)
  have hu := U.toReconstructionComodule.asEquivalence.unitIso.inv.naturality (S.map f)
  simp only [Functor.comp_map, Functor.id_map, Functor.asEquivalence_functor,
    Functor.asEquivalence_inverse] at hu
  simp only [diagramUniversalFunctorObjIso, diagramUniversalFunctor, Iso.trans_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Functor.comp_map]
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc, hu,
    Category.assoc]

/-- **Compatibility of the markings.** On the lift of a vertex `v`, the fibre marking
`diagramUniversalFunctorCompIso` is `U` of the diagram marking `diagramUniversalFunctorObjIso`
followed by `e v`. -/
theorem diagramUniversalFunctorCompIso_hom_app_diagramLift_obj_hom_apply (v : D)
    (y : U.obj ((diagramUniversalFunctor e he).obj (T.diagramLift.obj v))) :
    ((diagramUniversalFunctorCompIso e he).hom.app (T.diagramLift.obj v)).hom y =
      (e v).hom.hom ((U.map (diagramUniversalFunctorObjIso e he v).hom).hom y) := by
  -- Under `U.toReconstructionComodule`, the diagram marking is the counit followed by the
  -- comodule marking `corestrictDiagramLiftIso`, which is `(e v)⁻¹` on elements; and the fibre
  -- marking is the counit on elements.
  have hc := U.toReconstructionComodule.asEquivalence.counit_app_functor (S.obj v)
  have h := U.toReconstructionComodule.asEquivalence.counit_naturality
    (corestrictDiagramLiftIso e he v).hom
  simp only [Functor.asEquivalence_functor] at hc h
  rw [hc] at h
  have key : U.toReconstructionComodule.map (diagramUniversalFunctorObjIso e he v).hom =
      U.toReconstructionComodule.asEquivalence.counit.app
          ((FGComoduleCat.corestrict (diagramCoalgebraToReconstruction e he)).obj
            (T.diagramLift.obj v)) ≫
        (corestrictDiagramLiftIso e he v).hom := by
    -- The diagram marking is `U.toReconstructionComodule.inv` of the comodule marking followed
    -- by the inverse unit.
    simp only [diagramUniversalFunctorObjIso, diagramUniversalFunctor, Functor.comp_obj,
      Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Functor.map_comp,
      Functor.asEquivalence_inverse] at h ⊢
    exact h
  -- On elements, `key` says that `U` of the diagram marking is the counit followed by `(e v)⁻¹`.
  have hy := (((U.toReconstructionComodule_map_apply _ y).symm.trans congr($key y)).trans
    (ConcreteCategory.comp_apply _ _ _)).trans (corestrictDiagramLiftIso_hom_apply e he v _)
  rw [diagramUniversalFunctorCompIso_hom_app_hom_apply, hy]
  exact (ModuleCat.hom_inv_apply (e v) _).symm

/-- The functor `diagramUniversalFunctor` is faithful, since followed by `U` it is the forgetful
functor. -/
instance : (diagramUniversalFunctor e he).Faithful :=
  Functor.Faithful.of_comp_iso (diagramUniversalFunctorCompIso e he)

/-- The functor `diagramUniversalFunctor` preserves finite limits: corestriction is exact, and the
inverse of an equivalence preserves all limits. -/
instance : PreservesFiniteLimits (diagramUniversalFunctor e he) := by
  unfold diagramUniversalFunctor
  infer_instance

/-- The functor `diagramUniversalFunctor` preserves finite colimits. -/
instance : PreservesFiniteColimits (diagramUniversalFunctor e he) := by
  unfold diagramUniversalFunctor
  infer_instance

end Functor

/-! ### Uniqueness of the functor out of the diagram category -/

section Uniqueness

variable [EssentiallySmall.{u} B] [PreservesFiniteLimits U] [U.PreservesEpimorphisms]
  [∀ X, Module.Finite K (U.obj X)] [∀ v, Module.Finite K (T.obj v)]
  [CategoryTheory.Linear K B] [U.Linear K] [U.Faithful]
  {L' : FGComoduleCat.{u, max u₁ u, u} K T.DiagramCoalgebra ⥤ B}
  (α : L' ⋙ U ≅ forget₂ (FGComoduleCat.{u, max u₁ u, u} K T.DiagramCoalgebra) (ModuleCat.{u} K))
  (β : ∀ v, L'.obj (T.diagramLift.obj v) ≅ S.obj v)
  (hαβ : ∀ (v : D) (y : U.obj (L'.obj (T.diagramLift.obj v))),
    (α.hom.app (T.diagramLift.obj v)).hom y = (e v).hom.hom ((U.map (β v).hom).hom y))

/-- The fibre marking of `L'`, read on the comodules over the coalgebra of `U` attached to the
values of `L'`. -/
private noncomputable def reconstructionFiberIso :
    (L' ⋙ U.toReconstructionComodule) ⋙
        forget₂ (FGComoduleCat.{u, u, u} K U.ReconstructionCoalgebra) (ModuleCat.{u} K) ≅
      forget₂ (FGComoduleCat.{u, max u₁ u, u} K T.DiagramCoalgebra) (ModuleCat.{u} K) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L' U.toReconstructionComoduleCompForget₂Iso ≪≫
    α

omit [CategoryTheory.Linear K B] [U.Linear K] [U.Faithful] in
private theorem reconstructionFiberIso_hom_app_hom_apply
    (M : FGComoduleCat.{u, max u₁ u, u} K T.DiagramCoalgebra) (y : U.obj (L'.obj M)) :
    ((reconstructionFiberIso α).hom.app M).hom y = (α.hom.app M).hom y := by
  simp only [reconstructionFiberIso, Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Category.id_comp, ModuleCat.hom_comp]
  exact congrArg (α.hom.app M).hom (U.toReconstructionComoduleCompForget₂Iso_hom_app_hom_apply _ y)

omit [CategoryTheory.Linear K B] [U.Linear K] [U.Faithful] in
private theorem reconstructionFiberIso_inv_app_hom_apply
    (M : FGComoduleCat.{u, max u₁ u, u} K T.DiagramCoalgebra) (m : M) :
    ((reconstructionFiberIso α).inv.app M).hom m = (α.inv.app M).hom m := by
  simp only [reconstructionFiberIso, Iso.trans_inv, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Category.comp_id, ModuleCat.hom_comp]
  exact U.toReconstructionComoduleCompForget₂Iso_inv_app_hom_apply _ _

include he hαβ in
/-- The transported coactions of `L'` and of `diagramUniversalFunctor` agree on every comodule:
they agree on the lifted vertices, because there the two fibre markings differ by `U` of the
isomorphism `β v ≪≫ (diagramUniversalFunctorObjIso e he v).symm`, and every comodule lies in the
subquotient hull of a finite sum of lifted vertices. -/
private theorem fiberCoactEq_reconstructionFiberIso
    (M : FGComoduleCat.{u, max u₁ u, u} K T.DiagramCoalgebra) :
    FGComoduleCat.fiberCoactEq (reconstructionFiberIso α)
      (reconstructionFiberIso (diagramUniversalFunctorCompIso e he)) M := by
  have hv (v : D) : FGComoduleCat.fiberCoactEq (reconstructionFiberIso α)
      (reconstructionFiberIso (diagramUniversalFunctorCompIso e he)) (T.diagramLift.obj v) := by
    refine (FGComoduleCat.fiberCoactEq_iff_exists _ _ _).2
      ⟨U.toReconstructionComodule.map ((β v).hom ≫ (diagramUniversalFunctorObjIso e he v).inv),
        ?_⟩
    ext y
    -- Both markings are `e v` after `U` of the diagram markings.
    have hy (y : U.obj (L'.obj (T.diagramLift.obj v))) :
        (U.map (diagramUniversalFunctorObjIso e he v).hom).hom
        ((U.map ((β v).hom ≫ (diagramUniversalFunctorObjIso e he v).inv)).hom y) =
          (U.map (β v).hom).hom y := by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← U.map_comp, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    -- The carriers of `U (L' X)` and of the comodule attached to it agree only up to unfolding,
    -- which leaves the goal ill-typed for `rw` and `simp`; the steps are chained by `Eq.trans`.
    exact ((reconstructionFiberIso_hom_app_hom_apply _ _ _).trans
      (diagramUniversalFunctorCompIso_hom_app_diagramLift_obj_hom_apply e he v _)).trans
      (((congrArg (e v).hom.hom (hy y)).trans (hαβ v y).symm).trans
        (reconstructionFiberIso_hom_app_hom_apply α _ y).symm)
  obtain ⟨s, hs⟩ := T.exists_subquotientHull_diagramLift M
  exact subquotientHull_le _ (FGComoduleCat.fiberCoactEq_biproduct _ _
    (fun v : s ↦ T.diagramLift.obj v) fun v ↦ hv v) M hs

include he hαβ

/-- **Uniqueness in the universal property of Nori's diagram category.** Let `L'` be a functor from
the finite comodules over `A(D,T)` to `B` with a fibre marking `α : L' ⋙ U ≅ forget` and diagram
markings `β v : L' (T.diagramLift v) ≅ S v` that are compatible with `α` and `e`. Then `L'` is
isomorphic to `diagramUniversalFunctor e he`, by an isomorphism compatible with both markings
(`TauCeti.isoWhiskerRight_isoDiagramUniversalFunctor_trans` and
`TauCeti.isoDiagramUniversalFunctor_hom_app_diagramLift_obj_comp`), and it is the only isomorphism
compatible with the fibre markings (`TauCeti.eq_isoDiagramUniversalFunctor`). No exactness or
faithfulness of `L'` is assumed.

Its component at `M` is the morphism `L' M ⟶ diagramUniversalFunctor e he M` whose image under `U`
is the fibre marking of `L'` followed by the inverse of the fibre marking of
`diagramUniversalFunctor e he`. -/
noncomputable def isoDiagramUniversalFunctor : L' ≅ diagramUniversalFunctor e he :=
  Functor.fullyFaithfulCancelRight U.toReconstructionComodule
    (FGComoduleCat.isoOfFiberCoactEq _ _ (fiberCoactEq_reconstructionFiberIso e he α β hαβ))

/-- On the fibres, the component of `isoDiagramUniversalFunctor` at `M` is the fibre marking of
`L'` followed by the inverse of the fibre marking of `diagramUniversalFunctor e he`. -/
@[simp]
theorem map_isoDiagramUniversalFunctor_hom_app_hom_apply
    (M : FGComoduleCat.{u, max u₁ u, u} K T.DiagramCoalgebra) (y : U.obj (L'.obj M)) :
    (U.map ((isoDiagramUniversalFunctor e he α β hαβ).hom.app M)).hom y =
      ((diagramUniversalFunctorCompIso e he).inv.app M).hom ((α.hom.app M).hom y) := by
  refine (U.toReconstructionComodule_map_apply _ y).symm.trans ?_
  simp only [isoDiagramUniversalFunctor, Functor.fullyFaithfulCancelRight_hom_app,
    Functor.map_preimage]
  -- The carriers of `U (L' M)` and of the comodule attached to it agree only up to unfolding: the
  -- goal is ill-typed for `rw` and `simp` at reducible transparency, and consecutive steps live in
  -- different (definitionally equal) types, so the three steps are chained by `Eq.trans`.
  exact (FGComoduleCat.isoOfFiberCoactEq_hom_app_apply (reconstructionFiberIso α)
    (reconstructionFiberIso (diagramUniversalFunctorCompIso e he))
    (fiberCoactEq_reconstructionFiberIso e he α β hαβ) M y).trans
    ((reconstructionFiberIso_inv_app_hom_apply (diagramUniversalFunctorCompIso e he) M
      (((reconstructionFiberIso α).hom.app M).hom y)).trans
      (congrArg ((diagramUniversalFunctorCompIso e he).inv.app M).hom
        (reconstructionFiberIso_hom_app_hom_apply α M y)))

/-- On the fibres, the inverse component of `isoDiagramUniversalFunctor` at `M` is the fibre
marking of `diagramUniversalFunctor e he` followed by the inverse of the fibre marking of `L'`. -/
@[simp]
theorem map_isoDiagramUniversalFunctor_inv_app_hom_apply
    (M : FGComoduleCat.{u, max u₁ u, u} K T.DiagramCoalgebra)
    (y : U.obj ((diagramUniversalFunctor e he).obj M)) :
    (U.map ((isoDiagramUniversalFunctor e he α β hαβ).inv.app M)).hom y =
      (α.inv.app M).hom (((diagramUniversalFunctorCompIso e he).hom.app M).hom y) := by
  refine (U.toReconstructionComodule_map_apply _ y).symm.trans ?_
  simp only [isoDiagramUniversalFunctor, Functor.fullyFaithfulCancelRight_inv_app,
    Functor.map_preimage]
  -- As in `map_isoDiagramUniversalFunctor_hom_app_hom_apply`, the steps are chained by `Eq.trans`.
  exact (FGComoduleCat.isoOfFiberCoactEq_inv_app_apply (reconstructionFiberIso α)
    (reconstructionFiberIso (diagramUniversalFunctorCompIso e he))
    (fiberCoactEq_reconstructionFiberIso e he α β hαβ) M y).trans
    ((reconstructionFiberIso_inv_app_hom_apply α M
      (((reconstructionFiberIso (diagramUniversalFunctorCompIso e he)).hom.app M).hom y)).trans
      (congrArg (α.inv.app M).hom
        (reconstructionFiberIso_hom_app_hom_apply (diagramUniversalFunctorCompIso e he) M y)))

/-- **Compatibility with the fibre markings.** `U` of `isoDiagramUniversalFunctor`, followed by the
fibre marking of `diagramUniversalFunctor e he`, is the fibre marking `α` of `L'`. -/
theorem isoWhiskerRight_isoDiagramUniversalFunctor_trans :
    Functor.isoWhiskerRight (isoDiagramUniversalFunctor e he α β hαβ) U ≪≫
      diagramUniversalFunctorCompIso e he = α := by
  ext M y
  exact (congrArg ((diagramUniversalFunctorCompIso e he).hom.app M).hom
    (map_isoDiagramUniversalFunctor_hom_app_hom_apply e he α β hαβ M y)).trans
    (ModuleCat.hom_inv_apply ((diagramUniversalFunctorCompIso e he).app M) _)

/-- **Compatibility with the diagram markings.** On the lift of a vertex `v`,
`isoDiagramUniversalFunctor` followed by the diagram marking of `diagramUniversalFunctor e he` is
the diagram marking `β v` of `L'`. -/
@[reassoc (attr := simp)]
theorem isoDiagramUniversalFunctor_hom_app_diagramLift_obj_comp (v : D) :
    (isoDiagramUniversalFunctor e he α β hαβ).hom.app (T.diagramLift.obj v) ≫
      (diagramUniversalFunctorObjIso e he v).hom = (β v).hom := by
  -- Apply `U` and then `e v`: both sides become the fibre marking `α`.
  refine U.map_injective (ModuleCat.hom_ext (LinearMap.ext fun y ↦
    (e v).toLinearEquiv.injective ?_))
  have h := congr($(NatTrans.congr_app (congrArg Iso.hom
    (isoWhiskerRight_isoDiagramUniversalFunctor_trans e he α β hαβ)) (T.diagramLift.obj v)).hom y)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, ModuleCat.hom_comp, LinearMap.comp_apply,
    diagramUniversalFunctorCompIso_hom_app_diagramLift_obj_hom_apply, hαβ] at h
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, Iso.toLinearEquiv_apply]
  exact h

/-- **Uniqueness of the comparison.** An isomorphism `L' ≅ diagramUniversalFunctor e he` compatible
with the fibre markings is `isoDiagramUniversalFunctor`, since `U` is faithful. -/
theorem eq_isoDiagramUniversalFunctor {θ : L' ≅ diagramUniversalFunctor e he}
    (hθ : Functor.isoWhiskerRight θ U ≪≫ diagramUniversalFunctorCompIso e he = α) :
    θ = isoDiagramUniversalFunctor e he α β hαβ := by
  ext M
  refine U.map_injective ((cancel_mono ((diagramUniversalFunctorCompIso e he).hom.app M)).1 ?_)
  have h₁ := NatTrans.congr_app (congrArg Iso.hom hθ) M
  have h₂ := NatTrans.congr_app (congrArg Iso.hom
    (isoWhiskerRight_isoDiagramUniversalFunctor_trans e he α β hαβ)) M
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app] at h₁ h₂
  rw [h₁, h₂]

end Uniqueness

end TauCeti
