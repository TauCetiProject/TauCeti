/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.Algebra.Category.CommAlgCat.DirectLimit
import Mathlib.CategoryTheory.Category.ULift
import TauCeti.Algebra.Category.CommAlgCat.BaseChange
import TauCeti.Algebra.Category.CommAlgCat.FilteredColimits
import TauCeti.Algebra.Category.CommAlgCat.IndexedTensorProduct
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.Algebra.Colimit.Ring.Ideal
import TauCeti.RingTheory.Flat.Colimit

/-!
# Faithful flatness of filtered colimits of algebras

`CategoryTheory.Limits.IsColimit.faithfullyFlat` shows that a small filtered colimit of
faithfully flat commutative algebras is faithfully flat. Flatness follows from
`RingHom.Flat.of_isColimit_codomain`.
For each maximal ideal of the base, extension of scalars to the residue field preserves
the colimit, and `CommRingCat.FilteredColimits.nontrivial` gives a nonzero fibre.
`TauCeti.Module.FaithfullyFlat.directLimit` proves the same for the algebraic `DirectLimit`, with
stages in an arbitrary universe: it is flat by `TauCeti.Module.Flat.directLimit`, and the relation
`1 ∈ I · colim B i`, for an ideal `I` of the base, lifts to a stage.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u v w

namespace CategoryTheory.Limits.IsColimit

/-- The colimit of a filtered diagram of flat commutative `R`-algebras is flat over `R`, for an
index category in the universe of the algebras. -/
private theorem flat_pt_of_isFiltered {R : Type u} [CommRing R] {J : Type (max u v)}
    [SmallCategory J] [IsFiltered J] {F : J ⥤ CommAlgCat.{max u v} R} {c : Cocone F}
    (hc : IsColimit c) [hF : ∀ j, Module.Flat R (F.obj j)] : Module.Flat R c.pt := by
  have hRing := isColimitOfPreserves (forget₂ (CommAlgCat R) CommRingCat) hc
  apply RingHom.flat_algebraMap_iff.mp
  refine RingHom.Flat.of_isColimit_codomain hRing (algebraMap R c.pt)
    (fun j ↦ algebraMap R (F.obj j)) ?_ ?_ ?_
  · intro j k t
    simpa only [Functor.comp_map, CommAlgCat.forget₂_commRingCat_map, CommRingCat.hom_ofHom]
      using (F.map t).hom.comp_algebraMap
  · intro j
    simpa only [Functor.mapCocone_ι_app, CommAlgCat.forget₂_commRingCat_map,
      CommRingCat.hom_ofHom, Functor.mapCocone_pt, CommAlgCat.forget₂_commRingCat_obj,
      Functor.const_obj_obj, CommRingCat.coe_of] using (c.ι.app j).hom.comp_algebraMap
  · exact fun j ↦ (RingHom.flat_algebraMap_iff (S := F.obj j)).mpr (hF j)

/-- The colimit of a small filtered diagram of faithfully flat commutative `R`-algebras is
faithfully flat over `R`. The empty diagram has colimit `R`. -/
theorem faithfullyFlat {R : Type u} [CommRing R] {J : Type v} [SmallCategory J]
    [IsFilteredOrEmpty J]
    {F : J ⥤ CommAlgCat.{max u v w} R} {c : Cocone F} (hc : IsColimit c)
    [∀ j, Module.FaithfullyFlat R (F.obj j)] : Module.FaithfullyFlat R c.pt := by
  cases isEmpty_or_nonempty J
  · have hinit : IsInitial c.pt := isColimitEquivIsInitialOfIsEmpty (CommAlgCat.{max u v w} R) c hc
    have : Small.{max u v w} R := small_max.{max v w} R
    let e := CommAlgCat.algEquivOfIso
      (hinit.uniqueUpToIso (CommAlgCat.isInitialShrink.{max u v w} R))
    exact Module.FaithfullyFlat.of_linearEquiv R R
      (e.trans (Shrink.algEquiv R R)).toLinearEquiv
  have : IsFiltered J := ⟨⟩
  let e : AsSmall.{max u v w} J ≌ J := AsSmall.equiv.symm
  have : IsFiltered (AsSmall.{max u v w} J) := IsFiltered.of_equivalence e.symm
  have hc' := hc.whiskerEquivalence e
  have stageFlat (j : AsSmall.{max u v w} J) : Module.FaithfullyFlat R ((e.functor ⋙ F).obj j) := by
    simp only [Functor.comp_obj]
    infer_instance
  have hflat : Module.Flat R c.pt := by
    have (j : AsSmall.{max u v w} J) : Module.Flat R ((e.functor ⋙ F).obj j) :=
      (stageFlat j).toFlat
    exact flat_pt_of_isFiltered.{u, max v w} hc'
  refine ⟨fun m hm ↦ ?_⟩
  have hfiber : Nontrivial ((R ⧸ m) ⊗[R] c.pt) := by
    have : m.IsMaximal := hm
    have : (CommAlgCat.extendScalars.{u, u, max u v w} R (R ⧸ m)).IsLeftAdjoint :=
      CommAlgCat.extendScalars_isLeftAdjoint.{u, u, max v w} R (R ⧸ m)
    let E := CommAlgCat.extendScalars.{u, u, max u v w} R (R ⧸ m) ⋙
      forget₂ (CommAlgCat.{max u v w} (R ⧸ m)) CommRingCat.{max u v w}
    have hE (A : CommAlgCat.{max u v w} R) : (E.obj A : Type _) = (R ⧸ m) ⊗[R] A := by
      rw [Functor.comp_obj, CommAlgCat.forget₂_commRingCat_obj, CommAlgCat.extendScalars_obj,
        CommRingCat.coe_of, CommAlgCat.coe_of]
    have (j : AsSmall.{max u v w} J) : Nontrivial (((e.functor ⋙ F) ⋙ E).obj j) := by
      rw [Functor.comp_obj, hE]
      infer_instance
    simpa only [Functor.mapCocone_pt, Cocone.whisker_pt, hE] using
      CommRingCat.FilteredColimits.nontrivial (isColimitOfPreserves E hc')
  have : Nontrivial (c.pt ⧸ (m • (⊤ : Submodule R c.pt))) :=
    (TensorProduct.quotTensorEquivQuotSMul c.pt m).toEquiv.symm.nontrivial
  exact Submodule.Quotient.nontrivial_iff.mp this

end CategoryTheory.Limits.IsColimit

namespace TauCeti.Module

section CommRing

variable {R ι : Type*} [CommRing R] [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  (B : ι → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
  (f : ∀ i j, i ≤ j → B i →ₐ[R] B j) [DirectedSystem B (f · · ·)]

/-- The direct limit of a nonempty directed system of faithfully flat `R`-algebras is faithfully
flat over `R`. The stages may live in any universe. -/
theorem FaithfullyFlat.directLimit [∀ i, _root_.Module.FaithfullyFlat R (B i)] :
    _root_.Module.FaithfullyFlat R (_root_.DirectLimit B f) := by
  -- It is flat by `Flat.directLimit`. If an ideal `I` of `R` generates the unit ideal of the
  -- direct limit, then it already generates the unit ideal of some stage, so `I = R`.
  refine (_root_.Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top R _).mpr
    ⟨Flat.directLimit B f, fun I hI ↦ ?_⟩
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff] at hI
  -- The extension of `I` to the direct limit is the colimit of its extensions to the stages.
  let J (i : ι) : Ideal (B i) := I.map (algebraMap R (B i))
  have hJ (i j : ι) (hij : i ≤ j) : J i ≤ (J j).comap (f i j hij) := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    exact le_of_eq (congrArg (I.map ·) (f i j hij).comp_algebraMap)
  have hmap (i : ι) : (J i).map (_root_.DirectLimit.Ring.of B f i) =
      I.map (algebraMap R (_root_.DirectLimit B f)) := by
    rw [Ideal.map_map]
    exact congrArg (I.map ·) (_root_.DirectLimit.Algebra.of B f i).comp_algebraMap
  let i := Classical.arbitrary ι
  have hI' : _root_.DirectLimit.Ring.of B f i 1 ∈
      ⨆ i, (J i).map (_root_.DirectLimit.Ring.of B f i) := by
    simp [hmap, hI]
  -- So `1` lies in the extension of `I` to some stage `j`, which is faithfully flat over `R`.
  obtain ⟨j, _, hj⟩ := (TauCeti.DirectLimit.Ring.of_mem_iSup_map_of_iff hJ).mp hI'
  rw [map_one, ← Ideal.eq_top_iff_one] at hj
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B j) I]
  exact (congrArg (Ideal.comap _) hj).trans Ideal.comap_top

end CommRing

end TauCeti.Module
