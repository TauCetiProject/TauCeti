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
import TauCeti.RingTheory.Flat.Colimit

/-!
# Faithful flatness of filtered colimits of algebras

`CategoryTheory.Limits.IsColimit.faithfullyFlat` shows that a small filtered colimit of
faithfully flat commutative algebras is faithfully flat. Flatness follows from
`RingHom.Flat.of_isColimit_codomain`.
For each maximal ideal of the base, extension of scalars to the residue field preserves
the colimit, and `CommRingCat.FilteredColimits.nontrivial` gives a nonzero fibre.
`TauCeti.Module.FaithfullyFlat.directLimit` applies it to the algebraic `DirectLimit`.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u v w

namespace CategoryTheory.Limits.IsColimit

/-- The colimit of a small filtered diagram of faithfully flat commutative `R`-algebras is
faithfully flat over `R`. The empty diagram has colimit `R`. -/
theorem faithfullyFlat {R : Type u} [CommRing R] {J : Type v} [SmallCategory J]
    [IsFilteredOrEmpty J]
    {F : J ⥤ CommAlgCat.{max u v w} R} {c : Cocone F} (hc : IsColimit c)
    [∀ j, Module.FaithfullyFlat R (F.obj j)] : Module.FaithfullyFlat R c.pt := by
  cases isEmpty_or_nonempty J
  · have hinit : IsInitial c.pt := isColimitEquivIsInitialOfIsEmpty (CommAlgCat.{max u v w} R) c hc
    let down : ULift.{max v w} R ≃ₐ[R] R := ULift.algEquiv
    have hbase : IsInitial (CommAlgCat.of R (ULift.{max v w} R)) :=
      .ofUniqueHom (fun A ↦ CommAlgCat.ofHom ((Algebra.ofId R A).comp down.toAlgHom))
        fun A f ↦ CommAlgCat.hom_ext
          (AlgHom.ext fun x ↦ f.hom.commutes (down x))
    let e := CommAlgCat.algEquivOfIso (hinit.uniqueUpToIso hbase)
    exact Module.FaithfullyFlat.of_linearEquiv R R (e.trans down).toLinearEquiv
  have : IsFiltered J := ⟨⟩
  let e : AsSmall.{max u v w} J ≌ J := AsSmall.equiv.symm
  have : IsFiltered (AsSmall.{max u v w} J) := IsFiltered.of_equivalence e.symm
  have hc' := hc.whiskerEquivalence e
  have stageFlat (j : AsSmall.{max u v w} J) : Module.FaithfullyFlat R ((e.functor ⋙ F).obj j) := by
    simp only [Functor.comp_obj]
    infer_instance
  have hflat : Module.Flat R c.pt := by
    have hRing := isColimitOfPreserves (forget₂ (CommAlgCat R) CommRingCat) hc'
    apply RingHom.flat_algebraMap_iff.mp
    refine RingHom.Flat.of_isColimit_codomain hRing (algebraMap R c.pt)
      (fun j ↦ algebraMap R ((e.functor ⋙ F).obj j)) ?_ ?_ ?_
    · intro j k t
      simpa only [Functor.comp_map, CommAlgCat.forget₂_commRingCat_map, CommRingCat.hom_ofHom]
        using ((e.functor ⋙ F).map t).hom.comp_algebraMap
    · intro j
      simpa only [Functor.mapCocone_ι_app, CommAlgCat.forget₂_commRingCat_map,
        CommRingCat.hom_ofHom, Functor.mapCocone_pt, Cocone.whisker_pt,
        CommAlgCat.forget₂_commRingCat_obj, Functor.const_obj_obj, CommRingCat.coe_of]
        using ((c.whisker e.functor).ι.app j).hom.comp_algebraMap
    · exact fun j ↦ (RingHom.flat_algebraMap_iff (S := ((e.functor ⋙ F).obj j))).mpr
        (stageFlat j).toFlat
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

namespace TauCeti.Module.FaithfullyFlat

/-- The direct limit of a nonempty directed system of faithfully flat `R`-algebras
is faithfully flat over `R`. -/
theorem directLimit {R : Type u} {ι : Type v} [CommRing R] [Preorder ι]
    [Nonempty ι] [IsDirectedOrder ι] (B : ι → Type (max u v w))
    [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    (f : ∀ i j, i ≤ j → B i →ₐ[R] B j) [DirectedSystem B (f · · ·)]
    [∀ i, _root_.Module.FaithfullyFlat R (B i)] :
    _root_.Module.FaithfullyFlat R (_root_.DirectLimit B f) :=
  (TauCeti.CommAlgCat.directLimitIsColimit.{v, max u w} B f).faithfullyFlat

end TauCeti.Module.FaithfullyFlat
