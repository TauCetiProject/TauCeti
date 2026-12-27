/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Field.IntermediateField
public import TauCeti.FieldTheory.IntermediateField.FilteredColimit
public import TauCeti.RingTheory.Huber.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Integer rings in algebraic extensions of ultrametric fields

For an ultrametric field `L`, the plus ring of the Huber pair `(L, L°)` is the closed unit
ball `powerBoundedSubring L`. An isometric field embedding restricts to these rings and
reflects divisibility, so a congruence modulo a power of a pseudouniformiser can be tested
before or after the embedding.

For an algebraic extension `L/K`, the integer rings of the finite intermediate fields have
colimit `L°` in commutative rings. The diagram uses the same indexing category as
`TauCeti.IntermediateField.finiteSubextensionDiagram`. If `L` sits densely in another
ultrametric field, any finite family of integers there can be represented modulo any
nonzero principal ideal at a single finite stage.

Over a complete nontrivially normed field `K`, the finite subextensions of a normed extension
`L/K` are complete, being finite-dimensional over `K`. With this instance each of them is a
complete normed field, as needed for its own adic spectrum.
-/

public section

noncomputable section

open TauCeti.Huber

open CategoryTheory Limits

namespace TauCeti.IntermediateField

variable (K L : Type*) [Field K] [NormedField L] [Algebra K L] [IsUltrametricDist L]

/-- The integer rings of the finite subextensions of `L/K`, with inclusion maps. -/
def finiteSubextensionPowerBoundedDiagram : FiniteSubextension K L ⥤ CommRingCat where
  obj E := .of (powerBoundedSubring E.val)
  map f := CommRingCat.ofHom
    ((_root_.IntermediateField.inclusion (leOfHom f)).toRingHom.powerBoundedRestrict
      (_root_.IntermediateField.isometry_inclusion (leOfHom f)))

/-- The cocone of inclusions of the integer rings of finite subextensions into `L°`. -/
def finiteSubextensionPowerBoundedCocone : Cocone (finiteSubextensionPowerBoundedDiagram K L) where
  pt := .of (powerBoundedSubring L)
  ι.app E := CommRingCat.ofHom
    ((algebraMap E.val L).powerBoundedRestrict isometry_subtypeVal)
  ι.naturality E F f := by
    apply CommRingCat.hom_ext
    exact (RingHom.powerBoundedRestrict_comp (algebraMap F.val L)
      (_root_.IntermediateField.inclusion (leOfHom f)).toRingHom
      isometry_subtypeVal (_root_.IntermediateField.isometry_inclusion (leOfHom f))).symm

@[simp]
theorem finiteSubextensionPowerBoundedDiagram_obj (E : FiniteSubextension K L) :
    (finiteSubextensionPowerBoundedDiagram K L).obj E =
      CommRingCat.of (powerBoundedSubring E.val) :=
  (rfl)

@[simp]
theorem finiteSubextensionPowerBoundedDiagram_map {E F : FiniteSubextension K L} (f : E ⟶ F) :
    eqToHom (finiteSubextensionPowerBoundedDiagram_obj K L E).symm ≫
      (finiteSubextensionPowerBoundedDiagram K L).map f ≫
      eqToHom (finiteSubextensionPowerBoundedDiagram_obj K L F) =
      CommRingCat.ofHom
        ((_root_.IntermediateField.inclusion (leOfHom f)).toRingHom.powerBoundedRestrict
          (_root_.IntermediateField.isometry_inclusion (leOfHom f))) := by
  rfl

@[simp]
theorem finiteSubextensionPowerBoundedCocone_pt :
    (finiteSubextensionPowerBoundedCocone K L).pt = CommRingCat.of (powerBoundedSubring L) :=
  (rfl)

@[simp]
theorem finiteSubextensionPowerBoundedCocone_ι_app (E : FiniteSubextension K L) :
    eqToHom (finiteSubextensionPowerBoundedDiagram_obj K L E).symm ≫
      (finiteSubextensionPowerBoundedCocone K L).ι.app E ≫
      eqToHom (finiteSubextensionPowerBoundedCocone_pt K L) =
      CommRingCat.ofHom ((algebraMap E.val L).powerBoundedRestrict isometry_subtypeVal) := by
  rfl

-- Inside this module the diagram and point reduce to their integer rings, so the
-- transports in finiteSubextensionPowerBoundedCocone_ι_app can be omitted.
private theorem finiteSubextensionPowerBoundedCocone_ι_app_apply (E : FiniteSubextension K L)
    (x : ToType ((finiteSubextensionPowerBoundedDiagram K L).obj E)) :
    (finiteSubextensionPowerBoundedCocone K L).ι.app E x =
      (algebraMap E.val L).powerBoundedRestrict isometry_subtypeVal x :=
  ConcreteCategory.congr_hom (finiteSubextensionPowerBoundedCocone_ι_app K L E) x

private theorem forget_finiteSubextensionPowerBoundedCocone_ι_app_apply
    (E : FiniteSubextension K L)
    (x : (finiteSubextensionPowerBoundedDiagram K L ⋙ forget CommRingCat).obj E) :
    ((forget CommRingCat).mapCocone (finiteSubextensionPowerBoundedCocone K L)).ι.app E x =
      (algebraMap E.val L).powerBoundedRestrict isometry_subtypeVal x := by
  rw [Functor.mapCocone_ι_app]
  exact (CommRingCat.forget_map_apply _ x).trans
    (finiteSubextensionPowerBoundedCocone_ι_app_apply K L E x)

/-- The integer ring of an algebraic extension is the filtered colimit of the integer
rings of its finite subextensions. -/
def isColimitFiniteSubextensionPowerBoundedCocone [Algebra.IsAlgebraic K L] :
    IsColimit (finiteSubextensionPowerBoundedCocone K L) := by
  apply isColimitOfReflects (forget CommRingCat)
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro x
    -- Use the field colimit to locate the element, then reflect the unit ball.
    let a : powerBoundedSubring L := x
    obtain ⟨E, z, hz⟩ := Concrete.isColimit_exists_rep _
      (isColimitFiniteSubextensionCocone K L)
      (eqToHom (finiteSubextensionCocone_pt K L).symm (a : L))
    let y : E.val := eqToHom (finiteSubextensionDiagram_obj K L E) z
    -- Move the stage transport across the field cocone equation before evaluating at z.
    have leg_apply :
        eqToHom (finiteSubextensionCocone_pt K L) ((finiteSubextensionCocone K L).ι.app E z) =
          (y : L) := by
      have leg := (eqToHom_comp_iff ..).mp (finiteSubextensionCocone_ι_app K L E)
      rw [← ConcreteCategory.comp_apply, leg, ConcreteCategory.comp_apply,
        CommRingCat.ofHom_apply, _root_.IntermediateField.algebraMap_apply]
    have h : (y : L) = a := by
      rw [← leg_apply, hz]
      exact CommRingCat.hom_inv_apply (eqToIso (finiteSubextensionCocone_pt K L)) a
    have hy' : (y : E.val) ∈ powerBoundedSubring E.val := by
      rw [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one]
      have ha := isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp a.property)
      rw [← h] at ha
      exact ha
    let b : powerBoundedSubring E.val := ⟨y, hy'⟩
    refine ⟨E, b, ?_⟩
    -- Compare the two integers in L before passing back to the forgotten cocone.
    have hb : (algebraMap E.val L).powerBoundedRestrict isometry_subtypeVal b = a := by
      apply Subtype.ext
      rw [RingHom.coe_powerBoundedRestrict (algebraMap E.val L) isometry_subtypeVal,
        _root_.IntermediateField.algebraMap_apply]
      exact h
    exact ((forget_finiteSubextensionPowerBoundedCocone_ι_app_apply K L E b).trans hb).symm
  · intro E x y hxy
    simp only [forget_finiteSubextensionPowerBoundedCocone_ι_app_apply] at hxy
    have h : x = y :=
      ((algebraMap E.val L).isometry_powerBoundedRestrict isometry_subtypeVal).injective hxy
    exact ⟨E, 𝟙 E, by rw [h]⟩

variable {L} {M : Type*} [NormedField M] [IsUltrametricDist M]

/-- In a field containing a dense algebraic extension of `K`, a finite family of integers can
be lifted modulo any nonzero integer from a single finite subextension. -/
theorem exists_finiteSubextension_dvd_sub [Algebra.IsAlgebraic K L] (f : L →+* M)
    (hf : Isometry f) (hd : DenseRange f) {ι : Type*} [Finite ι]
    (x : ι → powerBoundedSubring M) {a : powerBoundedSubring M} (ha : a ≠ 0) :
    ∃ (E : FiniteSubextension K L) (y : ι → powerBoundedSubring E.val),
      ∀ i, a ∣ x i - f.powerBoundedRestrict hf
        ((algebraMap E.val L).powerBoundedRestrict isometry_subtypeVal (y i)) := by
  have hpos : 0 < ‖(a : M)‖ := norm_pos_iff.mpr (fun h ↦ ha (Subtype.ext h))
  choose z hz using fun i ↦
    (f.denseRange_powerBoundedRestrict hf hd).exists_dist_lt (x i) hpos
  obtain ⟨E, y, hy⟩ := Concrete.isColimit_exists_rep_fin _
    (isColimitFiniteSubextensionPowerBoundedCocone K L) z
  refine ⟨E, y, fun i ↦ ?_⟩
  have he := hy i
  rw [finiteSubextensionPowerBoundedCocone_ι_app_apply] at he
  rw [he, powerBoundedSubring.dvd_iff_norm_le]
  have hi := hz i
  rw [dist_eq_norm] at hi
  exact hi.le

/-- A finite subextension of a normed extension of a complete nontrivially normed field is
complete, being finite-dimensional. -/
instance {K L : Type*} [NontriviallyNormedField K] [CompleteSpace K] [NormedField L]
    [NormedAlgebra K L] (E : FiniteSubextension K L) : CompleteSpace E.val :=
  have := E.property
  FiniteDimensional.completeSpace K E.val

end TauCeti.IntermediateField
