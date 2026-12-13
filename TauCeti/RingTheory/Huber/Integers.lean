/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.IntermediateField.FilteredColimit
public import TauCeti.RingTheory.Huber.Normed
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
-/

public section

noncomputable section

open TauCeti.Huber

namespace RingHom

variable {L M N : Type*} [NormedField L] [NormedField M] [NormedField N]
  [IsUltrametricDist L] [IsUltrametricDist M] [IsUltrametricDist N]

/-- The restriction of an isometric field embedding to the rings of integers. -/
def powerBoundedRestrict (f : L →+* M) (hf : Isometry f) :
    powerBoundedSubring L →+* powerBoundedSubring M :=
  f.restrict _ _ fun x hx ↦ by
    simpa only [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one,
      hf.norm_map_of_map_zero (map_zero f)] using hx

@[simp]
theorem coe_powerBoundedRestrict (f : L →+* M) (hf : Isometry f) (x : powerBoundedSubring L) :
    (f.powerBoundedRestrict hf x : M) = f x := (rfl)

@[simp]
theorem powerBoundedRestrict_id :
    (RingHom.id L).powerBoundedRestrict isometry_id = RingHom.id (powerBoundedSubring L) :=
  (rfl)

/-- Restriction to integer rings respects composition of isometric embeddings. -/
theorem powerBoundedRestrict_comp (g : M →+* N) (f : L →+* M) (hg : Isometry g)
    (hf : Isometry f) :
    (g.comp f).powerBoundedRestrict (hg.comp hf) =
      (g.powerBoundedRestrict hg).comp (f.powerBoundedRestrict hf) := (rfl)

/-- The embedding of integer rings preserves distances. -/
theorem isometry_powerBoundedRestrict (f : L →+* M) (hf : Isometry f) :
    Isometry (f.powerBoundedRestrict hf) :=
  Isometry.of_dist_eq fun x y ↦ hf.dist_eq x y

/-- An isometric extension of ultrametric fields reflects divisibility of integers. -/
@[simp]
theorem powerBoundedRestrict_dvd_iff (f : L →+* M) (hf : Isometry f)
    {a b : powerBoundedSubring L} :
    f.powerBoundedRestrict hf a ∣ f.powerBoundedRestrict hf b ↔ a ∣ b := by
  simp only [powerBoundedSubring.dvd_iff_norm_le, coe_powerBoundedRestrict,
    hf.norm_map_of_map_zero (map_zero f)]

/-- The integer ring of a dense subfield is dense in the ambient integer ring. -/
theorem denseRange_powerBoundedRestrict (f : L →+* M) (hf : Isometry f) (hd : DenseRange f) :
    DenseRange (f.powerBoundedRestrict hf) := by
  refine Metric.denseRange_iff.mpr fun x ε hε ↦ ?_
  obtain ⟨y, hy⟩ := hd.exists_dist_lt (x : M) (lt_min hε one_pos)
  have hx : (x : M) ∈ Metric.closedBall 0 1 := by
    rw [← coe_powerBoundedSubring_eq_closedBall]
    exact x.property
  have hfy : f y ∈ Metric.closedBall 0 1 := by
    rw [IsUltrametricDist.closedBall_eq_of_mem hx, Metric.mem_closedBall, dist_comm]
    exact (lt_min_iff.mp hy).2.le
  have hy' : y ∈ powerBoundedSubring L := by
    rw [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one,
      ← hf.norm_map_of_map_zero (map_zero f) y]
    exact mem_closedBall_zero_iff.mp hfy
  exact ⟨⟨y, hy'⟩, (lt_min_iff.mp hy).1⟩

end RingHom

open CategoryTheory Limits

namespace TauCeti.IntermediateField

variable (K L : Type*) [Field K] [NormedField L] [Algebra K L] [IsUltrametricDist L]

/-- The integer rings of the finite subextensions of `L/K`, with inclusion maps. -/
def finiteSubextensionIntegerDiagram : FiniteSubextension K L ⥤ CommRingCat where
  obj E := .of (powerBoundedSubring E.val)
  map f := CommRingCat.ofHom
    ((_root_.IntermediateField.inclusion (leOfHom f)).toRingHom.powerBoundedRestrict
      (Isometry.of_dist_eq fun _ _ ↦ rfl))

/-- The cocone of inclusions of the integer rings of finite subextensions into `L°`. -/
def finiteSubextensionIntegerCocone : Cocone (finiteSubextensionIntegerDiagram K L) where
  pt := .of (powerBoundedSubring L)
  ι.app E := CommRingCat.ofHom
    ((algebraMap E.val L).powerBoundedRestrict isometry_subtypeVal)

@[simp]
theorem finiteSubextensionIntegerDiagram_obj (E : FiniteSubextension K L) :
    (finiteSubextensionIntegerDiagram K L).obj E = CommRingCat.of (powerBoundedSubring E.val) :=
  (rfl)

@[simp]
theorem finiteSubextensionIntegerDiagram_map {E F : FiniteSubextension K L} (f : E ⟶ F) :
    eqToHom (finiteSubextensionIntegerDiagram_obj K L E).symm ≫
      (finiteSubextensionIntegerDiagram K L).map f ≫
      eqToHom (finiteSubextensionIntegerDiagram_obj K L F) =
      CommRingCat.ofHom
        ((_root_.IntermediateField.inclusion (leOfHom f)).toRingHom.powerBoundedRestrict
          (Isometry.of_dist_eq fun _ _ ↦ rfl)) := by
  rfl

@[simp]
theorem finiteSubextensionIntegerCocone_pt :
    (finiteSubextensionIntegerCocone K L).pt = CommRingCat.of (powerBoundedSubring L) :=
  (rfl)

@[simp]
theorem finiteSubextensionIntegerCocone_ι_app (E : FiniteSubextension K L) :
    eqToHom (finiteSubextensionIntegerDiagram_obj K L E).symm ≫
      (finiteSubextensionIntegerCocone K L).ι.app E ≫
      eqToHom (finiteSubextensionIntegerCocone_pt K L) =
      CommRingCat.ofHom ((algebraMap E.val L).powerBoundedRestrict isometry_subtypeVal) := by
  rfl

/-- The integer ring of an algebraic extension is the filtered colimit of the integer
rings of its finite subextensions. -/
def isColimitFiniteSubextensionIntegerCocone [Algebra.IsAlgebraic K L] :
    IsColimit (finiteSubextensionIntegerCocone K L) := by
  apply isColimitOfReflects (forget CommRingCat)
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro x
    -- Use the field colimit to locate the element, then reflect the unit ball.
    let a : powerBoundedSubring L := x
    obtain ⟨E, z, hz⟩ := Concrete.isColimit_exists_rep _
      (isColimitFiniteSubextensionCocone K L)
      (eqToHom (finiteSubextensionCocone_pt K L).symm (a : L))
    let y : E.val := eqToHom (finiteSubextensionDiagram_obj K L E) z
    -- Transport the cocone equation to the concrete fields using its leg formula.
    have h : (y : L) = a := by
      have he := ConcreteCategory.congr_hom (finiteSubextensionCocone_ι_app K L E) y
      simp only [y, ConcreteCategory.comp_apply] at he
      simpa [y, ← ConcreteCategory.comp_apply, hz] using he.symm
    have hy' : (y : E.val) ∈ powerBoundedSubring E.val := by
      rw [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one]
      have ha := isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp a.property)
      rw [← h] at ha
      exact ha
    exact ⟨E, ⟨y, hy'⟩, Subtype.ext h.symm⟩
  · intro E x y hxy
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
    (isColimitFiniteSubextensionIntegerCocone K L) z
  refine ⟨E, y, fun i ↦ ?_⟩
  have he : (algebraMap E.val L).powerBoundedRestrict isometry_subtypeVal (y i) = z i := hy i
  rw [he, powerBoundedSubring.dvd_iff_norm_le]
  have hi := hz i
  rw [dist_eq_norm] at hi
  exact hi.le

end TauCeti.IntermediateField
