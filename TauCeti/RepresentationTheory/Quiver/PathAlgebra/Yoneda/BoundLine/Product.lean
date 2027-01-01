/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Yoneda.BoundLine.Projective
public import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.Algebra.Homology.Ext.Realization

/-!
# A nonzero shifted Yoneda product for the bound line

For graded right modules over `k(1 → 2 → 3)/(ba)` we use the graded head of a projective,
its quotient by the action of the arrow ideal. The last arrow gives an extension
from the last head to the middle head shifted by one. The first arrow gives
an extension from the middle head to the first projective shifted by one. Shifting that
extension once more and composing it after the extension for `b` gives a nonzero class of bidegree
`(2, 2)`. Thus in the convention of multiplication by composition it is the factor
corresponding to `b` that acts first.

This is the bound analogue of the free-path calculation
`TauCeti.PathAlgebra.gradedRightArrowExtClass_comp_mapExactFunctor_eq_zero`.
The argument uses dimension shifting via `TauCeti.precomp_extClass_bijective`
and the splitting criterion for a short exact sequence. For Yoneda multiplication
see C. Weibel, *An Introduction to Homological Algebra*, Section 3.4.

The product computation adapts the unpublished drafts `BoundThreeVertexYoneda` and
`BoundThreeVertexShifted` by the Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.PathAlgebra.BoundLine

open CategoryTheory CategoryTheory.Abelian GradedModuleCat MulOpposite Truncation.Two

universe u w
variable (k : Type u) [CommRing k]
local notation "P" => rightProjective k
local notation "a₁" => arrowMap k firstArrow
local notation "b₁" => arrowMap k lastArrow
local notation "q" => Limits.factorThruImage (arrowMap k lastArrow)
local notation "i₀" => Limits.image.ι (arrowMap k lastArrow)
local notation "G" => arrowIdealQuotientGrading k (LineQuiver 3) 2
local notation "F" => Equivalence.functor
  (GradedModuleCat.shift (InternalGrading.piece (InternalGrading.opposite G)))

-- Keeping this category explicit in the three short complexes lets their Ext classes
-- share one HasExt instance without comparing the underlying quotient presentations.
/-- The category of graded right modules over the bound line. -/
abbrev rightModuleCat := GradedModuleCat.{u} (G).opposite.piece

/-- The projective at the sink maps to the quotient by the last arrow image. -/
abbrev lastSequence : ShortComplex (rightModuleCat k) :=
  ShortComplex.mk i₀ (cokernelπ i₀) (comp_cokernelπ i₀)

/-- The short exact presentation of the last head. -/
theorem lastSequence_shortExact : (lastSequence k).ShortExact := shortExact_cokernelπ i₀

/-- The arrow from the first vertex presents the head at the middle vertex. -/
abbrev firstSequence : ShortComplex (rightModuleCat k) :=
  ShortComplex.mk a₁ (cokernelπ a₁) (comp_cokernelπ a₁)

/-- The first right arrow gives a short exact presentation with its source shifted by one. -/
theorem firstSequence_shortExact : (firstSequence k).ShortExact := shortExact_cokernelπ a₁

private theorem image_evaluate (x : (P middle).shiftObj 1) :
    (i₀).hom ((q).hom x) = (b₁).hom x :=
  LinearMap.congr_fun (congrArg Hom.hom (Limits.image.fac b₁)) x

/-- Factoring the last arrow onto its image preserves exactness. -/
theorem arrow_image_exact : Function.Exact ((F).map a₁).hom (q).hom := by
  have hi := (GradedModuleCat.mono_iff_injective i₀).mp inferInstance
  have h := arrowMaps_exact k
  rw [← Limits.image.fac b₁, GradedModuleCat.hom_comp] at h
  exact hi.comp_exact_iff_exact.mp h

/-- The shifted first arrow is the kernel of the projection onto the last arrow image. -/
abbrev arrowSequence : ShortComplex (rightModuleCat k) :=
  ShortComplex.mk ((F).map a₁) q
    (GradedModuleCat.hom_ext (arrow_image_exact k).linearMap_comp_eq_zero)

/-- The two arrow maps give the short exact sequence at the middle vertex. -/
theorem arrowSequence_shortExact : (arrowSequence k).ShortExact where
  exact := GradedModuleCat.exact_iff.2 (arrow_image_exact k)
  mono_f := inferInstanceAs (Mono ((F).map a₁))
  epi_g := inferInstanceAs (Epi q)

local notation "U" => ShortComplex.map (firstSequence k) (F)
local notation "D" => arrowSequence k

/-- The image of the last arrow is the middle head shifted by one. -/
def middleHeadIso : (D).X₃ ≅ (U).X₃ :=
  (arrowSequence_shortExact k).gIsCokernel.coconePointUniqueUpToIso
    ((firstSequence_shortExact k).map_of_exact (F)).gIsCokernel

/-- The identification carries the projection onto the arrow image to the shifted
quotient projection. -/
@[reassoc (attr := simp)]
theorem middleHeadIso_fac : (D).g ≫ (middleHeadIso k).hom = (U).g := by
  unfold middleHeadIso
  exact Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
    (arrowSequence_shortExact k).gIsCokernel
    ((firstSequence_shortExact k).map_of_exact (F)).gIsCokernel
    Limits.WalkingParallelPair.one

/-- The cover by the shifted middle projective admits no graded section. -/
private theorem middleSequence_no_section [Nontrivial k]
    (s : Limits.image b₁ ⟶ (P middle).shiftObj 1) (hs : s ≫ q = 𝟙 _) : False := by
  let y := (q).hom (vertexGenerator k middle)
  let firstScalar := op (arrowClass k firstArrow)
  have hb : ((i₀).hom y).val.unop = arrowClass k lastArrow :=
    (congrArg (fun x : P last => x.val.unop) (image_evaluate k _)).trans (arrowMap_generator k _)
  have ha : firstScalar • y = 0 := by
    apply (mono_iff_injective i₀).1 inferInstance
    rw [map_smul, map_zero]
    apply Subtype.ext
    apply unop_injective
    -- Right scalar action is left multiplication by the opposite element.
    change ((i₀).hom y).val.unop * arrowClass k firstArrow = 0
    rw [hb, arrowClass_mul_arrowClass]
  have hs' : (q).hom (s.hom y) = y :=
    LinearMap.congr_fun (congrArg Hom.hom hs) y
  have hz : arrowClass k lastArrow * (s.hom y).val.unop = arrowClass k lastArrow :=
    (arrowMap_val k _ _).symm.trans ((congrArg (fun x : P last => x.val.unop)
      ((image_evaluate k _).symm.trans (congrArg (i₀).hom hs'))).trans hb)
  have h := mul_firstArrow_of_lastArrow_mul k (s.hom y) hz
  have hs₀ : firstScalar • s.hom y = 0 :=
    (s.hom.map_smul firstScalar y).symm.trans ((congrArg s.hom ha).trans (map_zero _))
  have hz' : arrowClass k firstArrow = 0 :=
    h.symm.trans (congrArg (fun x : (P middle).shiftObj 1 => x.val.unop) hs₀)
  have h₁ := (one_smul k (arrowClass k firstArrow)).trans hz'
  exact one_ne_zero (eq_zero_of_smul_arrowClass_eq_zero k firstArrow 1 h₁)

variable [h : HasExt.{w} (rightModuleCat k)]

/-- The last arrow defines an extension of the last head by the shifted middle head. -/
def lastArrowExtClass : Ext.{w} (lastSequence k).X₃ ((firstSequence k).X₃.shiftObj 1) 1 :=
  (lastSequence_shortExact k).extClass.comp (Ext.mk₀ (middleHeadIso k).hom) (add_zero 1)

/-- The last arrow class transports the extension of the last head along the canonical
cokernel identification of its kernel with the shifted middle head. -/
theorem lastArrowExtClass_eq :
    lastArrowExtClass k =
      (lastSequence_shortExact k).extClass.comp (Ext.mk₀ (middleHeadIso k).hom) (add_zero 1) :=
  (rfl)

/-- The first arrow defines an extension of the middle head by the shifted first projective. -/
def firstArrowExtClass : Ext.{w} (firstSequence k).X₃ ((P first).shiftObj 1) 1 :=
  (firstSequence_shortExact k).extClass

/-- The first arrow class is the extension class of the presentation of the middle head. -/
theorem firstArrowExtClass_eq :
    firstArrowExtClass k = (firstSequence_shortExact k).extClass :=
  (rfl)

private theorem shifted_first :
    (Ext.mk₀ (middleHeadIso k).hom).comp ((firstArrowExtClass k).mapExactFunctor (F)) (zero_add 1) =
      (arrowSequence_shortExact k).extClass := by
  let f : D ⟶ U := ⟨𝟙 _, 𝟙 _, (middleHeadIso k).hom,
    (Category.id_comp _).trans (Category.comp_id _).symm,
    (Category.id_comp _).trans (middleHeadIso_fac k).symm⟩
  have e := (arrowSequence_shortExact k).extClass_naturality
    ((firstSequence_shortExact k).map_of_exact (F)) f
  rw [firstArrowExtClass_eq, Ext.mapExactFunctor_extClass]
  -- The third component of this map of sequences is the cokernel comparison.
  change (Ext.mk₀ f.τ₃).comp _ (zero_add 1) = (arrowSequence_shortExact k).extClass
  exact e.symm.trans (Ext.comp_mk₀_id _)

/-- The shifted first right arrow class composed after the last arrow is nonzero in degree
two over the actual quadratic quotient. -/
theorem rightArrowProduct_ne_zero [Nontrivial k] :
    (lastArrowExtClass k).comp ((firstArrowExtClass k).mapExactFunctor (F))
      (rfl : 1 + 1 = 2) ≠ 0 := by
  intro hz
  have he := (congrArg (fun x => Ext.comp x ((firstArrowExtClass k).mapExactFunctor (F))
    (rfl : 1 + 1 = 2)) (lastArrowExtClass_eq k)).symm.trans hz
  have hcomp := Ext.comp_assoc_of_second_deg_zero (lastSequence_shortExact k).extClass
    (Ext.mk₀ (middleHeadIso k).hom) ((firstArrowExtClass k).mapExactFunctor (F))
    (rfl : 1 + 1 = 2)
  have hz' := (congrArg (fun x => (lastSequence_shortExact k).extClass.comp x
    (rfl : 1 + 1 = 2)) (shifted_first k)).symm.trans (hcomp.symm.trans he)
  have hi := (precomp_extClass_bijective (lastSequence_shortExact k) (D).X₁ 0).injective
  have hm : (arrowSequence_shortExact k).extClass = 0 := hi (hz'.trans (map_zero _).symm)
  obtain ⟨s, hs⟩ := (arrowSequence_shortExact k).extClass_eq_zero_iff_exists_section.mp hm
  exact middleSequence_no_section k s hs

/-- Adding the two internal shifts gives a genuine nonzero extension from the last head
to the first vertex projective in weight two. -/
theorem rightArrowProduct_weightTwo_ne_zero [Nontrivial k] :
    let e := (shiftFunctorAddIso (G).opposite.piece 1 1).app (P first)
    ((lastArrowExtClass k).comp ((firstArrowExtClass k).mapExactFunctor (F))
      (rfl : 1 + 1 = 2)).comp (Ext.mk₀ e.hom) (add_zero 2) ≠ 0 := by
  let e := (shiftFunctorAddIso (G).opposite.piece 1 1).app (P first)
  let x := (lastArrowExtClass k).comp ((firstArrowExtClass k).mapExactFunctor (F)) (rfl : 1 + 1 = 2)
  -- Name the unnormalized product before transporting its target.
  change x.comp (Ext.mk₀ e.hom) (add_zero 2) ≠ 0
  intro hz
  apply rightArrowProduct_ne_zero k
  apply (extAddEquivOfIso (Iso.refl (lastSequence k).X₃) e 2).map_eq_zero_iff.1
  exact (extAddEquivOfIso_apply (Iso.refl (lastSequence k).X₃) e 2 x).trans
    ((Ext.mk₀_id_comp _).trans hz)

end TauCeti.PathAlgebra.BoundLine
