/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.Algebra.Homology.Ext.Realization
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Two.Kernel

/-!
# Nonzero shifted Yoneda products in square-zero path algebras

Let `a : i ⟶ j` and `b : j ⟶ l` be consecutive arrows. In the square-zero
truncation, the image of each arrow is the vertex augmentation module at
its source shifted by one. If each arrow is the unique arrow entering its
target, this identifies the kernel of each target augmentation and gives
a pair of extensions. Composing the class of `b` with the shifted class of
`a` gives a nonzero class of bidegree `(2, 2)` over a nontrivial coefficient ring.

This is the bound analogue of the free-path calculation
`TauCeti.PathAlgebra.gradedRightArrowExtClass_comp_mapExactFunctor_eq_zero`.
The argument uses dimension shifting via `TauCeti.precomp_extClass_bijective`
and the splitting criterion for a short exact sequence. For Yoneda multiplication
see C. Weibel, *An Introduction to Homological Algebra*, Section 3.4.

The product computation adapts the unpublished drafts `BoundThreeVertexYoneda`,
`BoundThreeVertexShifted` and `BoundThreeVertexObstruction` by the Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.PathAlgebra.Truncation.Two

open CategoryTheory CategoryTheory.Abelian GradedModuleCat MulOpposite

universe u v uk w
variable (k : Type uk) [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {i j l : Q} (a : i ⟶ j) (b : j ⟶ l)

local notation "G" => arrowIdealQuotientGrading k Q 2

local notation "P" => rightProjective k 2
local notation "S" => rightVertexAugmentation k 2
local notation "π" => rightVertexAugmentationπ k 2
local notation "b₁" => arrowMap k 2 b
local notation "q" => Limits.factorThruImage (arrowMap k 2 b)
local notation "ι" => Limits.image.ι (arrowMap k 2 b)
local notation "F" => GradedModuleCat.shiftFunctor
  (𝒜 := InternalGrading.piece (InternalGrading.opposite G)) 1

private theorem exact_kernelι_factorThruImage :
    Function.Exact (kernelι ((F).map (π j))).hom (q).hom := by
  have h : Function.Exact (kernelι ((F).map (π j))).hom (b₁).hom := by
    rw [LinearMap.exact_iff, hom_kernelι, Submodule.range_subtype, hom_shiftFunctor_map]
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    exact arrowMap_hom_apply_eq_zero_iff k b x
  rw [← Limits.image.fac b₁, GradedModuleCat.hom_comp] at h
  exact ((mono_iff_injective ι).mp inferInstance).comp_exact_iff_exact.mp h

private abbrev imageSequence : ShortComplex (gradedRightModuleCat k Q 2) :=
  ShortComplex.mk (kernelι ((F).map (π j))) q
    (GradedModuleCat.hom_ext (exact_kernelι_factorThruImage k b).linearMap_comp_eq_zero)

private def imageCokernel :
    Limits.IsColimit (Limits.CokernelCofork.ofπ q (imageSequence k b).zero) := by
  letI : Epi (imageSequence k b).g := inferInstanceAs (Epi q)
  exact (GradedModuleCat.exact_iff.2 (exact_kernelι_factorThruImage k b) :
    (imageSequence k b).Exact).gIsCokernel

private def shiftedAugmentationCokernel (j : Q) :
    Limits.IsColimit (Limits.CokernelCofork.ofπ ((F).map (π j)) (kernelι_comp _)) :=
  (shortExact_kernelι _ ((epi_iff_surjective ((F).map (π j))).mp inferInstance)).gIsCokernel

/-- The image of any arrow is the shifted vertex augmentation module at its source.
Both are cokernels of the inclusion of the kernel of the shifted augmentation. -/
def imageArrowIso : Limits.image b₁ ≅ (S j).shiftObj 1 :=
  (imageCokernel k b).coconePointUniqueUpToIso (shiftedAugmentationCokernel k j)

/-- Under the image identification the projection becomes the shifted augmentation. -/
@[reassoc (attr := simp)]
theorem imageArrowIso_fac : q ≫ (imageArrowIso k b).hom = (F).map (π j) :=
  Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
    (imageCokernel k b) (shiftedAugmentationCokernel k j) Limits.WalkingParallelPair.one

private theorem image_evaluate (x : (P j).shiftObj 1) :
    (ι).hom ((q).hom x) = (b₁).hom x := by
  simpa only [GradedModuleCat.hom_comp, LinearMap.comp_apply] using
    LinearMap.congr_fun (congrArg Hom.hom (Limits.image.fac b₁)) x

private theorem val_unop_op_smul {s : Q}
    (r : algebra k Q 2) (x : P s) :
    (op r • x).val.unop = x.val.unop * r := by
  rw [Submodule.coe_smul, smul_eq_mul, unop_mul, unop_op]

include a in
/-- The cover by the shifted middle projective admits no graded section. -/
private theorem factorThruImage_no_section [Nontrivial k]
    (s : Limits.image b₁ ⟶ (P j).shiftObj 1) (hs : s ≫ q = 𝟙 _) : False := by
  let y := (q).hom (vertexGenerator k 2 j)
  let firstScalar := op (arrowClass k 2 a)
  have hb : ((ι).hom y).val.unop = arrowClass k 2 b :=
    (congrArg (fun x : P l => x.val.unop) (image_evaluate k b _)).trans
      (val_unop_arrowMap_hom_vertexGenerator k 2 b)
  have ha : firstScalar • y = 0 := by
    apply (mono_iff_injective ι).1 inferInstance
    rw [map_smul, map_zero]
    apply Subtype.ext
    apply unop_injective
    rw [val_unop_op_smul, hb, arrowClass_mul_arrowClass, Submodule.coe_zero, unop_zero]
  have hs' : (q).hom (s.hom y) = y := by
    simpa only [GradedModuleCat.hom_comp, LinearMap.comp_apply, GradedModuleCat.hom_id,
      LinearMap.id_apply] using LinearMap.congr_fun (congrArg Hom.hom hs) y
  have hz : arrowClass k 2 b * (s.hom y).val.unop = arrowClass k 2 b :=
    (val_unop_arrowMap_hom_apply k 2 b _).symm.trans ((congrArg (fun x : P l => x.val.unop)
      ((image_evaluate k b _).symm.trans (congrArg (ι).hom hs'))).trans hb)
  have h := mul_arrowClass_eq_self_of_arrowClass_mul_eq_self k a b _ hz
  have hs₀ : firstScalar • s.hom y = 0 :=
    (s.hom.map_smul firstScalar y).symm.trans ((congrArg s.hom ha).trans (map_zero _))
  have hz' := congrArg (fun x : P j => x.val.unop) hs₀
  dsimp only at hz'
  rw [val_unop_op_smul, h, Submodule.coe_zero, unop_zero] at hz'
  exact arrowClass_ne_zero k 2 (Nat.lt_succ_self 1) a hz'

variable [HasExt.{w} (gradedRightModuleCat k Q 2)]

section ArrowClass

variable [Subsingleton ((s : Q) × (s ⟶ l))]

/-- An arrow that is the only one entering its target defines an extension of the target
vertex augmentation module by the shifted source vertex augmentation module. -/
def arrowExtClass : Ext.{w} (S l) ((S j).shiftObj 1) 1 :=
  (lastSequence_shortExact k 2 b).extClass.comp (Ext.mk₀ (imageArrowIso k b).hom) (add_zero 1)

/-- The arrow class is the pushforward of the target presentation along the image isomorphism. -/
theorem arrowExtClass_def :
    arrowExtClass k b = (lastSequence_shortExact k 2 b).extClass.comp
      (Ext.mk₀ (imageArrowIso k b).hom) (add_zero 1) :=
  (rfl)

end ArrowClass

variable [Subsingleton ((s : Q) × (s ⟶ j))]

/-- Transporting both ends of the shifted presentation replaces its quotient by
the image of the outgoing arrow and its kernel by the twice-shifted source module. -/
private theorem shifted_first :
    (Ext.mk₀ (imageArrowIso k b).hom).comp
      ((arrowExtClass k a).mapExactFunctor (F)) (zero_add 1) =
      extAddEquivOfIso (imageArrowIso k b).symm ((F).mapIso (imageArrowIso k a)) 1
        ((lastSequence_shortExact k 2 a).map_of_exact (F)).extClass := by
  simp only [arrowExtClass_def, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    Ext.mapExactFunctor_mk₀, extAddEquivOfIso_apply, Iso.symm_inv, Functor.mapIso_hom]

variable [Subsingleton ((s : Q) × (s ⟶ l))]

/-- Composing the outgoing arrow class with the shifted incoming arrow class gives
a nonzero class of Ext degree two. -/
theorem arrowExtClass_comp_mapExactFunctor_ne_zero [Nontrivial k] :
    (arrowExtClass k b).comp ((arrowExtClass k a).mapExactFunctor (F))
      (rfl : 1 + 1 = 2) ≠ 0 := by
  intro hz
  have hz' : (lastSequence_shortExact k 2 b).extClass.comp
      ((Ext.mk₀ (imageArrowIso k b).hom).comp
        ((arrowExtClass k a).mapExactFunctor (F)) (zero_add 1)) (rfl : 1 + 1 = 2) = 0 := by
    simpa only [arrowExtClass_def, Ext.comp_assoc_of_second_deg_zero] using hz
  have hi := (precomp_extClass_bijective (lastSequence_shortExact k 2 b)
    (((S i).shiftObj 1).shiftObj 1) 0).injective
  rw [shifted_first] at hz'
  have hm : ((lastSequence_shortExact k 2 a).map_of_exact (F)).extClass = 0 := by
    apply (extAddEquivOfIso (imageArrowIso k b).symm
      ((F).mapIso (imageArrowIso k a)) 1).map_eq_zero_iff.1
    exact hi (hz'.trans (map_zero _).symm)
  obtain ⟨s, hs⟩ :=
    ((lastSequence_shortExact k 2 a).map_of_exact (F)).extClass_eq_zero_iff_exists_section.mp hm
  -- A section of the shifted augmentation would also split the projection onto the arrow image.
  apply factorThruImage_no_section k a b ((imageArrowIso k b).hom ≫ s)
  rw [← cancel_mono (imageArrowIso k b).hom, Category.assoc, Category.assoc,
    imageArrowIso_fac, Category.id_comp]
  exact (congrArg ((imageArrowIso k b).hom ≫ ·) hs).trans (Category.comp_id _)

/-- Combining the internal shifts gives a nonzero degree-two extension from the target
vertex augmentation module to the source vertex augmentation module shifted by two. -/
theorem arrowExtClass_comp_mapExactFunctor_comp_mk₀_ne_zero [Nontrivial k] :
    let shiftIso := (shiftFunctorAddIso (G).opposite.piece 1 1).app (S i)
    ((arrowExtClass k b).comp ((arrowExtClass k a).mapExactFunctor (F))
      (rfl : 1 + 1 = 2)).comp (Ext.mk₀ shiftIso.hom) (add_zero 2) ≠ 0 := by
  let shiftIso := (shiftFunctorAddIso (G).opposite.piece 1 1).app (S i)
  let x := (arrowExtClass k b).comp ((arrowExtClass k a).mapExactFunctor (F))
    (rfl : 1 + 1 = 2)
  -- Name the unnormalized product before transporting its target.
  change x.comp (Ext.mk₀ shiftIso.hom) (add_zero 2) ≠ 0
  intro hz
  apply arrowExtClass_comp_mapExactFunctor_ne_zero k a b
  apply (extAddEquivOfIso (Iso.refl (S l)) shiftIso 2).map_eq_zero_iff.1
  exact (extAddEquivOfIso_apply (Iso.refl (S l)) shiftIso 2 x).trans
    ((Ext.mk₀_id_comp _).trans hz)

end TauCeti.PathAlgebra.Truncation.Two
