/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.Algebra.Homology.Ext.Map.Injective
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Two.Projection

/-!
# Nonzero shifted Yoneda products modulo the square of the arrow ideal

Let `a : i ⟶ j` and `b : j ⟶ l` be consecutive arrows. Modulo the square of the
arrow ideal, the image of each arrow is the vertex augmentation module at its
source shifted by one. Projecting the full target augmentation kernel onto
this image defines the extension class of the arrow, even at a branching vertex.
Composing the class of `b` with the shifted class of `a` gives a nonzero class
of bidegree `(2, 2)` over a nontrivial coefficient ring.

This is the bound analogue of the free-path calculation
`TauCeti.PathAlgebra.gradedRightArrowExtClass_comp_mapExactFunctor_eq_zero`.
Over a nontrivial ring the arrow image cannot be a retract of the target projective,
so each arrow class is nonzero. The arrow projection splits, so dimension
shifting via `TauCeti.precomp_extClass_bijective` gives injectivity of composition
with an arrow class in positive Ext degrees. For Yoneda multiplication see
C. Weibel, *An Introduction to Homological Algebra*, Section 3.4.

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
local notation "S" => rightVertexAugmentationModule k 2
local notation "π" => rightVertexAugmentation k 2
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
def arrowImageIso : Limits.image b₁ ≅ (S j).shiftObj 1 :=
  (imageCokernel k b).coconePointUniqueUpToIso (shiftedAugmentationCokernel k j)

/-- Under the image identification the projection becomes the shifted augmentation. -/
@[reassoc (attr := simp)]
theorem factorThruImage_comp_arrowImageIso_hom : q ≫ (arrowImageIso k b).hom = (F).map (π j) := by
  simpa only [arrowImageIso, Limits.CokernelCofork.ofπ, Limits.Cofork.ofπ_ι_app] using
    Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
      (imageCokernel k b) (shiftedAugmentationCokernel k j) Limits.WalkingParallelPair.one

private theorem unop_val_op_smul {s : Q}
    (r : algebra k Q 2) (x : P s) :
    (op r • x).val.unop = x.val.unop * r := by
  rw [Submodule.coe_smul, smul_eq_mul, unop_mul, unop_op]

/-- The arrow image cannot split off its target projective. Any retraction would
send the arrow generator to itself, yet every arrow annihilates the image. -/
private theorem image_ι_no_retraction [Nontrivial k] (r : P l ⟶ Limits.image b₁)
    (hr : ι ≫ r = 𝟙 _) : False := by
  have hb : (b₁).hom (vertexGenerator k 2 j) =
      op (arrowClass k 2 b) • vertexGenerator k 2 l := by
    apply Subtype.ext
    apply unop_injective
    rw [unop_val_arrowMap_hom_vertexGenerator, unop_val_op_smul, unop_val_vertexGenerator,
      vertexClass_mul_arrowClass]
  have hf : b₁ ≫ r = q := by
    refine (congrArg (· ≫ r) (Limits.image.fac b₁).symm).trans ?_
    rw [Category.assoc, hr, Category.comp_id]
  have hr' : r.hom ((b₁).hom (vertexGenerator k 2 j)) = (q).hom (vertexGenerator k 2 j) := by
    simpa only [GradedModuleCat.hom_comp, LinearMap.comp_apply] using
      LinearMap.congr_fun (congrArg Hom.hom hf) (vertexGenerator k 2 j)
  obtain ⟨x, hx⟩ := (epi_iff_surjective q).mp inferInstance (r.hom (vertexGenerator k 2 l))
  rw [hb, map_smul, ← hx] at hr'
  have hz := congrArg (fun y => ((ι).hom y).val.unop) hr'
  simp only [map_smul] at hz
  rw [unop_val_op_smul k (s := l) (arrowClass k 2 b) ((ι).hom ((q).hom x)),
    unop_val_image_ι_factorThruImage_vertexGenerator k b,
    unop_val_image_ι_factorThruImage_apply k b x] at hz
  apply arrowClass_ne_zero k 2 (Nat.lt_succ_self 1) b
  simpa only [smul_mul_assoc, arrowClass_mul_arrowClass, smul_zero] using hz.symm

variable [HasExt.{w} (gradedRightModuleCat k Q 2)]

/-- The extension from the target augmentation module to the shifted source module
obtained by projecting the full augmentation kernel onto the chosen arrow summand. -/
def arrowExtClass : Ext.{w} (S l) ((S j).shiftObj 1) 1 :=
  (shortExact_vertexAugmentationSequence k 2 l).extClass.comp
    (Ext.mk₀ (arrowImageπ k b ≫ (arrowImageIso k b).hom)) (add_zero 1)

/-- The arrow class is the pushforward of the target presentation along the arrow projection
followed by the identification of the arrow image with the shifted source module. -/
theorem arrowExtClass_def :
    arrowExtClass k b = (shortExact_vertexAugmentationSequence k 2 l).extClass.comp
      (Ext.mk₀ (arrowImageπ k b ≫ (arrowImageIso k b).hom)) (add_zero 1) :=
  (rfl)

/-- Every arrow defines a nonzero extension over a nontrivial coefficient ring. -/
theorem arrowExtClass_ne_zero [Nontrivial k] : arrowExtClass k b ≠ 0 := by
  intro hz
  rw [arrowExtClass_def,
    (shortExact_vertexAugmentationSequence k 2 l).extClass_comp_mk₀_eq_zero_iff] at hz
  obtain ⟨r, hr⟩ := hz
  dsimp only [vertexAugmentationSequence] at hr
  -- Extending the projection over the projective would split the arrow inclusion.
  apply image_ι_no_retraction k b (r ≫ (arrowImageIso k b).inv)
  rw [← arrowImageι_kernelι k 2 b, Category.assoc, ← Category.assoc (kernelι _), hr,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, arrowImageι_π]

/-- Precomposition with an arrow class is injective on positive-degree Ext groups.
The full augmentation sequence gives dimension shifting, and the inclusion of the
arrow summand gives a left inverse to pullback along the projection. -/
theorem precomp_arrowExtClass_injective (Y : gradedRightModuleCat k Q 2) (n : ℕ) :
    Function.Injective ((arrowExtClass k b).precomp Y (show 1 + (n + 1) = n + 2 by lia)) := by
  intro x y h
  have he : (Ext.mk₀ (arrowImageπ k b ≫ (arrowImageIso k b).hom)).comp x (zero_add _) =
      (Ext.mk₀ (arrowImageπ k b ≫ (arrowImageIso k b).hom)).comp y (zero_add _) := by
    apply (precomp_extClass_bijective (shortExact_vertexAugmentationSequence k 2 l) Y n).1
    simpa only [Ext.precomp, Ext.bilinearComp_apply_apply, arrowExtClass_def,
      Ext.comp_assoc_of_second_deg_zero] using h
  let s := (arrowImageIso k b).inv ≫ arrowImageι k 2 b
  have hs : s ≫ (arrowImageπ k b ≫ (arrowImageIso k b).hom) = 𝟙 _ := by
    simp only [s, Category.assoc, arrowImageι_π_assoc, Iso.inv_hom_id]
  simpa only [Ext.mk₀_comp_mk₀_assoc, hs, Ext.mk₀_id_comp] using
    congrArg (fun z => (Ext.mk₀ s).comp z (zero_add (n + 1))) he

/-- Composing the outgoing arrow class with the shifted incoming arrow class gives
a nonzero class of Ext degree two. -/
theorem arrowExtClass_comp_mapExactFunctor_ne_zero [Nontrivial k] :
    (arrowExtClass k b).comp ((arrowExtClass k a).mapExactFunctor (F))
      (rfl : 1 + 1 = 2) ≠ 0 := by
  intro hz
  apply arrowExtClass_ne_zero k a
  apply (F).mapExt_one_injective_of_map_surjective (S j) ((S i).shiftObj 1)
    (fun _ => (F).map_surjective) (F).map_injective
  rw [map_zero, Functor.mapExtAddHom_apply]
  apply precomp_arrowExtClass_injective k b (((S i).shiftObj 1).shiftObj 1) 0
  rw [map_zero]
  simpa only [Ext.precomp, Ext.bilinearComp_apply_apply] using hz

/-- Combining the internal shifts gives a nonzero degree-two extension from the target
vertex augmentation module to the source vertex augmentation module shifted by two. -/
theorem arrowExtClass_comp_mapExactFunctor_comp_mk₀_ne_zero [Nontrivial k] :
    let shiftIso := (shiftFunctorAddIso (G).opposite.piece 1 1).app (S i)
    ((arrowExtClass k b).comp ((arrowExtClass k a).mapExactFunctor (F))
      (rfl : 1 + 1 = 2)).comp (Ext.mk₀ shiftIso.hom) (add_zero 2) ≠ 0 := by
  intro shiftIso hz
  apply arrowExtClass_comp_mapExactFunctor_ne_zero k a b
  apply (extAddEquivOfIso (Iso.refl (S l)) shiftIso 2).map_eq_zero_iff.1
  simpa only [extAddEquivOfIso_apply, Iso.refl_inv, Ext.mk₀_id_comp] using hz

end TauCeti.PathAlgebra.Truncation.Two
