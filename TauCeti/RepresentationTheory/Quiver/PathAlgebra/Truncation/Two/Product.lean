/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Head
public import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Two.Projective

/-!
# Nonzero shifted Yoneda products in square-zero path algebras

Let `a : i ⟶ j` and `b : j ⟶ l` be consecutive arrows. Assume no arrow enters `i` and
the indicated arrows are the only arrows into `j` and `l`. Over the square-zero
truncation the arrows give extensions from the head at `l` to the shifted head
at `j` and from the head at `j` to the shifted head at `i`. Composing the class
of `b` with the shifted class of `a` gives a nonzero class of bidegree `(2, 2)`
over a nontrivial coefficient ring.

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

variable (Q) in
/-- The category of graded right modules over the square-zero truncation. -/
abbrev rightModuleCat := GradedModuleCat.{max u v uk} (G).opposite.piece

local notation "P" => rightProjective k 2
local notation "S" => rightHead k 2
local notation "π" => rightHeadπ k 2
local notation "a₁" => arrowMap k 2 a
local notation "b₁" => arrowMap k 2 b
local notation "q" => Limits.factorThruImage (arrowMap k 2 b)
local notation "ι" => Limits.image.ι (arrowMap k 2 b)
local notation "F" => GradedModuleCat.shiftFunctor
  (𝒜 := InternalGrading.piece (InternalGrading.opposite G)) 1
local notation "sourceIso" => rightHeadIsoOfIsEmpty k 2 i
local notation "a₀" =>
  CategoryTheory.Functor.map (F) (CategoryTheory.Iso.inv (sourceIso)) ≫ a₁

section TargetHead

variable [Subsingleton ((s : Q) × (s ⟶ l))]

/-- The kernel of the head projection at the target of an arrow is the image of
that arrow if it is the target's only incoming arrow. -/
theorem exact_image_ι_rightHeadπ : Function.Exact (ι).hom (π l).hom := by
  have h := exact_arrowMap_rightHeadπ k 2 b
  rw [← Limits.image.fac b₁, GradedModuleCat.hom_comp] at h
  exact ((GradedModuleCat.epi_iff_surjective q).mp inferInstance).comp_exact_iff_exact.mp h

/-- The target projective presents its head with kernel the incoming arrow image. -/
abbrev lastSequence : ShortComplex (rightModuleCat k Q) :=
  ShortComplex.mk ι (π l)
    (GradedModuleCat.hom_ext (exact_image_ι_rightHeadπ k b).linearMap_comp_eq_zero)

/-- The short exact presentation of the target head. -/
theorem lastSequence_shortExact : (lastSequence k b).ShortExact where
  exact := GradedModuleCat.exact_iff.2 (exact_image_ι_rightHeadπ k b)
  mono_f := inferInstanceAs (Mono ι)
  epi_g := inferInstanceAs (Epi (π l))

end TargetHead

section ArrowImage

variable [Subsingleton ((s : Q) × (s ⟶ j))]

/-- The shifted incoming arrow map is exact with the projection onto the outgoing arrow image. -/
theorem exact_arrowMap_factorThruImage :
    Function.Exact ((F).map (a₁)).hom (q).hom := by
  have hi := (GradedModuleCat.mono_iff_injective ι).mp inferInstance
  have h := exact_arrowMap_arrowMap k a b
  rw [← Limits.image.fac b₁, GradedModuleCat.hom_comp] at h
  exact hi.comp_exact_iff_exact.mp h

private abbrev projectiveImageSequence : ShortComplex (rightModuleCat k Q) :=
  ShortComplex.mk ((F).map (a₁)) q
    (GradedModuleCat.hom_ext (exact_arrowMap_factorThruImage k a b).linearMap_comp_eq_zero)

private abbrev projectiveHeadSequence : ShortComplex (rightModuleCat k Q) :=
  ShortComplex.mk a₁ (π j)
    (GradedModuleCat.hom_ext (exact_arrowMap_rightHeadπ k 2 a).linearMap_comp_eq_zero)

private def imageCokernel :
    Limits.IsColimit (Limits.CokernelCofork.ofπ q (projectiveImageSequence k a b).zero) := by
  letI : Epi (projectiveImageSequence k a b).g := inferInstanceAs (Epi q)
  exact (GradedModuleCat.exact_iff.2 (exact_arrowMap_factorThruImage k a b) :
    (projectiveImageSequence k a b).Exact).gIsCokernel

private def shiftedHeadCokernel :
    Limits.IsColimit (Limits.CokernelCofork.ofπ ((F).map (π j))
      ((projectiveHeadSequence k a).map (F)).zero) := by
  letI : Epi ((projectiveHeadSequence k a).map (F)).g :=
    inferInstanceAs (Epi ((F).map (π j)))
  have h : (projectiveHeadSequence k a).Exact :=
    GradedModuleCat.exact_iff.2 (exact_arrowMap_rightHeadπ k 2 a)
  exact (h.map (F)).gIsCokernel

/-- The outgoing arrow image is the middle head shifted by one. -/
def imageArrowIso : Limits.image b₁ ≅ (S j).shiftObj 1 :=
  (imageCokernel k a b).coconePointUniqueUpToIso (shiftedHeadCokernel k a)

/-- The arrow image comparison carries the image projection to the shifted head projection. -/
@[reassoc (attr := simp)]
theorem imageArrowIso_fac : q ≫ (imageArrowIso k a b).hom = (F).map (π j) :=
  Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
    (imageCokernel k a b) (shiftedHeadCokernel k a) Limits.WalkingParallelPair.one

end ArrowImage

section SourceHead

variable [IsEmpty ((s : Q) × (s ⟶ i))] [Subsingleton ((s : Q) × (s ⟶ j))]

/-- The arrow from the shifted source head generates the kernel of the middle projection. -/
theorem exact_rightHeadIsoOfIsEmpty_inv_arrowMap_rightHeadπ :
    Function.Exact (a₀).hom (π j).hom := by
  rw [GradedModuleCat.hom_comp]
  have h := (GradedModuleCat.epi_iff_surjective ((F).map (sourceIso).inv)).mp inferInstance
  exact h.comp_exact_iff_exact.mpr (exact_arrowMap_rightHeadπ k 2 a)

/-- The arrow from the shifted source head presents the head at the middle vertex. -/
abbrev firstSequence : ShortComplex (rightModuleCat k Q) :=
  ShortComplex.mk (a₀) (π j)
    (GradedModuleCat.hom_ext
      (exact_rightHeadIsoOfIsEmpty_inv_arrowMap_rightHeadπ k a).linearMap_comp_eq_zero)

/-- The incoming arrow gives a short exact presentation by the shifted head at its source. -/
theorem firstSequence_shortExact : (firstSequence k a).ShortExact where
  exact := GradedModuleCat.exact_iff.2 (exact_rightHeadIsoOfIsEmpty_inv_arrowMap_rightHeadπ k a)
  mono_f := inferInstanceAs (Mono (a₀))
  epi_g := inferInstanceAs (Epi (π j))

/-- The arrow from the twice-shifted source head is exact with the projection onto
the outgoing arrow image. -/
theorem exact_rightHeadIsoOfIsEmpty_inv_arrowMap_factorThruImage :
    Function.Exact ((F).map (a₀)).hom (q).hom := by
  rw [Functor.map_comp, GradedModuleCat.hom_comp]
  have h :=
    (GradedModuleCat.epi_iff_surjective ((F).map ((F).map (sourceIso).inv))).mp inferInstance
  exact h.comp_exact_iff_exact.mpr (exact_arrowMap_factorThruImage k a b)

/-- The shifted source head embeds as the kernel of the projection onto the outgoing arrow image. -/
abbrev arrowSequence : ShortComplex (rightModuleCat k Q) :=
  ShortComplex.mk ((F).map (a₀)) q
    (GradedModuleCat.hom_ext
      (exact_rightHeadIsoOfIsEmpty_inv_arrowMap_factorThruImage k a b).linearMap_comp_eq_zero)

/-- The short exact sequence presenting the outgoing arrow image. -/
theorem arrowSequence_shortExact : (arrowSequence k a b).ShortExact where
  exact := GradedModuleCat.exact_iff.2
    (exact_rightHeadIsoOfIsEmpty_inv_arrowMap_factorThruImage k a b)
  mono_f := inferInstanceAs (Mono ((F).map (a₀)))
  epi_g := inferInstanceAs (Epi q)

end SourceHead

private theorem image_evaluate (x : (P j).shiftObj 1) :
    (ι).hom ((q).hom x) = (b₁).hom x :=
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
  have hs' : (q).hom (s.hom y) = y :=
    LinearMap.congr_fun (congrArg Hom.hom hs) y
  have hz : arrowClass k 2 b * (s.hom y).val.unop = arrowClass k 2 b :=
    (val_unop_arrowMap_hom_apply k 2 b _).symm.trans ((congrArg (fun x : P l => x.val.unop)
      ((image_evaluate k b _).symm.trans (congrArg (ι).hom hs'))).trans hb)
  have h := mul_arrowClass_eq_self_of_arrowClass_mul_eq_self k a b _ hz
  have hs₀ : firstScalar • s.hom y = 0 :=
    (s.hom.map_smul firstScalar y).symm.trans ((congrArg s.hom ha).trans (map_zero _))
  have hz' := congrArg (fun x : P j => x.val.unop) hs₀
  dsimp only at hz'
  rw [val_unop_op_smul, h, Submodule.coe_zero, unop_zero] at hz'
  exact arrowClass_ne_zero k a hz'

variable [HasExt.{w} (rightModuleCat k Q)]

section FirstClass

variable [IsEmpty ((s : Q) × (s ⟶ i))] [Subsingleton ((s : Q) × (s ⟶ j))]

/-- The incoming arrow gives an extension of the middle head by the shifted source head. -/
def firstArrowExtClass : Ext.{w} (S j) ((S i).shiftObj 1) 1 :=
  (firstSequence_shortExact k a).extClass

/-- The incoming arrow class comes from the short exact presentation of the middle head. -/
theorem firstArrowExtClass_def :
    firstArrowExtClass k a = (firstSequence_shortExact k a).extClass :=
  (rfl)

end FirstClass

section LastClass

variable [Subsingleton ((s : Q) × (s ⟶ j))] [Subsingleton ((s : Q) × (s ⟶ l))]

/-- The outgoing arrow gives an extension of the target head by the shifted middle head. -/
def lastArrowExtClass : Ext.{w} (S l) ((S j).shiftObj 1) 1 :=
  (lastSequence_shortExact k b).extClass.comp (Ext.mk₀ (imageArrowIso k a b).hom) (add_zero 1)

/-- The outgoing arrow class transports the extension of the target head along the
cokernel identification of its kernel with the shifted middle head. -/
theorem lastArrowExtClass_def :
    lastArrowExtClass k a b =
      (lastSequence_shortExact k b).extClass.comp
        (Ext.mk₀ (imageArrowIso k a b).hom) (add_zero 1) :=
  (rfl)

end LastClass

section YonedaProduct

variable [IsEmpty ((s : Q) × (s ⟶ i))] [Subsingleton ((s : Q) × (s ⟶ j))]

local notation "U" => ShortComplex.map (firstSequence k a) (F)
local notation "D" => arrowSequence k a b

private theorem shifted_first :
    (Ext.mk₀ (imageArrowIso k a b).hom).comp
      ((firstArrowExtClass k a).mapExactFunctor (F)) (zero_add 1) =
      (arrowSequence_shortExact k a b).extClass := by
  let f : D ⟶ U := ⟨𝟙 _, 𝟙 _, (imageArrowIso k a b).hom,
    (Category.id_comp _).trans (Category.comp_id _).symm,
    (Category.id_comp _).trans (imageArrowIso_fac k a b).symm⟩
  have h := (arrowSequence_shortExact k a b).extClass_naturality
    ((firstSequence_shortExact k a).map_of_exact (F)) f
  rw [firstArrowExtClass_def, Ext.mapExactFunctor_extClass]
  -- The third component of this map of sequences is the cokernel comparison.
  change (Ext.mk₀ f.τ₃).comp _ (zero_add 1) = (arrowSequence_shortExact k a b).extClass
  exact h.symm.trans (Ext.comp_mk₀_id _)

variable [Subsingleton ((s : Q) × (s ⟶ l))]

/-- Composing the outgoing arrow class with the shifted incoming arrow class gives
a nonzero class of Ext degree two. -/
theorem lastArrowExtClass_comp_mapExactFunctor_ne_zero [Nontrivial k] :
    (lastArrowExtClass k a b).comp ((firstArrowExtClass k a).mapExactFunctor (F))
      (rfl : 1 + 1 = 2) ≠ 0 := by
  intro hz
  have he := (congrArg (fun x => Ext.comp x ((firstArrowExtClass k a).mapExactFunctor (F))
    (rfl : 1 + 1 = 2)) (lastArrowExtClass_def k a b)).symm.trans hz
  have hcomp := Ext.comp_assoc_of_second_deg_zero (lastSequence_shortExact k b).extClass
    (Ext.mk₀ (imageArrowIso k a b).hom) ((firstArrowExtClass k a).mapExactFunctor (F))
    (rfl : 1 + 1 = 2)
  have hz' := (congrArg (fun x => (lastSequence_shortExact k b).extClass.comp x
    (rfl : 1 + 1 = 2)) (shifted_first k a b)).symm.trans (hcomp.symm.trans he)
  have hi := (precomp_extClass_bijective (lastSequence_shortExact k b) (D).X₁ 0).injective
  have hm : (arrowSequence_shortExact k a b).extClass = 0 := hi (hz'.trans (map_zero _).symm)
  obtain ⟨s, hs⟩ := (arrowSequence_shortExact k a b).extClass_eq_zero_iff_exists_section.mp hm
  exact factorThruImage_no_section k a b s hs

/-- Combining the internal shifts gives a nonzero extension from the target head
to the source head shifted by two, in Ext degree two. -/
theorem lastArrowExtClass_comp_mapExactFunctor_comp_mk₀_ne_zero [Nontrivial k] :
    let shiftIso := (shiftFunctorAddIso (G).opposite.piece 1 1).app (S i)
    ((lastArrowExtClass k a b).comp ((firstArrowExtClass k a).mapExactFunctor (F))
      (rfl : 1 + 1 = 2)).comp (Ext.mk₀ shiftIso.hom) (add_zero 2) ≠ 0 := by
  let shiftIso := (shiftFunctorAddIso (G).opposite.piece 1 1).app (S i)
  let x := (lastArrowExtClass k a b).comp ((firstArrowExtClass k a).mapExactFunctor (F))
    (rfl : 1 + 1 = 2)
  -- Name the unnormalized product before transporting its target.
  change x.comp (Ext.mk₀ shiftIso.hom) (add_zero 2) ≠ 0
  intro hz
  apply lastArrowExtClass_comp_mapExactFunctor_ne_zero k a b
  apply (extAddEquivOfIso (Iso.refl (S l)) shiftIso 2).map_eq_zero_iff.1
  exact (extAddEquivOfIso_apply (Iso.refl (S l)) shiftIso 2 x).trans
    ((Ext.mk₀_id_comp _).trans hz)

end YonedaProduct

end TauCeti.PathAlgebra.Truncation.Two
