/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Product
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Augmentation
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual
public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Bottom

/-!
# Diagonal right Ext in syzygy coordinates

For a right Koszul algebra with semisimple degree-zero ring `S`, the diagonal Ext group
in degree `n` is the right `S`-linear dual of the degree-`n` component of the canonical
`n`th syzygy. To evaluate the `k`-bilinear product `ψ φ`, lift the representative of `φ`
through the presentations and apply `ψ` to the resulting generator. This works in degree zero too.

Adapted from an earlier unpublished formalization by The Tau Ceti contributors.
For the comparison with the quadratic dual, see Beilinson, Ginzburg and Soergel,
*Koszul duality patterns in representation theory*, Theorem 2.10.1. Here we use
right modules and compute the product before identifying the quadratic dual.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open CategoryTheory CategoryTheory.Abelian GradedModuleCat
open scoped DegreeZeroRight

universe w u v

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]
    (h : G.IsRightKoszul) [IsSemisimpleRing (G.piece 0)]

local notation "S₀" => G.piece 0
local notation "H" => G.rightAugmentationModule
local notation "T" => tower G h

/-- The right dual of the generating component of the `n`th syzygy. -/
abbrev generatorDual (n : ℕ) := BimoduleRightDual S₀ ((T n).generators G)

local notation "D" => generatorDual G h

/-- Extend a functional by zero on the higher components of the syzygy and express
its values in the shifted augmentation module. -/
def representativeEquiv (n : ℕ) : D n ≃ₗ[k] ((T n).obj ⟶ (H).shiftObj n) := by
  let hn := h.piece_eq_bot_of_neg
  have hN : ∀ i < (n : ℤ), (T n).obj.grading.piece i = ⊥ :=
    fun _ => (T n).generated.piece_eq_bot_of_lt G.opposite.piece
      (G.opposite_piece_eq_bot_of_neg hn)
  -- Shifting changes only the grading, so the same head coordinates work in every weight.
  let e : S₀ ≃ₗ[S₀ᵐᵒᵖ] (H).shiftObj n := G.rightHeadCoordinateRight hn
  let a : D n ≃+ ((T n).generators G →ₗ[S₀ᵐᵒᵖ] (H).shiftObj n) :=
    LinearEquiv.arrowCongrAddEquiv (.refl ..) e
  exact (a.toLinearEquiv (fun c φ => LinearMap.ext fun w =>
    (G.rightHeadCoordinate hn).map_smul c (φ w))).trans
      (homEquivOfConcentrated G hn hN
        (G.rightAugmentationModule_shiftObj_piece_eq_bot hn n)).symm

/-- The inverse reads a representative at each homogeneous generator. -/
@[simp] theorem representativeEquiv_symm_apply (n : ℕ) (f : (T n).obj ⟶ (H).shiftObj n)
    (w : (T n).generators G) :
    (representativeEquiv G h n).symm f w =
      (G.rightHeadCoordinate h.piece_eq_bot_of_neg).symm (f.hom w.val) := by
  rw [representativeEquiv, LinearEquiv.symm_trans_apply]
  exact congrArg (G.rightHeadCoordinate h.piece_eq_bot_of_neg).symm
    (homEquivOfConcentrated_apply G _ _ _ f w)

/-- The representative reads only the component in the generating degree. -/
theorem representativeEquiv_apply (n : ℕ) (φ : D n) (x : (T n).obj) :
    (representativeEquiv G h n φ).hom x =
      G.rightHeadCoordinate h.piece_eq_bot_of_neg
        (φ (homogeneousProj (T n).obj.grading.piece (n : ℤ) x)) := by
  rw [representativeEquiv, LinearEquiv.trans_apply, homEquivOfConcentrated_symm_apply]
  rfl

/-- On a generator the representative returns the given coefficient in the head. -/
@[simp] theorem representativeEquiv_apply_val (n : ℕ) (φ : D n) (w : (T n).generators G) :
    (representativeEquiv G h n φ).hom w.val =
      G.rightHeadCoordinate h.piece_eq_bot_of_neg (φ w) := by
  have hw := (mem_rightPiece G (T n).obj n w.val).mp w.prop
  rw [representativeEquiv_apply, homogeneousProj_apply_of_mem _ hw]
  rfl

variable (p q : ℕ)

/-- Lift the representative of `φ` through `q` presentations and restrict to generators. -/
def liftGenerators (φ : D p) : (T (p + q)).generators G →ₗ[S₀ᵐᵒᵖ] (T q).generators G :=
  rightPieceMap G (p + q : ℕ) q p (by omega)
    (liftRepresentative G h p (representativeEquiv G h p φ) q)

/-- Restrict the lifted representative to the generating component of its source. -/
theorem liftGenerators_eq_rightPieceMap (φ : D p) :
    liftGenerators G h p q φ = rightPieceMap G (p + q : ℕ) q p (by omega)
      (liftRepresentative G h p (representativeEquiv G h p φ) q) := (rfl)

/-- On underlying vectors the generator map is the iterated lift. -/
@[simp] theorem liftGenerators_val (φ : D p) (w : (T (p + q)).generators G) :
    (liftGenerators G h p q φ w).val =
      (liftRepresentative G h p (representativeEquiv G h p φ) q).hom w.val := by
  rw [liftGenerators, rightPieceMap_val]

/-- At stage zero the lifted map evaluates the functional in head coordinates. -/
@[simp] theorem liftGenerators_zero (p : ℕ) (φ : generatorDual G h p) :
    liftGenerators G h p 0 φ =
      (gradeZeroEquivHeadPiece G h.piece_eq_bot_of_neg).toLinearMap.comp φ := by
  refine LinearMap.ext fun w => Subtype.ext ?_
  have hv := liftGenerators_val G h p 0 φ w
  rw [liftRepresentative_zero] at hv
  -- At stage zero the generator space is the degree-zero piece of the head.
  exact (hv.trans (representativeEquiv_apply_val G h p φ w)).trans
    (gradeZeroEquivHeadPiece_val G h.piece_eq_bot_of_neg (φ w)).symm

local notation "F" => shiftFunctor (𝒜 := G.opposite.piece) (p : ℤ)

section

variable [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]

/-- Right-linear functionals on the generators represent diagonal self-extensions. -/
def dualEquivExt (n : ℕ) : D n ≃ₗ[k] Ext.{w} H ((H).shiftObj n) n :=
  (representativeEquiv G h n).trans (diagonalEquiv G h n)

/-- The class of a functional is the iterated boundary of its graded representative. -/
@[simp] theorem dualEquivExt_apply (n : ℕ) (φ : D n) :
    dualEquivExt G h n φ = (T n).chain.boundary (representativeEquiv G h n φ) := by
  rw [dualEquivExt, LinearEquiv.trans_apply, diagonalEquiv_apply]

/-- Recover the functional of an extension by reading its unique diagonal representative. -/
theorem dualEquivExt_symm_apply (n : ℕ) (e : Ext.{w} H ((H).shiftObj n) n)
    (w : (T n).generators G) :
    (dualEquivExt G h n).symm e w = (G.rightHeadCoordinate h.piece_eq_bot_of_neg).symm
      (((diagonalEquiv G h n).symm e).hom w.val) := by
  rw [dualEquivExt, LinearEquiv.symm_trans_apply, representativeEquiv_symm_apply]

private theorem dualEquivExt_comp_liftGenerators (ψ : D q) (φ : D p) :
    dualEquivExt G h (p + q) (ψ.comp (liftGenerators G h p q φ)) =
      ((dualEquivExt G h p φ).comp ((dualEquivExt G h q ψ).mapExactFunctor F) rfl).comp
        (Ext.mk₀ (totalShift G p q).hom) (add_zero _) := by
  simp only [dualEquivExt, LinearEquiv.trans_apply, diagonalEquiv_comp_shift]
  apply congrArg (diagonalEquiv G h (p + q))
  apply (representativeEquiv G h (p + q)).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply LinearMap.ext
  intro w
  rw [LinearMap.comp_apply, representativeEquiv_symm_apply]
  simp only [GradedModuleCat.hom_comp, LinearMap.comp_apply, hom_shiftFunctor_map]
  rw [← liftGenerators_val, representativeEquiv_apply_val, totalShift_apply G p q,
    LinearEquiv.symm_apply_apply]

end

/-- The `k`-bilinear product of functionals in composition order, with the right factor
acting first. -/
def functionalProduct : D q →ₗ[k] D p →ₗ[k] D (p + q) := by
  -- Linearity in the lifted argument follows from linearity of Yoneda composition.
  let := HasExt.standard (GradedModuleCat.{u} G.opposite.piece)
  refine LinearMap.mk₂ k (fun ψ φ => ψ.comp (liftGenerators G h p q φ))
    (fun _ _ _ => LinearMap.add_comp _ _ _) (fun _ _ _ => LinearMap.smul_comp _ _ _) ?_ ?_
  · intro ψ φ φ'
    apply (dualEquivExt G h (p + q)).injective
    simp only [map_add, dualEquivExt_comp_liftGenerators, Ext.add_comp]
  · intro c ψ φ
    apply (dualEquivExt G h (p + q)).injective
    simp only [map_smul, dualEquivExt_comp_liftGenerators, Ext.smul_comp]

/-- The coefficient of the product is the second evaluation on the lifted generator. -/
@[simp] theorem functionalProduct_apply (ψ : D q) (φ : D p) (w : (T (p + q)).generators G) :
    functionalProduct G h p q ψ φ w = ψ (liftGenerators G h p q φ w) := by
  rw [functionalProduct, LinearMap.mk₂_apply, LinearMap.comp_apply]

variable [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]

/-- The product on functionals computes shifted Yoneda composition, with the two
shifts combined into the single shift by the total degree. -/
theorem functionalProduct_yoneda (ψ : D q) (φ : D p) :
    dualEquivExt G h (p + q) (functionalProduct G h p q ψ φ) =
      ((dualEquivExt G h p φ).comp ((dualEquivExt G h q ψ).mapExactFunctor F) rfl).comp
        (Ext.mk₀ (totalShift G p q).hom) (add_zero _) := by
  rw [functionalProduct, LinearMap.mk₂_apply, dualEquivExt_comp_liftGenerators]

end TauCeti.InternalGrading.RightInduced
