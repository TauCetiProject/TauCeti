/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.LinearResolution.Relations
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Basic
public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Cover
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.Algebra.Category.GradedModuleCat.Concentrated

/-!
# Canonical right Koszul syzygies and their diagonal Ext groups

At each stage we take the kernel of the cover induced from the generating weight.
Over a semisimple degree-zero ring the terms are projective. This gives a canonical
choice of syzygies, independent of the resolution witnessing Koszulity. Maps from
these syzygies to the shifted augmentation module represent diagonal Ext classes
uniquely, including in degree zero.

Adapted from an earlier unpublished formalization by The Tau Ceti contributors.
For the role of the linear resolution in the comparison with the quadratic dual, see
Beilinson, Ginzburg and Soergel, *Koszul duality patterns in representation theory*,
Theorem 2.10.1. We work with right modules.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open CategoryTheory CategoryTheory.Abelian GradedModuleCat
open scoped DegreeZeroRight

universe w u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

local notation "C" => GradedModuleCat G.opposite.piece
local notation "H" => G.rightAugmentationModule

/-- The first `n` projective presentations and the generating weight of the last syzygy. -/
structure Stage (n : ℕ) where
  /-- The last syzygy, with the augmentation module itself in degree zero. -/
  obj : GradedModuleCat.{u} G.opposite.piece
  /-- The successive presentations starting from the augmentation module. -/
  chain : ProjectivePresentationChain C n H obj
  /-- The syzygy is generated in degree `n`. -/
  generated : obj.grading.IsGeneratedInDegree Aᵐᵒᵖ n

variable (h : G.IsRightKoszul)

namespace Stage

variable {n : ℕ} (T : Stage G n)

/-- The component generating the `n`th syzygy, as a right module over degree zero. -/
abbrev generators := rightPiece G T.obj n

/-- Induce from the generating weight of the syzygy. -/
abbrev induced := term G (T.generators G) n

/-- The evaluation map onto the syzygy. -/
abbrev cover := RightInduced.cover G T.obj n

instance cover_epi : Epi (T.cover G) := epi_cover G _ _ T.generated

/-- The induced presentation at every stage is short exact by generation in degree `n`. -/
theorem shortExact : (presentation G T.obj n).ShortExact :=
  shortExact_kernelι (T.cover G) ((GradedModuleCat.epi_iff_surjective _).1 inferInstance)

instance projective_induced [IsSemisimpleRing (G.piece 0)] : Projective (T.induced G) := by
  let := Module.projective_of_isSemisimpleRing (R := (G.piece 0)ᵐᵒᵖ) (M := T.generators G)
  exact projective_term G _ _

-- The kernel must reduce definitionally so maps of presentations act on the next stage.
/-- Extend a stage by the kernel of its induced presentation. -/
@[expose] def next [hp : Projective (T.induced G)] : Stage G (n + 1) where
  obj := kernelObj (T.cover G)
  chain := T.chain.snoc (T.shortExact G) hp
  generated := by
    obtain ⟨r, hr⟩ := h.exists_isLinear
    exact hr.isGeneratedInDegree_succ_kernelObj T.chain (isGeneratedInDegree_term G _ _)
      (T.cover G) (cover_injOn G _ _)

theorem next_obj [Projective (T.induced G)] :
    (T.next G h).obj = kernelObj (T.cover G) := (rfl)

theorem next_chain [hp : Projective (T.induced G)] :
    (T.next G h).chain = T.chain.snoc (T.shortExact G) hp := (rfl)

end Stage

variable [IsSemisimpleRing (G.piece 0)]

/-- Starting with the right augmentation module, form each successive syzygy as the
kernel of the cover induced from the current generating degree. -/
@[expose] def tower : (n : ℕ) → Stage G n
  | 0 => {
    obj := H
    chain := .nil _
    generated := isGeneratedInDegree_of_piece_eq_top _ 0
      (piece_eq_top_of_concentrated fun _ => G.rightAugmentationModule_piece_eq_bot
        h.piece_eq_bot_of_neg) }
  | n + 1 => (tower n).next G h

@[simp] theorem tower_obj_zero : (tower G h 0).obj = H := (rfl)

theorem tower_obj_succ (n : ℕ) :
    (tower G h (n + 1)).obj = kernelObj ((tower G h n).cover G) := (rfl)

@[simp] theorem tower_chain_zero : (tower G h 0).chain = .nil H := (rfl)

theorem tower_chain_succ (n : ℕ) :
    (tower G h (n + 1)).chain = (tower G h n).chain.snoc
      ((tower G h n).shortExact G)
      ((tower G h n).projective_induced G) := (rfl)

private theorem induced_hom_subsingleton (n : ℕ) (Y : C) (hY : Y.grading.piece n = ⊥) :
    Subsingleton ((tower G h n).induced G ⟶ Y) :=
  subsingleton_hom_of_isGeneratedInDegree (isGeneratedInDegree_term G _ _) hY

variable [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]

local notation "T" => tower G h

/-- A target missing weight `n` computes Ext in degree `n + 1` by maps from the next syzygy. -/
def syzygyEquivExt (n : ℕ) (Y : C) (hY : Y.grading.piece n = ⊥) :
    ((tower G h (n + 1)).obj ⟶ Y) ≃ₗ[k] Ext.{w} H Y (n + 1) :=
  haveI := induced_hom_subsingleton G h n Y hY
  ProjectivePresentationChain.boundaryEquiv k (T n).chain
    ((T n).shortExact G) Y

@[simp] theorem syzygyEquivExt_apply (n : ℕ) (Y : C) (hY : Y.grading.piece n = ⊥)
    (f : (tower G h (n + 1)).obj ⟶ Y) :
    syzygyEquivExt G h n Y hY f = (tower G h (n + 1)).chain.boundary f :=
  haveI := induced_hom_subsingleton G h n Y hY
  ProjectivePresentationChain.boundaryEquiv_apply k (S := presentation G (T n).obj n)
    (T n).chain ((T n).shortExact G) Y f

/-- Every diagonal Ext class of the right augmentation has a unique syzygy representative. -/
def diagonalEquiv (n : ℕ) :
    ((tower G h n).obj ⟶ (H).shiftObj n) ≃ₗ[k] Ext.{w} H ((H).shiftObj n) n := by
  cases n with
  | zero => exact Ext.linearEquiv₀.symm
  | succ n =>
    exact syzygyEquivExt G h n _ (G.rightAugmentationModule_shiftObj_piece_eq_bot
      h.piece_eq_bot_of_neg _ _ (by omega))

@[simp] theorem diagonalEquiv_apply (n : ℕ) (f : (tower G h n).obj ⟶ (H).shiftObj n) :
    diagonalEquiv G h n f = (tower G h n).chain.boundary f := by
  cases n with
  | zero => exact (ProjectivePresentationChain.boundary_nil f).symm
  | succ n =>
    exact syzygyEquivExt_apply G h n _ (G.rightAugmentationModule_shiftObj_piece_eq_bot
      h.piece_eq_bot_of_neg _ _ (by omega)) f

end TauCeti.InternalGrading.RightInduced
