/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.LastLetter
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Functional
public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Strand
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Range
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Quadratic strands on the canonical right head

Assume the grading is right Koszul and the degree-zero ring is semisimple.
Let `Wₙ` denote the degree-`n` generators of the `n`th syzygy of the right
augmentation module and let `V = A₁`. The last-letter maps embed `Wₙ` into the word
starting at `W₀` with `n` copies of `V`. Its image is the strand obtained by
appending one letter to the preceding strand and imposing the kernel of the last
adjacent multiplication. Thus right-linear functionals on this strand compute
diagonal graded self-Ext in every degree, without any finiteness assumption.

Adapted from the unpublished KoszulInducedWords, KoszulInducedStrands and
KoszulQuadraticStrandExt by The Tau Ceti contributors. For the quadratic
intersections and the Ext comparison see Beilinson, Ginzburg and Soergel,
*Koszul duality patterns in representation theory*, §§2.6 and 2.10.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.InternalGrading.RightInduced

open BalancedTensorProduct

universe w u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

open scoped DegreeZeroRight
attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

local notation "S₀" => G.piece 0
local notation "V" => G.piece 1

/-- The degree-zero piece of the right augmentation module supplies the left endpoint. -/
abbrev headCoefficient : Coefficient k S₀ where
  space := ModuleCat.of k (rightPiece G G.rightAugmentationModule 0)
  right := inferInstanceAs (Module S₀ᵐᵒᵖ (rightPiece G G.rightAugmentationModule 0))
  tower := inferInstanceAs (IsScalarTower k S₀ᵐᵒᵖ (rightPiece G G.rightAugmentationModule 0))

variable (h : G.IsRightKoszul) [IsSemisimpleRing (G.piece 0)]

local notation "T" => tower G h
local notation "B" => headCoefficient G

/-- The canonical embedding of the generating syzygy into the full word. -/
def wordInclusion : (n : ℕ) → (T n).generators G →ₗ[S₀ᵐᵒᵖ]
    (word G B n).space
  | 0 => LinearMap.id
  | n + 1 => (rTensorRight k V S₀ᵐᵒᵖ (wordInclusion n)).comp (lastLetter G h n)

@[simp] theorem wordInclusion_zero (x : (T 0).generators G) :
    wordInclusion G h 0 x = x := (rfl)

/-- At each step the inclusion tensors the preceding inclusion with the final letter. -/
theorem wordInclusion_succ_eq (n : ℕ) :
    wordInclusion G h (n + 1) =
      (rTensorRight k V S₀ᵐᵒᵖ (wordInclusion G h n)).comp (lastLetter G h n) := (rfl)

/-- Split off one letter before embedding the remaining prefix. -/
theorem wordInclusion_succ (n : ℕ) (x : (T (n + 1)).generators G) :
    wordInclusion G h (n + 1) x =
      rTensor k V (wordInclusion G h n) (lastLetter G h n x) := by
  rw [wordInclusion_succ_eq]
  exact rTensorRight_apply k V S₀ᵐᵒᵖ (wordInclusion G h n) (lastLetter G h n x)

/-- Splitting off successive last letters gives a faithful tensor coordinate system. -/
theorem wordInclusion_injective (n : ℕ) : Function.Injective (wordInclusion G h n) := by
  induction n with
  | zero =>
    intro x y he
    rwa [wordInclusion_zero, wordInclusion_zero] at he
  | succ n ih =>
    intro x y he
    rw [wordInclusion_succ, wordInclusion_succ] at he
    exact lastLetter_injective G h n
      (rTensor_injective_of_isSemisimpleModule k V (wordInclusion G h n) ih he)

private theorem wordInclusion_one_surjective : Function.Surjective (wordInclusion G h 1) := by
  intro z
  have hz : strandAction G (T 0).obj 0 1 z = 0 := by
    have hmem := strandAction_mem G (T 0).obj 0 1 z
    exact (Submodule.eq_bot_iff _).1
      (G.rightAugmentationModule_piece_eq_bot h.piece_eq_bot_of_neg (p := 1) (by decide)) _ hmem
  have hz' : z ∈ (lastLetter G h 0).range := by
    rw [range_lastLetter]
    exact hz
  obtain ⟨w, hw⟩ := hz'
  refine ⟨w, ?_⟩
  rw [wordInclusion_succ, hw, wordInclusion]
  exact LinearMap.congr_fun (rTensor_id (M := (T 0).generators G) (A := S₀) (k := k) (N := V)) z

private theorem face_wordInclusion (n : ℕ)
    (z : BalancedTensorProduct k S₀ ((T (n + 1)).generators G) V) :
    lastFace G (word G B n).space (rTensor k V (wordInclusion G h (n + 1)) z) =
      rTensor k (G.piece 2) (wordInclusion G h n) (lastFace G ((T n).generators G)
        (rTensor k V (lastLetter G h n) z)) := by
  rw [← lastFace_natural, wordInclusion_succ_eq]
  apply congrArg (lastFace G (word G B n).space)
  exact LinearMap.congr_fun (rTensor_comp (k := k) (N := V) (lastLetter G h n)
    (rTensorRight k V S₀ᵐᵒᵖ (wordInclusion G h n))) z

private theorem mem_lastFace_ker_iff (n : ℕ)
    (z : BalancedTensorProduct k S₀ ((T (n + 1)).generators G) V) :
    rTensor k V (wordInclusion G h (n + 1)) z ∈ (lastFace G (word G B n).space).ker ↔
      z ∈ ((lastLetter G h (n + 1)).restrictScalars k).range := by
  rw [range_lastLetter_eq_ker_lastFace_comp_rTensor_lastLetter, LinearMap.mem_ker,
    LinearMap.mem_ker, LinearMap.comp_apply, face_wordInclusion]
  exact map_eq_zero_iff _ (rTensor_injective_of_isSemisimpleModule k (G.piece 2)
    (M := (T n).generators G) (P := (word G B n).space)
    (wordInclusion G h n) (wordInclusion_injective G h n))

/-- Embedding the syzygy generators gives the successive quadratic intersections. -/
theorem range_wordInclusion : ∀ n, ((wordInclusion G h n).restrictScalars k).range =
    quadraticStrand G B n
  | 0 => by
    rw [quadraticStrand_zero]
    exact LinearMap.range_eq_top.2 fun z => ⟨z,
      (LinearMap.restrictScalars_apply k (wordInclusion G h 0) z).trans (wordInclusion_zero G h z)⟩
  | 1 => by
    rw [quadraticStrand_one]
    exact LinearMap.range_eq_top.2 (fun z => wordInclusion_one_surjective G h z)
  | n + 2 => by
    let f : BalancedTensorProduct k S₀ ((T (n + 1)).generators G) V →ₗ[k]
        BalancedTensorProduct k S₀ (word G B (n + 1)).space V :=
      rTensor k V (wordInclusion G h (n + 1))
    have hc : (wordInclusion G h (n + 2)).restrictScalars k =
        f.comp ((lastLetter G h (n + 1)).restrictScalars k) := by
      apply LinearMap.ext
      intro x
      -- Both restrictions retain the pointwise formula for the last-letter map.
      exact wordInclusion_succ G h (n + 1) x
    have hr : ((lastLetter G h (n + 1)).restrictScalars k).range =
        (lastFace G (word G B n).space).ker.comap f :=
      Submodule.ext fun x => (mem_lastFace_ker_iff G h n x).symm
    rw [hc, quadraticStrand_succ_succ]
    -- Apply the range formula at the tensor type underlying the recursive word.
    refine (LinearMap.range_comp ((lastLetter G h (n + 1)).restrictScalars k) f).trans ?_
    -- The face kernel uses two explicit tensors, while f has a word of length n + 1
    -- as its first factor. Unfold the word to identify their ambient modules.
    erw [hr, Submodule.map_comap_eq]
    dsimp only [f]
    erw [BalancedTensorProduct.range_rTensor k V (M := (T (n + 1)).generators G)
      (P := (word G B (n + 1)).space) (wordInclusion G h (n + 1)), range_wordInclusion (n + 1)]
    rfl

variable (n : ℕ)

/-- The generating module of the syzygy identifies with the entire quadratic strand. -/
def generatorsEquivStrand : (T n).generators G ≃ₗ[S₀ᵐᵒᵖ] rightStrand G B n :=
  (LinearEquiv.ofInjective _ (wordInclusion_injective G h n)).trans (LinearEquiv.ofEq _ _ (by
    ext x
    rw [mem_rightStrand, ← range_wordInclusion G h, LinearMap.range_restrictScalars,
      Submodule.restrictScalars_mem]))

/-- The equivalence uses the successive last-letter inclusions in the ambient word. -/
@[simp] theorem generatorsEquivStrand_val (w : (T n).generators G) :
    (generatorsEquivStrand G h n w).val = wordInclusion G h n w := by
  simp [generatorsEquivStrand]

/-- Restrict a functional to the image of the syzygy generators. -/
def strandDualEquiv : strandDual G B n ≃ₗ[k] generatorDual G h n :=
  LinearEquiv.congrLeft S₀ k (generatorsEquivStrand G h n).symm

@[simp] theorem strandDualEquiv_apply (f : strandDual G B n) (x : (T n).generators G) :
    strandDualEquiv G h n f x = f (generatorsEquivStrand G h n x) := by
  simp [strandDualEquiv]

@[simp] theorem strandDualEquiv_symm_apply (f : generatorDual G h n) (x : rightStrand G B n) :
    (strandDualEquiv G h n).symm f x = f ((generatorsEquivStrand G h n).symm x) := by
  simp [strandDualEquiv]

variable [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]

local notation "H" => G.rightAugmentationModule

/-- The degree-`n` right dual computes diagonal right Ext in homological degree `n`.
The shift places the target head in weight `n`. -/
def strandDualEquivExt : strandDual G B n ≃ₗ[k] Ext.{w} H ((H).shiftObj n) n :=
  (strandDualEquiv G h n).trans (dualEquivExt G h n)

/-- Compute a strand functional's class in generator coordinates. -/
theorem strandDualEquivExt_apply (f : strandDual G B n) :
    strandDualEquivExt G h n f = dualEquivExt G h n (strandDualEquiv G h n f) := by
  rw [strandDualEquivExt, LinearEquiv.trans_apply]

/-- Evaluate an arbitrary extension on a strand element via its syzygy generator. -/
@[simp] theorem strandDualEquivExt_symm_apply (e : Ext.{w} H ((H).shiftObj n) n)
    (x : rightStrand G B n) :
    (strandDualEquivExt G h n).symm e x =
      (dualEquivExt G h n).symm e ((generatorsEquivStrand G h n).symm x) := by
  rw [strandDualEquivExt, LinearEquiv.symm_trans_apply, strandDualEquiv_symm_apply]

/-- Reading the extension in generator coordinates recovers the original functional. -/
@[simp] theorem dualEquivExt_symm_strandDualEquivExt (f : strandDual G B n) :
    (dualEquivExt G h n).symm (strandDualEquivExt G h n f) = strandDualEquiv G h n f := by
  rw [strandDualEquivExt_apply, LinearEquiv.symm_apply_apply]

end TauCeti.InternalGrading.RightInduced
