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

Adapted from the unpublished KoszulInducedWords, KoszulInducedPrefix, KoszulInducedStrands
and KoszulQuadraticStrandExt by The Tau Ceti contributors. For the quadratic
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
abbrev headCoefficient := Coefficient.of k S₀ (rightPiece G G.rightAugmentationModule 0)

/-- A syzygy stage supplies an initial coefficient for words in the degree-one piece. -/
abbrev Stage.coefficient {n : ℕ} (T : Stage G n) :=
  Coefficient.of k S₀ (T.generators G)

variable (h : G.IsRightKoszul) [IsSemisimpleRing (G.piece 0)]

local notation "T" => tower G h
local notation "B₀" => headCoefficient G

section

variable (p : ℕ)
local notation "P" => Stage.coefficient G (T p)
local notation "Dₙ" => generatorDual G h

/-- Passing to the next syzygy commutes with splitting off the final letter. -/
theorem lastLetter_liftGenerators (q : ℕ) (φ : Dₙ p) (w : (T (p + (q + 1))).generators G) :
    lastLetter G h q (liftGenerators G h p (q + 1) φ w) =
      rTensor k V (liftGenerators G h p q φ) (lastLetter G h (p + q) w) := by
  rw [lastLetter_apply, lastLetter_apply, liftGenerators_eq_rightPieceMap,
    liftGenerators_eq_rightPieceMap, liftRepresentative_succ]
  -- The successor stage is the kernel of this cover, with degree increased by one.
  exact kernelStrandEquiv_symm_liftDiagram G (p + q : ℕ) q p (by omega)
    (liftRepresentative G h p (representativeEquiv G h p φ) q) 1 w

/-- Retain the degree-`p` syzygy as an initial coefficient and split off `q` final letters. -/
def splitPrefix : (q : ℕ) → (T (p + q)).generators G →ₗ[S₀ᵐᵒᵖ] (word G P q).space
  | 0 => LinearMap.id
  | q + 1 => (rTensorRight k V S₀ᵐᵒᵖ (splitPrefix q)).comp (lastLetter G h (p + q))

@[simp] theorem splitPrefix_zero (w : (T p).generators G) : splitPrefix G h p 0 w = w := (rfl)

/-- The successor step tensors the preceding prefix map with one more letter. -/
theorem splitPrefix_succ_eq (q : ℕ) :
    splitPrefix G h p (q + 1) =
      (rTensorRight k V S₀ᵐᵒᵖ (splitPrefix G h p q)).comp (lastLetter G h (p + q)) := (rfl)

/-- Split off the final letter before splitting the rest of the suffix. -/
theorem splitPrefix_succ (q : ℕ) (w : (T (p + (q + 1))).generators G) :
    splitPrefix G h p (q + 1) w =
      rTensor k V (splitPrefix G h p q) (lastLetter G h (p + q) w) := by
  rw [splitPrefix_succ_eq]
  exact rTensorRight_apply k V S₀ᵐᵒᵖ (splitPrefix G h p q) (lastLetter G h (p + q) w)

end

-- Reindex only the source. The word length stays fixed as the starting stage varies.
private def reindex {i j : ℕ} {D : Coefficient k S₀} (e : i = j)
    (a : (T i).generators G →ₗ[S₀ᵐᵒᵖ] D.space) :
    (T j).generators G →ₗ[S₀ᵐᵒᵖ] D.space := e ▸ a

private theorem reindex_succ {i j : ℕ} {D : Coefficient k S₀} (e : i = j)
    (a : (T i).generators G →ₗ[S₀ᵐᵒᵖ] D.space) :
    reindex G h (D := snocLetter G D) (congrArg Nat.succ e)
      ((rTensorRight k V S₀ᵐᵒᵖ a).comp (lastLetter G h i)) =
      (rTensorRight k V S₀ᵐᵒᵖ (reindex G h e a)).comp (lastLetter G h j) := by
  subst j
  rfl

/-- The full-word embedding is the prefix decomposition starting at the head. -/
def wordInclusion (n : ℕ) : (T n).generators G →ₗ[S₀ᵐᵒᵖ] (word G B₀ n).space :=
  reindex G h (D := word G B₀ n) (Nat.zero_add n) (splitPrefix G h 0 n)

@[simp] theorem wordInclusion_zero (x : (T 0).generators G) :
    wordInclusion G h 0 x = x := (rfl)

/-- At each step the inclusion tensors the preceding inclusion with the final letter. -/
theorem wordInclusion_succ_eq (n : ℕ) :
    wordInclusion G h (n + 1) =
      (rTensorRight k V S₀ᵐᵒᵖ (wordInclusion G h n)).comp (lastLetter G h n) := by
  unfold wordInclusion
  rw [splitPrefix_succ_eq]
  exact reindex_succ G h (D := word G B₀ n) (Nat.zero_add n) (splitPrefix G h 0 n)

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

/-- Expanding the prefix in its own letters gives the full word. The transport identifies
the iterated word with a single word of length `p + q`. -/
theorem wordMap_splitPrefix (p q : ℕ) (x : (T (p + q)).generators G) :
    Coefficient.cast (word_add G B₀ p q)
      (wordMap G (B := Stage.coefficient G (T p)) (D := word G B₀ p) (wordInclusion G h p) q
        (splitPrefix G h p q x)) = wordInclusion G h (p + q) x := by
  induction q with
  | zero =>
    rw [splitPrefix_zero, wordMap_zero]
    -- At length zero both coefficient types reduce to the same word.
    erw [Coefficient.cast_refl, LinearEquiv.refl_apply]
  | succ q ih =>
    let f := wordMap G (B := Stage.coefficient G (T p)) (D := word G B₀ p) (wordInclusion G h p) q
    let e := (Coefficient.cast (word_add G B₀ p q)).toLinearMap
    have hc : e.comp (f.comp (splitPrefix G h p q)) = wordInclusion G h (p + q) :=
      LinearMap.ext ih
    rw [wordMap_succ, splitPrefix_succ]
    -- Apply the successor formula at the definitionally equal index (p + q) + 1.
    refine Eq.trans ?_ (wordInclusion_succ G h (p + q) x).symm
    refine (cast_snocLetter G (word_add G B₀ p q) _).trans ?_
    have ht := congrArg (rTensor k V (A := S₀) (M := (T (p + q)).generators G)
      (M' := (word G B₀ (p + q)).space)) hc
    rw [rTensor_comp, rTensor_comp] at ht
    exact LinearMap.congr_fun ht (lastLetter G h (p + q) x)

/-- A split word determines its syzygy generator. -/
theorem splitPrefix_injective (p q : ℕ) : Function.Injective (splitPrefix G h p q) := by
  intro x y he
  apply wordInclusion_injective G h (p + q)
  rw [← wordMap_splitPrefix G h p q x, ← wordMap_splitPrefix G h p q y, he]

private theorem wordInclusion_one_surjective : Function.Surjective (wordInclusion G h 1) := by
  intro z
  have hz' : z ∈ (lastLetter G h 0).range := by
    rw [range_lastLetter]
    exact (ker_strandAction_head G (t := 1) zero_lt_one).ge Submodule.mem_top
  obtain ⟨w, hw⟩ := hz'
  refine ⟨w, ?_⟩
  have he : wordInclusion G h 0 = LinearMap.id := LinearMap.ext (wordInclusion_zero G h)
  rw [wordInclusion_succ, hw, he]
  exact LinearMap.congr_fun (rTensor_id (M := (T 0).generators G) (A := S₀) (k := k) (N := V)) z

private theorem face_wordInclusion (n : ℕ)
    (z : BalancedTensorProduct k S₀ ((T (n + 1)).generators G) V) :
    lastFace G (word G B₀ n).space (rTensor k V (wordInclusion G h (n + 1)) z) =
      rTensor k (G.piece 2) (wordInclusion G h n) (lastFace G ((T n).generators G)
        (rTensor k V (lastLetter G h n) z)) := by
  rw [← lastFace_natural, wordInclusion_succ_eq]
  apply congrArg (lastFace G (word G B₀ n).space)
  exact LinearMap.congr_fun (rTensor_comp (k := k) (N := V) (lastLetter G h n)
    (rTensorRight k V S₀ᵐᵒᵖ (wordInclusion G h n))) z

private theorem mem_lastFace_ker_iff (n : ℕ)
    (z : BalancedTensorProduct k S₀ ((T (n + 1)).generators G) V) :
    rTensor k V (wordInclusion G h (n + 1)) z ∈ (lastFace G (word G B₀ n).space).ker ↔
      z ∈ ((lastLetter G h (n + 1)).restrictScalars k).range := by
  rw [range_lastLetter_eq_ker_lastFace_comp_rTensor_lastLetter, LinearMap.mem_ker,
    LinearMap.mem_ker, LinearMap.comp_apply, face_wordInclusion]
  exact map_eq_zero_iff _ (rTensor_injective_of_isSemisimpleModule k (G.piece 2)
    (M := (T n).generators G) (P := (word G B₀ n).space)
    (wordInclusion G h n) (wordInclusion_injective G h n))

/-- Embedding the syzygy generators gives the successive quadratic intersections. -/
theorem range_wordInclusion : ∀ n, ((wordInclusion G h n).restrictScalars k).range =
    quadraticStrand G B₀ n
  | 0 => by
    rw [quadraticStrand_zero]
    exact LinearMap.range_eq_top.2 fun z => ⟨z,
      (LinearMap.restrictScalars_apply k (wordInclusion G h 0) z).trans (wordInclusion_zero G h z)⟩
  | 1 => by
    rw [quadraticStrand_one]
    exact LinearMap.range_eq_top.2 (fun z => wordInclusion_one_surjective G h z)
  | n + 2 => by
    let f : BalancedTensorProduct k S₀ ((T (n + 1)).generators G) V →ₗ[k]
        BalancedTensorProduct k S₀ (word G B₀ (n + 1)).space V :=
      rTensor k V (wordInclusion G h (n + 1))
    have hc : (wordInclusion G h (n + 2)).restrictScalars k =
        f.comp ((lastLetter G h (n + 1)).restrictScalars k) := by
      apply LinearMap.ext
      intro x
      -- Both restrictions retain the pointwise formula for the last-letter map.
      exact wordInclusion_succ G h (n + 1) x
    have hr : ((lastLetter G h (n + 1)).restrictScalars k).range =
        (lastFace G (word G B₀ n).space).ker.comap f :=
      Submodule.ext fun x => (mem_lastFace_ker_iff G h n x).symm
    rw [hc, quadraticStrand_succ_succ]
    -- Apply the range formula at the tensor type underlying the recursive word.
    refine (LinearMap.range_comp ((lastLetter G h (n + 1)).restrictScalars k) f).trans ?_
    -- The face kernel uses two explicit tensors, while f has a word of length n + 1
    -- as its first factor. Unfold the word to identify their ambient modules.
    erw [hr, Submodule.map_comap_eq]
    dsimp only [f]
    erw [BalancedTensorProduct.range_rTensor k V (M := (T (n + 1)).generators G)
      (P := (word G B₀ (n + 1)).space) (wordInclusion G h (n + 1)), range_wordInclusion (n + 1)]
    rfl

variable (n : ℕ)

/-- The generating module of the syzygy identifies with the entire quadratic strand. -/
def generatorsEquivStrand : (T n).generators G ≃ₗ[S₀ᵐᵒᵖ] rightStrand G B₀ n :=
  (LinearEquiv.ofInjective _ (wordInclusion_injective G h n)).trans (LinearEquiv.ofEq _ _ (by
    ext x
    rw [mem_rightStrand, ← range_wordInclusion G h, LinearMap.range_restrictScalars,
      Submodule.restrictScalars_mem]))

/-- The equivalence uses the successive last-letter inclusions in the ambient word. -/
@[simp] theorem generatorsEquivStrand_val (w : (T n).generators G) :
    (generatorsEquivStrand G h n w).val = wordInclusion G h n w := by
  simp [generatorsEquivStrand]

/-- Absorb the left coefficient of a one-letter word to recover its generator. -/
theorem oneWord_wordInclusion_one (x : (T 1).generators G) :
    oneWord G h.piece_eq_bot_of_neg (wordInclusion G h 1 x) =
      oneGenerator G h.piece_eq_bot_of_neg x := by
  have he : wordInclusion G h 0 = LinearMap.id := LinearMap.ext (wordInclusion_zero G h)
  have hw := wordInclusion_succ G h 0 x
  rw [he] at hw
  have hi := LinearMap.congr_fun (rTensor_id (M := (T 0).generators G) (A := S₀)
    (k := k) (N := V)) (lastLetter G h 0 x)
  exact (congrArg (oneWord G h.piece_eq_bot_of_neg)
    (hw.trans (hi.trans (lastLetter_apply G h 0 x)))).trans
      (oneGenerator_apply G h.piece_eq_bot_of_neg x).symm

/-- On the tower the intrinsic first-kernel coordinate is precisely the strand equivalence
followed by absorption of the head coefficient. -/
theorem oneGenerator_eq_generatorsEquivStrand :
    oneGenerator G h.piece_eq_bot_of_neg =
      (generatorsEquivStrand G h 1).trans
        ((LinearEquiv.ofTop _ (by ext x; simp)).trans (oneWord G h.piece_eq_bot_of_neg)) := by
  apply LinearEquiv.ext
  intro w
  exact ((congrArg (oneWord G h.piece_eq_bot_of_neg)
    (generatorsEquivStrand_val G h 1 w)).trans (oneWord_wordInclusion_one G h w)).symm

/-- The first syzygy on a letter splits into the regular unit and that letter. -/
@[simp] theorem lastLetter_oneGenerator_symm (v : V) :
    lastLetter G h 0 ((oneGenerator G h.piece_eq_bot_of_neg).symm v) =
      tmul k S₀ (baseGenerator G h.piece_eq_bot_of_neg 1) v := by
  exact (lastLetter_apply G h 0 ((oneGenerator G h.piece_eq_bot_of_neg).symm v)).trans
    (kernelStrandEquiv_symm_oneGenerator_symm G h.piece_eq_bot_of_neg v)

/-- Restrict a functional to the image of the syzygy generators. -/
def strandDualEquiv : strandDual G B₀ n ≃ₗ[k] generatorDual G h n :=
  LinearEquiv.congrLeft S₀ k (generatorsEquivStrand G h n).symm

@[simp] theorem strandDualEquiv_apply (f : strandDual G B₀ n) (x : (T n).generators G) :
    strandDualEquiv G h n f x = f (generatorsEquivStrand G h n x) := by
  simp [strandDualEquiv]

@[simp] theorem strandDualEquiv_symm_apply (f : generatorDual G h n) (x : rightStrand G B₀ n) :
    (strandDualEquiv G h n).symm f x = f ((generatorsEquivStrand G h n).symm x) := by
  simp [strandDualEquiv]

variable [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]

local notation "H" => G.rightAugmentationModule

/-- The degree-`n` right dual computes diagonal right Ext in homological degree `n`.
The shift places the target head in weight `n`. -/
def strandDualEquivExt : strandDual G B₀ n ≃ₗ[k] Ext.{w} H ((H).shiftObj n) n :=
  (strandDualEquiv G h n).trans (dualEquivExt G h n)

/-- Compute a strand functional's class in generator coordinates. -/
theorem strandDualEquivExt_apply (f : strandDual G B₀ n) :
    strandDualEquivExt G h n f = dualEquivExt G h n (strandDualEquiv G h n f) := by
  rw [strandDualEquivExt, LinearEquiv.trans_apply]

/-- Evaluate an arbitrary extension on a strand element via its syzygy generator. -/
@[simp] theorem strandDualEquivExt_symm_apply (e : Ext.{w} H ((H).shiftObj n) n)
    (x : rightStrand G B₀ n) :
    (strandDualEquivExt G h n).symm e x =
      (dualEquivExt G h n).symm e ((generatorsEquivStrand G h n).symm x) := by
  rw [strandDualEquivExt, LinearEquiv.symm_trans_apply, strandDualEquiv_symm_apply]

/-- Reading the extension in generator coordinates recovers the original functional. -/
@[simp] theorem dualEquivExt_symm_strandDualEquivExt (f : strandDual G B₀ n) :
    (dualEquivExt G h n).symm (strandDualEquivExt G h n f) = strandDualEquiv G h n f := by
  rw [strandDualEquivExt_apply, LinearEquiv.symm_apply_apply]

end TauCeti.InternalGrading.RightInduced
