/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.LastLetter
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.RightDual
public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Word
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Range
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Word coordinates for right Koszul syzygies

Successive last-letter maps embed each syzygy generator in a tensor word. A partial
decomposition retains the generators of an earlier syzygy as the initial coefficient.

Adapted from the unpublished KoszulInducedWords and KoszulInducedPrefix by
The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open BalancedTensorProduct

universe u v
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

/-- Splitting off one letter is the last-letter inclusion. -/
theorem splitPrefix_one (x : (T (p + 1)).generators G) :
    splitPrefix G h p 1 x = lastLetter G h p x := by
  have he : splitPrefix G h p 0 = LinearMap.id := LinearMap.ext (splitPrefix_zero G h p)
  rw [splitPrefix_succ, he]
  exact LinearMap.congr_fun (rTensor_id (M := (T p).generators G) (A := S₀)
    (k := k) (N := V)) (lastLetter G h p x)

end

-- Transporting a successor stage past the last-letter map transports just the prefix.
private theorem lastLetter_comp_cast {i j : ℕ} {D : Coefficient k S₀} (e : i = j)
    (a : (T j).generators G →ₗ[S₀ᵐᵒᵖ] D.space) :
    ((rTensorRight k V S₀ᵐᵒᵖ a).comp (lastLetter G h j)).comp
      (LinearEquiv.cast (R := S₀ᵐᵒᵖ) (M := fun r => (T r).generators G)
        (congrArg Nat.succ e)).toLinearMap =
      (rTensorRight k V S₀ᵐᵒᵖ (a.comp
        (LinearEquiv.cast (R := S₀ᵐᵒᵖ) (M := fun r => (T r).generators G) e).toLinearMap)).comp
          (lastLetter G h i) := by
  subst j
  rfl

/-- The full-word embedding is the prefix decomposition starting at the head. -/
def wordInclusion (n : ℕ) : (T n).generators G →ₗ[S₀ᵐᵒᵖ] (word G B₀ n).space :=
  (splitPrefix G h 0 n).comp (LinearEquiv.cast (R := S₀ᵐᵒᵖ)
    (M := fun i => (T i).generators G) (Nat.zero_add n).symm).toLinearMap

@[simp] theorem wordInclusion_zero (x : (T 0).generators G) :
    wordInclusion G h 0 x = x := (rfl)

/-- At each step the inclusion tensors the preceding inclusion with the final letter. -/
theorem wordInclusion_succ_eq (n : ℕ) :
    wordInclusion G h (n + 1) =
      (rTensorRight k V S₀ᵐᵒᵖ (wordInclusion G h n)).comp (lastLetter G h n) := by
  unfold wordInclusion
  rw [splitPrefix_succ_eq]
  exact lastLetter_comp_cast G h (D := word G B₀ n) (Nat.zero_add n).symm
    (splitPrefix G h 0 n)

/-- Split off one letter before embedding the remaining prefix. -/
theorem wordInclusion_succ (n : ℕ) (x : (T (n + 1)).generators G) :
    wordInclusion G h (n + 1) x =
      rTensor k V (wordInclusion G h n) (lastLetter G h n x) := by
  rw [wordInclusion_succ_eq]
  exact rTensorRight_apply k V S₀ᵐᵒᵖ (wordInclusion G h n) (lastLetter G h n x)

/-- The full word of length one is the last-letter inclusion at the initial stage. -/
theorem wordInclusion_one (x : (T 1).generators G) :
    wordInclusion G h 1 x = lastLetter G h 0 x := by
  -- At length one, `0 + 1` reduces to `1`. Remove the stage cast before splitting the prefix.
  erw [wordInclusion, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  erw [LinearEquiv.cast_apply, cast_eq]
  exact splitPrefix_one G h 0 x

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
    LinearEquiv.cast (R := S₀ᵐᵒᵖ) (M := fun C : Coefficient k S₀ => C.space) (word_add G B₀ p q)
      (wordMap G (B := Stage.coefficient G (T p)) (D := word G B₀ p) (wordInclusion G h p) q
        (splitPrefix G h p q x)) = wordInclusion G h (p + q) x := by
  induction q with
  | zero =>
    rw [splitPrefix_zero, wordMap_zero]
    -- At length zero both coefficient types reduce to the same word.
    erw [LinearEquiv.cast_apply, cast_eq]
  | succ q ih =>
    let f := wordMap G (B := Stage.coefficient G (T p)) (D := word G B₀ p) (wordInclusion G h p) q
    let e := (LinearEquiv.cast (R := S₀ᵐᵒᵖ) (M := fun C : Coefficient k S₀ => C.space)
      (word_add G B₀ p q)).toLinearMap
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

/-- Absorbing the coefficient of a one-letter word gives the letter of its generator. -/
theorem oneWordEquivLetter_wordInclusion_one (x : (T 1).generators G) :
    oneWordEquivLetter G h.piece_eq_bot_of_neg (wordInclusion G h 1 x) =
      oneGeneratorEquivLetter G h.piece_eq_bot_of_neg x := by
  exact (congrArg (oneWordEquivLetter G h.piece_eq_bot_of_neg)
    ((wordInclusion_one G h x).trans (lastLetter_apply G h 0 x))).trans
      (oneGeneratorEquivLetter_apply G h.piece_eq_bot_of_neg x).symm

/-- The first syzygy on a letter splits into the regular unit and that letter. -/
@[simp] theorem lastLetter_oneGeneratorEquivLetter_symm (v : V) :
    lastLetter G h 0 ((oneGeneratorEquivLetter G h.piece_eq_bot_of_neg).symm v) =
      tmul k S₀ (baseGenerator G h.piece_eq_bot_of_neg 1) v := by
  exact (lastLetter_apply G h 0 ((oneGeneratorEquivLetter G h.piece_eq_bot_of_neg).symm v)).trans
    (kernelStrandEquiv_symm_oneGeneratorEquivLetter_symm G h.piece_eq_bot_of_neg v)

end TauCeti.InternalGrading.RightInduced
