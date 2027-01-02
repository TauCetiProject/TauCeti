/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Word
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Functional

/-!
# Prefix evaluation for right Yoneda multiplication

Let `Wₙ` be the generators of the canonical nth syzygy. For the product of `ψ` on `W(q)`
and `φ` on `W(p)`, first evaluate the right factor `φ` on the prefix of a generator in
`W(p + q)`. Its lift keeps the final `q` letters in order. Then apply any function on
the ambient suffix word that agrees with the left factor `ψ` on the embedded generators.
This is the composition order of `functionalProduct_yoneda`.

Adapted from the unpublished KoszulInducedPrefix and KoszulReverseWordYoneda by
The Tau Ceti contributors.
For the comparison with the quadratic dual see Beilinson, Ginzburg and Soergel,
*Koszul duality patterns in representation theory*, Theorem 2.10.1.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open GradedModuleCat BalancedTensorProduct
open scoped DegreeZeroRight BimoduleRightDual

universe u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

local notation "S₀" => G.piece 0
local notation "V" => G.piece 1

variable (h : G.IsRightKoszul) [IsSemisimpleRing (G.piece 0)] (p : ℕ)
local notation "T" => tower G h
local notation "B₀" => headCoefficient G
local notation "P" => Stage.coefficient G (T p)

/-- Passing to the next syzygy commutes with splitting off the final letter. -/
theorem lastLetter_liftGenerators (q : ℕ) (φ : generatorDual G h p)
    (w : (T (p + (q + 1))).generators G) :
    lastLetter G h q (liftGenerators G h p (q + 1) φ w) =
      rTensor k V (liftGenerators G h p q φ) (lastLetter G h (p + q) w) := by
  rw [lastLetter_apply, lastLetter_apply, liftGenerators_eq_rightPieceMap,
    liftGenerators_eq_rightPieceMap, liftRepresentative_succ]
  -- The successor stage is the kernel of this cover, with degree increased by one.
  exact kernelStrandEquiv_symm_liftDiagram G (p + q : ℕ) q p (by omega)
    (liftRepresentative G h p (representativeEquiv G h p φ) q) 1 w

/-- In word coordinates, the iterated Yoneda lift acts only on the prefix. -/
theorem wordInclusion_liftGenerators (q : ℕ) (φ : generatorDual G h p)
    (w : (T (p + q)).generators G) :
    wordInclusion G h q (liftGenerators G h p q φ w) =
      wordMap G (B := P) (D := B₀) (liftGenerators G h p 0 φ) q (splitPrefix G h p q w) := by
  induction q with
  | zero =>
    rw [wordInclusion_zero, splitPrefix_zero]
    exact (wordMap_zero G (B := P) (D := B₀) (liftGenerators G h p 0 φ) w).symm
  | succ q ih =>
    let a := wordMap G (B := P) (D := B₀) (liftGenerators G h p 0 φ) q
    have hc : (wordInclusion G h q).comp (liftGenerators G h p q φ) =
        a.comp (splitPrefix G h p q) := LinearMap.ext ih
    have he := congrArg (rTensor k V (A := S₀) (M := (T (p + q)).generators G)
      (M' := (word G B₀ q).space)) hc
    -- Specify the bundled generators so that the tensor composition rule infers their action.
    have hcomp := rTensor_comp (k := k) (N := V) (A := S₀) (M := (T (p + q)).generators G)
      (M' := (T q).generators G) (M'' := (word G B₀ q).space)
      (liftGenerators G h p q φ) (wordInclusion G h q)
    simp only [hcomp, rTensor_comp] at he
    rw [wordInclusion_succ, lastLetter_liftGenerators]
    refine (LinearMap.congr_fun he (lastLetter G h (p + q) w)).trans ?_
    symm
    exact (wordMap_succ G (B := P) (D := B₀) (liftGenerators G h p 0 φ) q
      (splitPrefix G h p (q + 1) w)).trans
        (congrArg (rTensor k V a) (splitPrefix_succ G h p q w))

/-- To multiply in composition order, evaluate the right factor on the prefix and then
apply any full-word extension of the left factor to the resulting suffix with coefficient. -/
theorem functionalProduct_word (q : ℕ) (ψ : generatorDual G h q) (φ : generatorDual G h p)
    (g : (word G B₀ q).space → S₀)
    (hg : ∀ w, g (wordInclusion G h q w) = ψ w) (w : (T (p + q)).generators G) :
    functionalProduct G h p q ψ φ w =
      g (wordMap G (B := P) (D := B₀) (liftGenerators G h p 0 φ) q (splitPrefix G h p q w)) := by
  rw [functionalProduct_apply, ← hg, wordInclusion_liftGenerators]

/-- The ambient pairing sends `w ⊗ v` to `ψ (φ w • v)`. Restricting this pairing along
`lastLetter` evaluates the product with the dual letter `ψ` on the left at a syzygy generator. -/
theorem functionalProduct_letter (ψ : BimoduleRightDual S₀ V) (φ : generatorDual G h p)
    (x : (T (p + 1)).generators G) :
    functionalProduct G h p 1
        (ψ.comp (oneGeneratorEquivLetter G h.piece_eq_bot_of_neg).toLinearMap) φ x =
      BimoduleRightDual.tensorMap k S₀ ((T p).generators G) V (tmul k S₀ ψ φ)
        (lastLetter G h p x) := by
  let hn := h.piece_eq_bot_of_neg
  have hg (w : (T 1).generators G) :
      ψ (oneWordEquivLetter G hn (wordInclusion G h 1 w)) =
        ψ.comp (oneGeneratorEquivLetter G hn).toLinearMap w :=
    congrArg ψ (oneWordEquivLetter_wordInclusion_one G h w)
  refine (functionalProduct_word G h p 1
    (ψ.comp (oneGeneratorEquivLetter G hn).toLinearMap) φ
    (fun w => ψ (oneWordEquivLetter G hn w)) hg x).trans ?_
  rw [splitPrefix_one]
  -- Stage zero is the augmentation head, and the source index `p + 0` reduces to `p`.
  let a : (T p).generators G →ₗ[S₀ᵐᵒᵖ] rightPiece G G.rightAugmentationModule 0 :=
    liftGenerators G h p 0 φ
  have hz : wordMap G (B := P) (D := B₀) a 0 = a :=
    LinearMap.ext (wordMap_zero G (B := P) (D := B₀) a)
  have hw := wordMap_succ G (B := P) (D := B₀) a 0 (lastLetter G h p x)
  rw [hz] at hw
  refine (congrArg (fun z => ψ (oneWordEquivLetter G hn z)) hw).trans ?_
  refine (congrArg ψ (oneWordEquivLetter_apply G hn (rTensor k V a (lastLetter G h p x)))).trans ?_
  have ha : (gradeZeroEquivHeadPiece G hn).symm.toLinearMap.comp a = φ := by
    refine LinearMap.ext fun w => ?_
    exact (congrArg (gradeZeroEquivHeadPiece G hn).symm
      (LinearMap.congr_fun (liftGenerators_zero G h p φ) w)).trans
        ((gradeZeroEquivHeadPiece G hn).symm_apply_apply (φ w))
  have ht := rTensor_comp (k := k) (N := V) (A := S₀) (M := (T p).generators G)
    (M' := rightPiece G G.rightAugmentationModule 0) (M'' := S₀)
    a (gradeZeroEquivHeadPiece G hn).symm.toLinearMap
  rw [ha] at ht
  exact (congrArg (fun z => ψ (lid k S₀ V z))
    (LinearMap.congr_fun ht (lastLetter G h p x)).symm).trans
      (BimoduleRightDual.apply_lid_rTensor_eq_tensorMap k S₀ ((T p).generators G) V φ ψ _)

end TauCeti.InternalGrading.RightInduced
