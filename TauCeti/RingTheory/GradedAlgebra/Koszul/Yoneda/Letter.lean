/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Prefix

/-!
# Multiplication by a dual letter in the right Koszul tower

The initial coefficient of a tensor word is the regular right module over the degree-zero
ring. Absorbing it into the first letter identifies the generators of the first syzygy
with the degree-one piece. Left multiplication by a dual letter then uses the ordered
pairing on the last-letter inclusion, even when the generators have infinite rank.

Adapted from the unpublished KoszulInducedUnits and KoszulReverseWordYoneda by
The Tau Ceti contributors. For the Yoneda convention see Beilinson, Ginzburg and Soergel,
*Koszul duality patterns in representation theory*, Theorem 2.10.1. We use right modules.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open BalancedTensorProduct
open scoped DegreeZeroRight BimoduleRightDual

universe u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

local notation "S₀" => G.piece 0
local notation "V" => G.piece 1
local notation "B" => headCoefficient G

variable (h : G.IsRightKoszul) [IsSemisimpleRing (G.piece 0)]
local notation "T" => tower G h

/-- Identify the generators of the first syzygy with the degree-one piece. -/
def oneGenerator : (T 1).generators G ≃ₗ[S₀ᵐᵒᵖ] V := by
  have hs : Function.Surjective ((wordInclusion G h 1).restrictScalars k) :=
    LinearMap.range_eq_top.mp ((range_wordInclusion G h 1).trans (quadraticStrand_one G B))
  exact (LinearEquiv.ofBijective (wordInclusion G h 1)
    ⟨wordInclusion_injective G h 1, hs⟩).trans (oneWord G h.piece_eq_bot_of_neg)

/-- In degree one, splitting off the final letter already gives the full word. -/
theorem oneGenerator_apply (w : (T 1).generators G) :
    oneGenerator G h w = oneWord G h.piece_eq_bot_of_neg (lastLetter G h 0 w) := by
  have he : wordInclusion G h 0 = LinearMap.id := LinearMap.ext (wordInclusion_zero G h)
  have hw := wordInclusion_succ G h 0 w
  rw [he] at hw
  -- The forward map of the equivalence of generators is the word inclusion followed by oneWord.
  exact congrArg (oneWord G h.piece_eq_bot_of_neg) (hw.trans (LinearMap.congr_fun
    (rTensor_id (M := (T 0).generators G) (A := S₀) (k := k) (N := V)) (lastLetter G h 0 w)))

/-- The first syzygy on a letter splits into the regular unit and that letter. -/
@[simp] theorem lastLetter_oneGenerator_symm (v : V) :
    lastLetter G h 0 ((oneGenerator G h).symm v) =
      tmul k S₀ (baseGenerator G h.piece_eq_bot_of_neg 1) v := by
  apply (oneWord G h.piece_eq_bot_of_neg).injective
  exact ((oneGenerator_apply G h ((oneGenerator G h).symm v)).symm.trans
    ((oneGenerator G h).apply_symm_apply v)).trans (by
      rw [oneWord_tmul, LinearEquiv.symm_apply_apply, one_smul])

/-- At stage zero the lifted map evaluates the functional in head coordinates. -/
theorem liftGenerators_zero (p : ℕ) (φ : generatorDual G h p) :
    liftGenerators G h p 0 φ = (baseGenerator G h.piece_eq_bot_of_neg).toLinearMap.comp φ := by
  refine LinearMap.ext fun w => Subtype.ext ?_
  have hv := liftGenerators_val G h p 0 φ w
  rw [liftRepresentative_zero] at hv
  -- At stage zero the generator space is the degree-zero piece of the head.
  exact (hv.trans (representativeEquiv_apply_val G h p φ w)).trans
    (baseGenerator_val G h.piece_eq_bot_of_neg (φ w)).symm

/-- Multiplication on the left by a dual letter uses ordered evaluation on the last-letter
inclusion. On a tensor `w ⊗ v`, the value is `ψ (φ w • v)`. -/
theorem functionalProduct_letter (p : ℕ) (ψ : BimoduleRightDual S₀ V) (φ : generatorDual G h p)
    (x : (T (p + 1)).generators G) :
    functionalProduct G h p 1 (ψ.comp (oneGenerator G h).toLinearMap) φ x =
      BimoduleRightDual.tensorMap k S₀ ((T p).generators G) V (tmul k S₀ ψ φ)
        (lastLetter G h p x) := by
  rw [functionalProduct_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    oneGenerator_apply, lastLetter_liftGenerators, liftGenerators_zero]
  let f := (baseGenerator G h.piece_eq_bot_of_neg).toLinearMap.comp φ
  have he (z : BalancedTensorProduct k S₀ ((T p).generators G) V) :
      ψ (oneWord G h.piece_eq_bot_of_neg (rTensor k V f z)) =
        BimoduleRightDual.tensorMap k S₀ ((T p).generators G) V (tmul k S₀ ψ φ) z := by
    induction z using BalancedTensorProduct.induction_on with
    | ht w v =>
      simp only [f, rTensor_tmul, oneWord_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply, BimoduleRightDual.tensorMap_tmul_tmul]
    | ha a b ha hb => simp only [map_add, ha, hb]
  exact he (lastLetter G h p x)

end TauCeti.InternalGrading.RightInduced
