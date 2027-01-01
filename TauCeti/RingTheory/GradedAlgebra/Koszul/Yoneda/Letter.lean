/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Prefix
import TauCeti.Algebra.Category.GradedModuleCat.Concentrated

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

open GradedModuleCat BalancedTensorProduct MulOpposite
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
local notation "H" => G.rightAugmentationModule
local notation "W₀" => rightPiece G H 0

section

variable (hn : ∀ i < 0, G.piece i = ⊥)

-- The shift in rightHeadCoordinate preserves the underlying module and its scalar action.
/-- The regular right module in degree zero gives the initial coefficient of a word. -/
def baseGenerator : S₀ ≃ₗ[S₀ᵐᵒᵖ] W₀ where
  toFun s := ⟨G.rightHeadCoordinate hn s, by
    apply (mem_rightPiece G H 0 _).mpr
    rw [piece_eq_top_of_concentrated (fun _ => G.rightAugmentationModule_piece_eq_bot hn)]
    exact Submodule.mem_top⟩
  invFun x := (G.rightHeadCoordinate hn).symm x.val
  left_inv s := (G.rightHeadCoordinate hn).symm_apply_apply s
  right_inv x := Subtype.ext ((G.rightHeadCoordinate hn).apply_symm_apply x.val)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' b s := Subtype.ext (G.rightHeadCoordinate_mul hn s b.unop)

@[simp] theorem baseGenerator_val (s : S₀) :
    (baseGenerator G hn s).val = G.rightHeadCoordinate hn s := (rfl)

@[simp] theorem baseGenerator_symm_apply (x : W₀) :
    (baseGenerator G hn).symm x = (G.rightHeadCoordinate hn).symm x.val := (rfl)

/-- Absorb the initial coefficient into a single letter, preserving the right action. -/
def oneWord : BalancedTensorProduct k S₀ W₀ V ≃ₗ[S₀ᵐᵒᵖ] V := by
  let f := (baseGenerator G hn).symm.restrictScalars k
  let g := LinearEquiv.refl k V
  have hf : ∀ (s : S₀) x, f (op s • x) = op s • f x :=
    fun s x => (baseGenerator G hn).symm.map_smul (op s) x
  let e := BalancedTensorProduct.congr (A := S₀) (M := W₀) (M' := S₀) f g hf (fun _ _ => rfl)
  refine (e.trans (lid k S₀ V)).toAddEquiv.toLinearEquiv fun b z => ?_
  exact (congrArg (lid k S₀ V) (congr_smul_right S₀ᵐᵒᵖ
    (A := S₀) (M := W₀) (M' := S₀) f g hf (fun _ _ => rfl) (fun _ _ => rfl) b z)).trans
      (lid_smul_right k S₀ V S₀ᵐᵒᵖ b (e z))

/-- The coefficient acts on the left of the first letter. -/
@[simp] theorem oneWord_tmul (x : W₀) (v : V) :
    oneWord G hn (tmul k S₀ x v) = (baseGenerator G hn).symm x • v := by
  exact (congrArg (lid k S₀ V) (congr_tmul (A := S₀) (M := W₀) (M' := S₀)
    ((baseGenerator G hn).symm.restrictScalars k) (LinearEquiv.refl k V)
    (fun s y => (baseGenerator G hn).symm.map_smul (op s) y) (fun _ _ => rfl) x v)).trans
      (lid_tmul k S₀ V _ v)

/-- A bare letter corresponds to the unit coefficient tensored with that letter. -/
@[simp] theorem oneWord_symm_apply (v : V) :
    (oneWord G hn).symm v = tmul k S₀ (baseGenerator G hn 1) v := by
  rw [LinearEquiv.symm_apply_eq, oneWord_tmul, LinearEquiv.symm_apply_apply, one_smul]

end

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

/-- Multiplication on the left by a dual letter uses ordered evaluation on the last-letter
inclusion. On a tensor `w ⊗ v`, the value is `ψ (φ w • v)`. -/
theorem functionalProduct_letter (p : ℕ) (ψ : BimoduleRightDual S₀ V) (φ : generatorDual G h p)
    (x : (T (p + 1)).generators G) :
    functionalProduct G h p 1 (ψ.comp (oneGenerator G h).toLinearMap) φ x =
      BimoduleRightDual.tensorMap k S₀ ((T p).generators G) V (tmul k S₀ ψ φ)
        (lastLetter G h p x) := by
  rw [functionalProduct_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    oneGenerator_apply, lastLetter_liftGenerators]
  -- At stage zero the generator module is the degree-zero piece of the head.
  -- Use this carrier explicitly so the one-letter formula applies to the tensor map.
  let f : (T p).generators G →ₗ[S₀ᵐᵒᵖ] W₀ := liftGenerators G h p 0 φ
  have hf (w : (T p).generators G) :
      (baseGenerator G h.piece_eq_bot_of_neg).symm (f w) = φ w := by
    rw [baseGenerator_symm_apply]
    have hv := liftGenerators_val G h p 0 φ w
    rw [liftRepresentative_zero] at hv
    exact (G.rightHeadCoordinate h.piece_eq_bot_of_neg).symm_apply_eq.mpr
      (hv.trans (representativeEquiv_apply_val G h p φ w))
  have he (z : BalancedTensorProduct k S₀ ((T p).generators G) V) :
      ψ (oneWord G h.piece_eq_bot_of_neg (rTensor k V f z)) =
        BimoduleRightDual.tensorMap k S₀ ((T p).generators G) V (tmul k S₀ ψ φ) z := by
    induction z using BalancedTensorProduct.induction_on with
    | ht w v => rw [rTensor_tmul, oneWord_tmul, hf, BimoduleRightDual.tensorMap_tmul_tmul]
    | ha a b ha hb => simp only [map_add, ha, hb]
  exact he (lastLetter G h p x)

end TauCeti.InternalGrading.RightInduced
