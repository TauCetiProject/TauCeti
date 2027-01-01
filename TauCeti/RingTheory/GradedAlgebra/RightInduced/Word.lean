/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Lift
public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Strand

/-!
# Changing the initial coefficient of a tensor word

A right-linear map of coefficients acts on a word by retaining the letters on the right.
The lift between induced modules acts this way on every homogeneous suffix. This is the
one-step calculation used when restricting iterated lifts to syzygies.

Adapted from the unpublished KoszulInducedPrefix by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open CategoryTheory GradedModuleCat BalancedTensorProduct
open scoped DegreeZeroRight

universe w u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

local notation "S₀" => G.piece 0
local notation "V" => G.piece 1

/-- On a suffix of weight `i`, the lift tensors the map on generators with the identity. -/
theorem liftCover_inclusion {N M : GradedModuleCat.{max u w} G.opposite.piece}
    (d e p : ℤ) (he : d - p = e) (f : N ⟶ M.shiftObj p) (i : ℤ)
    (z : BalancedTensorProduct k S₀ (rightPiece G N d) (G.piece i)) :
    (liftCover G d e p he f).hom (inclusion G (rightPiece G N d) i z) =
      inclusion G (rightPiece G M e) i (rTensor k (G.piece i) (rightPieceMap G d e p he f) z) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht w a => rw [inclusion_tmul, liftCover_tmul, rTensor_tmul, inclusion_tmul]
  | ha x y hx hy => simp only [map_add, hx, hy]

variable {B D : Coefficient k (G.piece 0)}

/-- Change the initial coefficient and leave all the letters in place. -/
def wordMap (a : B.space →ₗ[S₀ᵐᵒᵖ] D.space) :
    (q : ℕ) → (word G B q).space →ₗ[S₀ᵐᵒᵖ] (word G D q).space
  | 0 => a
  | q + 1 => rTensorRight k V S₀ᵐᵒᵖ (wordMap a q)

variable (a : B.space →ₗ[(G.piece 0)ᵐᵒᵖ] D.space)

@[simp] theorem wordMap_zero (x : B.space) : wordMap G a 0 x = a x := (rfl)

/-- At a successor length the last letter is unchanged. -/
theorem wordMap_succ (q : ℕ) (z : (word G B (q + 1)).space) :
    wordMap G a (q + 1) z = rTensor k V (wordMap G a q) z :=
  rTensorRight_apply k V S₀ᵐᵒᵖ (wordMap G a q) z

@[simp] theorem wordMap_tmul (q : ℕ) (w : (word G B q).space) (v : V) :
    wordMap G a (q + 1) (tmul k S₀ w v) = tmul k S₀ (wordMap G a q w) v := by
  exact (wordMap_succ G a q (tmul k S₀ w v)).trans (rTensor_tmul (wordMap G a q) w v)

/-- The identity on coefficients retains the whole word. -/
@[simp] theorem wordMap_id (B : Coefficient k S₀) (q : ℕ) :
    wordMap G (B := B) (D := B) LinearMap.id q = LinearMap.id := by
  induction q with
  | zero => exact LinearMap.ext (wordMap_zero G (B := B) (D := B) LinearMap.id)
  | succ q ih =>
    apply LinearMap.ext
    intro w
    rw [wordMap_succ, ih]
    exact LinearMap.congr_fun (rTensor_id (M := (word G B q).space) (A := S₀)
      (k := k) (N := V)) w

/-- Successive changes of coefficient compose in the original order. -/
theorem wordMap_comp {E : Coefficient k S₀} (b : D.space →ₗ[S₀ᵐᵒᵖ] E.space) (q : ℕ) :
    wordMap G (B := B) (D := E) (b.comp a) q =
      (wordMap G b q).comp (wordMap G a q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    apply LinearMap.ext
    intro w
    rw [LinearMap.comp_apply, wordMap_succ, wordMap_succ, wordMap_succ, ih]
    exact LinearMap.congr_fun (rTensor_comp (k := k) (N := V) (wordMap G a q) (wordMap G b q)) w

end TauCeti.InternalGrading.RightInduced
