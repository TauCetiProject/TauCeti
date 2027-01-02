/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Basic

/-!
# Changing the initial coefficient of a tensor word

A right-linear map of coefficients acts on a word by retaining the letters on the right.
This is the one-step calculation used when restricting iterated lifts to syzygies.

Adapted from the unpublished KoszulInducedWords and KoszulInducedPrefix by
The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open BalancedTensorProduct
open scoped DegreeZeroRight

universe u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

local notation "S₀" => G.piece 0
local notation "V" => G.piece 1

/-- A right coefficient module for iterated balanced tensoring over degree zero. -/
structure Coefficient (k : Type v) (S : Type u) [CommRing k] [Ring S] [Algebra k S] where
  /-- Ground module. -/
  space : ModuleCat.{u} k
  /-- Right scalar action. -/
  [right : Module Sᵐᵒᵖ space]
  /-- Ground scalars restrict along the base. -/
  [tower : IsScalarTower k Sᵐᵒᵖ space]

attribute [instance] Coefficient.right Coefficient.tower

/-- Use a right module with its existing ground scalar action as the initial coefficient. -/
abbrev Coefficient.of (k : Type v) (S M : Type u) [CommRing k] [Ring S] [Algebra k S]
    [AddCommGroup M] [Module k M] [Module Sᵐᵒᵖ M] [IsScalarTower k Sᵐᵒᵖ M] : Coefficient k S where
  space := ModuleCat.of k M
  right := inferInstanceAs (Module Sᵐᵒᵖ M)
  tower := inferInstanceAs (IsScalarTower k Sᵐᵒᵖ M)

/-- Transport a word along an equality of its coefficient modules. -/
def Coefficient.cast {S : Type u} [Ring S] [Algebra k S] {B D : Coefficient k S} (e : B = D) :
    B.space ≃ₗ[Sᵐᵒᵖ] D.space := by
  subst D
  exact LinearEquiv.refl _ _

@[simp] theorem Coefficient.cast_refl {S : Type u} [Ring S] [Algebra k S]
    (B : Coefficient k S) : Coefficient.cast (rfl : B = B) = LinearEquiv.refl _ _ := (rfl)

/-- Append a single letter on the right. -/
abbrev snocLetter (B : Coefficient k S₀) : Coefficient k S₀ :=
  Coefficient.of k S₀ (BalancedTensorProduct k S₀ B.space V)

-- The successor must reduce in types to a balanced tensor product for the face maps.
/-- An ordinary tensor word, with a coefficient at the left endpoint. -/
@[expose] def word (B : Coefficient k S₀) : ℕ → Coefficient k S₀
  | 0 => B
  | n + 1 => snocLetter G (word B n)

/-- Appending two blocks of letters gives the word of their total length. -/
theorem word_add (B : Coefficient k S₀) (p q : ℕ) :
    word G (word G B p) q = word G B (p + q) := by
  induction q with
  | zero => rfl
  | succ q ih => exact congrArg (snocLetter G) ih

variable {B D : Coefficient k (G.piece 0)}

/-- Transport after appending a letter changes only the initial coefficient. -/
theorem cast_snocLetter (e : B = D) (x : (snocLetter G B).space) :
    Coefficient.cast (congrArg (snocLetter G) e) x =
      rTensor k V (Coefficient.cast e).toLinearMap x := by
  subst D
  rw [Coefficient.cast_refl, Coefficient.cast_refl, LinearEquiv.refl_apply]
  exact (LinearMap.congr_fun (rTensor_id (M := B.space) (A := S₀) (k := k) (N := V)) x).symm

/-- Change the initial coefficient and leave all the letters in place. -/
def wordMap (a : B.space →ₗ[S₀ᵐᵒᵖ] D.space) :
    (q : ℕ) → (word G B q).space →ₗ[S₀ᵐᵒᵖ] (word G D q).space
  | 0 => a
  | q + 1 => rTensorRight k V S₀ᵐᵒᵖ (wordMap a q)

variable (a : B.space →ₗ[(G.piece 0)ᵐᵒᵖ] D.space)

@[simp] theorem wordMap_zero (x : B.space) : wordMap G a 0 x = a x := (rfl)

/-- The successor map is right tensoring with the final letter module. -/
theorem wordMap_succ_eq (q : ℕ) :
    wordMap G a (q + 1) = rTensorRight k V S₀ᵐᵒᵖ (wordMap G a q) := (rfl)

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

/-- Dependence on the coefficient map is linear over the ground ring. -/
def wordMapₗ (q : ℕ) :
    (B.space →ₗ[S₀ᵐᵒᵖ] D.space) →ₗ[k] (word G B q).space →ₗ[S₀ᵐᵒᵖ] (word G D q).space where
  toFun f := wordMap G f q
  map_add' f g := by
    induction q with
    | zero => rfl
    | succ q ih =>
      apply LinearMap.restrictScalars_injective k
      refine BalancedTensorProduct.hom_ext (M := (word G B q).space) (N := V) fun x v => ?_
      -- The recursive word at successor length is the displayed balanced tensor product.
      refine (wordMap_tmul G (B := B) (D := D) (f + g) q x v).trans ?_
      rw [ih, LinearMap.add_apply, add_tmul]
      exact congrArg₂ (· + ·) (wordMap_tmul G f q x v).symm (wordMap_tmul G g q x v).symm
  map_smul' c f := by
    induction q with
    | zero => rfl
    | succ q ih =>
      apply LinearMap.restrictScalars_injective k
      refine BalancedTensorProduct.hom_ext (M := (word G B q).space) (N := V) fun x v => ?_
      refine (wordMap_tmul G (B := B) (D := D) (c • f) q x v).trans ?_
      rw [ih, RingHom.id_apply, LinearMap.smul_apply, smul_tmul]
      exact congrArg (c • ·) (wordMap_tmul G f q x v).symm

@[simp] theorem wordMapₗ_apply (q : ℕ) : wordMapₗ G q a = wordMap G a q := (rfl)

end TauCeti.InternalGrading.RightInduced
