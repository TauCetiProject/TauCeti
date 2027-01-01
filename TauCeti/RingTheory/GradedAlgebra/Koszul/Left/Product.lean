/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Left.Shift

/-!
# The normalized Yoneda product under transport to the left head

Two diagonal extension classes compose after an internal shift of the second
class and a final identification of the iterated shift. Both operations commute
with transfer along the ordinary double opposite.

Adapted from the unpublished `KoszulLeftProduct.lean` by The Tau Ceti contributors
(Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public noncomputable section

namespace TauCeti.InternalGrading

open CategoryTheory CategoryTheory.Abelian GradedModuleCat

universe w w' u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [GradedAlgebra G.piece]

local notation "H₂" => InternalGrading.rightAugmentationModule G.opposite
local notation "GG" => G.opposite.opposite
local notation "F₀" => leftDoubleEquivalence G

variable [h₂ : HasExt.{w} (GradedModuleCat.{u} G.opposite.opposite.piece)]
  [h₀ : HasExt.{w'} (GradedModuleCat.{u} G.piece)]
variable (p q : ℕ)
local notation "P" => shiftFunctor (𝒜 := (InternalGrading.piece GG)) (p : ℤ)
local notation "Q" => shiftFunctor (𝒜 := G.piece) (p : ℤ)

include h₂ h₀

/-- The shifted and normalized second Yoneda factor transports to the shifted and normalized
factor on the actual left head. -/
theorem leftDouble_factor (y : Ext.{w} H₂ ((H₂).shiftObj q) q) :
    leftDoubleShiftExt G p (p + q : ℕ) q
        ((y.mapExactFunctor P).comp (Ext.mk₀ (RightInduced.totalShift G.opposite p q).hom)
          (add_zero q)) =
      ((leftDoubleExt G q q y).mapExactFunctor Q).comp
        (Ext.mk₀ (leftTotalShift G p q).hom) (add_zero q) := by
  rw [leftDoubleShiftExt_apply, leftDoubleExt_apply, Functor.mapExactFunctor_extAddEquivOfIso,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  have hs := leftDoubleShift_mapExt G (p : ℤ) y
  let a := leftDoubleShift G p H₂
  let b := leftDoubleShift G p ((H₂).shiftObj q)
  let s := (Q).mapIso (leftDoubleHead G)
  let t := (Q).mapIso (leftDoubleShiftHead G q)
  have hc := leftDoubleHead_totalShift G p q
  rw [leftDoubleShiftHead_eq G p]
  exact (extAddEquivOfIso_comp_mk₀_of_comm a b s t (leftDoubleShiftHead G (p + q : ℕ))
    ((y.mapExactFunctor P : Ext.{w} _ _ q).mapExactFunctor (F₀).functor)
    ((F₀).functor.map (RightInduced.totalShift G.opposite p q).hom)
    (leftTotalShift G p q).hom hc).trans
      (congrArg (fun z : Ext.{w'} _ _ q => (extAddEquivOfIso s t q z).comp
        (Ext.mk₀ (leftTotalShift G p q).hom) (add_zero q)) hs)

/-- The diagonal comparison carries the normalized right Yoneda composition for the
opposite algebra to the actual normalized left Yoneda composition in every pair of degrees. -/
theorem leftDouble_product (x : Ext.{w} H₂ ((H₂).shiftObj p) p)
    (y : Ext.{w} H₂ ((H₂).shiftObj q) q) :
    leftDoubleExt G (p + q : ℕ) (p + q)
        ((x.comp (y.mapExactFunctor P) rfl).comp
          (Ext.mk₀ (RightInduced.totalShift G.opposite p q).hom) (add_zero _)) =
      ((leftDoubleExt G p p x).comp ((leftDoubleExt G q q y).mapExactFunctor Q)
        rfl).comp (Ext.mk₀ (leftTotalShift G p q).hom) (add_zero _) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    leftDoubleExt_comp, leftDouble_factor]

end TauCeti.InternalGrading
