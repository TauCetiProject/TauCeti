/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Ext.Opposite
public import TauCeti.Algebra.Category.GradedModuleCat.Shift.Nat
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Left.Ext

/-!
# The normalized Yoneda product under transport to the left head

Two extension classes of degrees `n` and `m` with target shifts `p` and `q` compose
after shifting the second class by `p`. The resulting class has degree `n + m`
and shift `p + q`. Both this shift and its normalization commute with transfer
along the ordinary double opposite, including the diagonal case `n = p`, `m = q`.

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
local notation "H₀" => leftAugmentationModule G
local notation "GG" => G.opposite.opposite
local notation "F₀" => leftDoubleEquivalence G

/-- Conjugation of the double-opposite head commutes with addition of internal shifts. -/
theorem leftDoubleHead_totalShift (p q : ℕ) :
    (F₀).functor.map (totalShift H₂ p q).hom ≫
      (leftDoubleShiftHead G (p + q : ℕ)).hom =
    (leftDoubleShift G p ((H₂).shiftObj q)).hom ≫
      (shiftFunctor p).map (leftDoubleShiftHead G q).hom ≫ (totalShift H₀ p q).hom := by
  apply GradedModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [leftDoubleShiftHead_eq, Iso.trans_hom, Functor.mapIso_hom, GradedModuleCat.hom_comp,
    LinearMap.comp_apply, hom_shiftFunctor_map]
  let f := (leftDoubleHead G).hom.hom
  have hm := (restrictScalars_map_hom_apply (AlgEquiv.opOp k A).toAlgHom
    (map_mem_of_algEquiv (doubleOp_mem G))
    (totalShift H₂ p q).hom x).trans
    (totalShift_apply H₂ p q x)
  have hl := (leftDoubleShift_apply G (p + q : ℕ) H₂ _).trans hm
  have hr := (leftDoubleShift_apply G q H₂ _).trans
    (leftDoubleShift_apply G p ((H₂).shiftObj q) x)
  exact (congrArg f hl).trans ((totalShift_apply H₀ p q _).trans (congrArg f hr)).symm

variable [h₂ : HasExt.{w} (GradedModuleCat.{u} G.opposite.opposite.piece)]
  [h₀ : HasExt.{w'} (GradedModuleCat.{u} G.piece)]
variable (p q : ℕ)
local notation "P" => shiftFunctor (𝒜 := (InternalGrading.piece GG)) (p : ℤ)
local notation "Q" => shiftFunctor (𝒜 := G.piece) (p : ℤ)

include h₂ h₀

/-- The shifted and normalized second Yoneda factor transports to the shifted and normalized
factor on the actual left head. -/
theorem leftDouble_factor {m : ℕ} (y : Ext.{w} H₂ ((H₂).shiftObj q) m) :
    leftDoubleShiftExt G p (p + q : ℕ) m
        ((y.mapExactFunctor P).comp (Ext.mk₀ (totalShift H₂ p q).hom)
          (add_zero m)) =
      ((leftDoubleExt G q m y).mapExactFunctor Q).comp
        (Ext.mk₀ (totalShift H₀ p q).hom) (add_zero m) := by
  rw [leftDoubleShiftExt_apply, leftDoubleExt_apply, Functor.mapExactFunctor_extAddEquivOfIso,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  have hs := leftDoubleShift_mapExt G (p : ℤ) y
  let a := leftDoubleShift G p H₂
  let b := leftDoubleShift G p ((H₂).shiftObj q)
  let s := (Q).mapIso (leftDoubleHead G)
  let t := (Q).mapIso (leftDoubleShiftHead G q)
  have hc := leftDoubleHead_totalShift G p q
  rw [leftDoubleShiftHead_eq G p]
  exact (a.extAddEquivOfIso_comp_mk₀_of_comm b s t (leftDoubleShiftHead G (p + q : ℕ))
    ((y.mapExactFunctor P : Ext.{w} _ _ m).mapExactFunctor (F₀).functor)
    ((F₀).functor.map (totalShift H₂ p q).hom)
    (totalShift H₀ p q).hom hc).trans
      (congrArg (fun z : Ext.{w'} _ _ m => (extAddEquivOfIso s t m z).comp
        (Ext.mk₀ (totalShift H₀ p q).hom) (add_zero m)) hs)

/-- Transport preserves normalized Yoneda products in all homological degrees.
The first class acts first, and its internal shift is applied to the second class. -/
theorem leftDouble_product {n m : ℕ} (x : Ext.{w} H₂ ((H₂).shiftObj p) n)
    (y : Ext.{w} H₂ ((H₂).shiftObj q) m) :
    leftDoubleExt G (p + q : ℕ) (n + m)
        ((x.comp (y.mapExactFunctor P) rfl).comp
          (Ext.mk₀ (totalShift H₂ p q).hom) (add_zero _)) =
      ((leftDoubleExt G p n x).comp ((leftDoubleExt G q m y).mapExactFunctor Q)
        rfl).comp (Ext.mk₀ (totalShift H₀ p q).hom) (add_zero _) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    leftDoubleExt_comp, leftDouble_factor]

end TauCeti.InternalGrading
