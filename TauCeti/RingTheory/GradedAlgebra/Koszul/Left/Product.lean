/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Ext.Opposite
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Left.Ext

/-!
# The normalized Yoneda product under transport to the left head

Two extension classes of degrees `n` and `m` with target shifts `p` and `q` compose
after shifting the second class by `p`. The resulting class has degree `n + m`
and shift `r = q + p` for arbitrary integer shifts. Both this shift and its normalization
commute with transfer along the ordinary double opposite, including the diagonal case
`n = p`, `m = q`.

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
theorem leftDoubleHead_totalShift (p q r : ℤ) (h : q + p = r) :
    (F₀).functor.map (totalShift H₂ p q r h).hom ≫
      (leftDoubleShiftHead G r).hom =
    (leftDoubleShift G p ((H₂).shiftObj q)).hom ≫
      (shiftFunctor p).map (leftDoubleShiftHead G q).hom ≫ (totalShift H₀ p q r h).hom := by
  apply GradedModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [GradedModuleCat.hom_comp, LinearMap.comp_apply, hom_shiftFunctor_map]
  have hm := (restrictScalars_map_hom_apply (AlgEquiv.opOp k A).toAlgHom
    (map_mem_of_algEquiv (opOp_mem_opposite_opposite_piece_iff G))
    (totalShift H₂ p q r h).hom x).trans (totalShift_apply H₂ p q r h x)
  refine (leftDoubleShiftHead_hom_apply G r _).trans ?_
  refine (congrArg (leftDoubleHead G).hom.hom hm).trans ?_
  symm
  refine (totalShift_apply H₀ p q r h _).trans ?_
  refine (leftDoubleShiftHead_hom_apply G q _).trans ?_
  exact congrArg (leftDoubleHead G).hom.hom (leftDoubleShift_apply G p ((H₂).shiftObj q) x)

variable [h₂ : HasExt.{w} (GradedModuleCat.{u} G.opposite.opposite.piece)]
  [h₀ : HasExt.{w'} (GradedModuleCat.{u} G.piece)]
variable (p q r : ℤ) (h : q + p = r)
local notation "P" => shiftFunctor (𝒜 := (InternalGrading.piece GG)) p
local notation "Q" => shiftFunctor (𝒜 := G.piece) p

include h₂ h₀

/-- The shifted and normalized second Yoneda factor transports to the shifted and normalized
factor on the actual left head. -/
theorem leftDouble_factor {m : ℕ} (y : Ext.{w} H₂ ((H₂).shiftObj q) m) :
    leftDoubleShiftExt G p r m
        ((y.mapExactFunctor P).comp (Ext.mk₀ (totalShift H₂ p q r h).hom)
          (add_zero m)) =
      ((leftDoubleExt G q m y).mapExactFunctor Q).comp
        (Ext.mk₀ (totalShift H₀ p q r h).hom) (add_zero m) := by
  rw [leftDoubleShiftExt_apply, leftDoubleExt_apply, Functor.mapExactFunctor_extAddEquivOfIso,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  have hs := leftDoubleShift_mapExt G p y
  let a := leftDoubleShift G p H₂
  let b := leftDoubleShift G p ((H₂).shiftObj q)
  let s := (Q).mapIso (leftDoubleHead G)
  let t := (Q).mapIso (leftDoubleShiftHead G q)
  have hc := leftDoubleHead_totalShift G p q r h
  rw [leftDoubleShiftHead_eq G p]
  exact (a.extAddEquivOfIso_comp_mk₀_of_comm b s t (leftDoubleShiftHead G r)
    ((y.mapExactFunctor P : Ext.{w} _ _ m).mapExactFunctor (F₀).functor)
    ((F₀).functor.map (totalShift H₂ p q r h).hom)
    (totalShift H₀ p q r h).hom hc).trans
      (congrArg (fun z : Ext.{w'} _ _ m => (extAddEquivOfIso s t m z).comp
        (Ext.mk₀ (totalShift H₀ p q r h).hom) (add_zero m)) hs)

/-- Transport preserves normalized Yoneda products in all homological degrees.
The first class acts first, and its internal shift is applied to the second class. -/
theorem leftDouble_product {n m : ℕ} (x : Ext.{w} H₂ ((H₂).shiftObj p) n)
    (y : Ext.{w} H₂ ((H₂).shiftObj q) m) :
    leftDoubleExt G r (n + m)
        ((x.comp (y.mapExactFunctor P) rfl).comp
          (Ext.mk₀ (totalShift H₂ p q r h).hom) (add_zero _)) =
      ((leftDoubleExt G p n x).comp ((leftDoubleExt G q m y).mapExactFunctor Q)
        rfl).comp (Ext.mk₀ (totalShift H₀ p q r h).hom) (add_zero _) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    leftDoubleExt_comp, leftDouble_factor G p q r h]

end TauCeti.InternalGrading
