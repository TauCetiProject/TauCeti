/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Topology.Constructions

/-!
# Open topological cone

`TauCeti.OpenCone X` is the topological pushout that identifies the height-zero slice of
`X × NNReal` with an explicit apex. The radial coordinate has no upper endpoint. This
construction gives an apex even when `X` is empty. Maps out of the cone are determined by
their values on the apex and the rays.

See Ayala, Francis and Tanaka, *Local structures on stratified spaces*, Definition 2.1.14.
-/

public section

open CategoryTheory CategoryTheory.Limits.Types TopologicalSpace Topology

namespace TauCeti

private def openConeZeroSection (X : Type u) : X ⟶ (X × NNReal) :=
  TypeCat.ofHom fun q ↦ (q, 0)

private def openConeApexMap (X : Type u) : X ⟶ PUnit.{u + 1} :=
  TypeCat.ofHom fun _ ↦ PUnit.unit

private instance (X : Type u) : Mono (openConeZeroSection X) :=
  (mono_iff_injective _).mpr fun _ _ h ↦ congrArg Prod.fst h

/-- The **open topological cone** over `X`, obtained from `(X × NNReal) ⊕ PUnit` by
collapsing all height-zero points `(q, 0)` to the explicit apex. (When `X` is empty, the
cone consists of the apex alone.) -/
def OpenCone (X : Type u) : Type u := Pushout (openConeZeroSection X) (openConeApexMap X)

namespace OpenCone

variable (X : Type u)

/-- The apex of the open topological cone `OpenCone X`. -/
def apex : OpenCone X := Pushout.inr (openConeZeroSection X) (openConeApexMap X) PUnit.unit

/-- The point of `OpenCone X` at base `q : X` and height `r : NNReal`. -/
def mk (q : X) (r : NNReal) : OpenCone X := Pushout.inl (openConeZeroSection X) (openConeApexMap X)
  (q, r)

/-- Every height-zero point in `OpenCone X` equals the apex. -/
@[simp] theorem mk_zero (q : X) : mk X q 0 = apex X :=
  types_congr_hom (Pushout.condition (openConeZeroSection X) (openConeApexMap X)) q

/-- Every point of `OpenCone X` is either `apex` or `mk q r` with `0 < r`. -/
theorem eq_apex_or_exists_pos (x : OpenCone X) :
    x = apex X ∨ ∃ (q : X) (r : NNReal), 0 < r ∧ x = mk X q r := by
  induction x using Quot.ind with
  | mk y =>
    cases y with
    | inr u => exact Or.inl rfl
    | inl qr =>
      rcases qr with ⟨q, r⟩
      rcases eq_zero_or_pos r with rfl | hpos
      · exact Or.inl (mk_zero X q)
      · exact Or.inr ⟨q, r, hpos, rfl⟩

/-- Universal property of `OpenCone X` on sets. -/
def lift {Z : Sort*} (z₀ : Z) (g : X → NNReal → Z) (hg : ∀ q, g q 0 = z₀) :
    OpenCone X → Z :=
  Quot.lift (Sum.elim (fun qr ↦ g qr.1 qr.2) (fun _ ↦ z₀)) fun _ _ h ↦ by
    cases h with
    | inl_inr q => exact hg q

/-- Evaluating `OpenCone.lift` at the apex. -/
@[simp] theorem lift_apex {Z : Sort*} (z₀ : Z) (g : X → NNReal → Z)
    (hg : ∀ q, g q 0 = z₀) : lift X z₀ g hg (apex X) = z₀ := by rfl

/-- Evaluating `OpenCone.lift` on a cone ray `mk q r`. -/
@[simp] theorem lift_mk {Z : Sort*} (z₀ : Z) (g : X → NNReal → Z)
    (hg : ∀ q, g q 0 = z₀) (q : X) (r : NNReal) :
    lift X z₀ g hg (mk X q r) = g q r := by rfl

/-- A point on a cone ray equals the apex exactly at height zero. -/
@[simp] theorem mk_eq_apex_iff (q : X) (r : NNReal) : mk X q r = apex X ↔ r = 0 := by
  refine (Pushout.inl_eq_inr_iff (openConeZeroSection X) (openConeApexMap X)
    (q, r) PUnit.unit).trans ?_
  exact ⟨fun ⟨_, h, _⟩ ↦ (congrArg Prod.snd h).symm, fun h ↦ ⟨q, by rw [h]; rfl, rfl⟩⟩

/-- Two points on cone rays agree when both heights vanish, or both bases and heights agree. -/
theorem mk_eq_mk_iff (q q' : X) (r r' : NNReal) :
    mk X q r = mk X q' r' ↔ (r = 0 ∧ r' = 0) ∨ (q = q' ∧ r = r') := by
  refine (Pushout.quot_mk_eq_iff (openConeZeroSection X) (openConeApexMap X)
    (.inl (q, r)) (.inl (q', r'))).trans ?_
  simp [openConeZeroSection, openConeApexMap, or_comm]

/-- Extensionality for functions out of `OpenCone X`. -/
theorem hom_ext {Z : Sort*} {f g : OpenCone X → Z}
    (ha : f (apex X) = g (apex X)) (hm : ∀ q r, f (mk X q r) = g (mk X q r)) : f = g := by
  funext x
  induction x using Quot.ind with
  | mk y =>
    cases y with
    | inl qr => exact hm qr.1 qr.2
    | inr _ => exact ha

variable [TopologicalSpace X]

/-- Quotient topology on `OpenCone X` coinduced from `PUnit ⊕ (X × NNReal)`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (OpenCone X) :=
  coinduced (Sum.elim (fun _ : PUnit.{u + 1} ↦ apex X)
    (fun qr : X × NNReal ↦ mk X qr.1 qr.2)) inferInstance

/-- The quotient map `PUnit ⊕ (X × NNReal) → OpenCone X`. -/
theorem isQuotientMap_sumElim_apex_mk :
    IsQuotientMap (Sum.elim (fun _ : PUnit.{u + 1} ↦ apex X)
      (fun qr : X × NNReal ↦ mk X qr.1 qr.2)) :=
  { isCoinducing := ⟨rfl⟩
    surjective := fun x ↦ by
      induction x using Quot.ind with
      | mk y =>
        cases y with
        | inl qr => exact ⟨Sum.inr qr, rfl⟩
        | inr u => exact ⟨Sum.inl u, rfl⟩ }

/-- A map out of `OpenCone X` is continuous iff `q, r ↦ f (mk q r)` is continuous. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : OpenCone X → Z} :
    Continuous f ↔ Continuous (fun qr : X × NNReal ↦ f (mk X qr.1 qr.2)) := by
  rw [(isQuotientMap_sumElim_apex_mk X).continuous_iff, continuous_sum_dom]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨continuous_of_discreteTopology, h⟩⟩

/-- The cone ray map `(q, r) ↦ mk X q r` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mk : Continuous (fun qr : X × NNReal ↦ mk X qr.1 qr.2) :=
  (continuous_iff X).mp continuous_id

/-- Universal property of `OpenCone X` for continuous maps. -/
noncomputable def desc {Z : Type*} [TopologicalSpace Z] (z₀ : Z)
    (g : C(X × NNReal, Z)) (hg : ∀ q, g (q, 0) = z₀) : C(OpenCone X, Z) where
  toFun := lift X z₀ (fun q r ↦ g (q, r)) hg
  continuous_toFun := (continuous_iff X).mpr g.continuous

/-- Evaluating `OpenCone.desc` at the apex. -/
@[simp] theorem desc_apex {Z : Type*} [TopologicalSpace Z] (z₀ : Z)
    (g : C(X × NNReal, Z)) (hg : ∀ q, g (q, 0) = z₀) :
    desc X z₀ g hg (apex X) = z₀ := by rfl

/-- Evaluating `OpenCone.desc` on a cone ray `mk q r`. -/
@[simp] theorem desc_mk {Z : Type*} [TopologicalSpace Z] (z₀ : Z)
    (g : C(X × NNReal, Z)) (hg : ∀ q, g (q, 0) = z₀) (q : X)
    (r : NNReal) : desc X z₀ g hg (mk X q r) = g (q, r) := by rfl

/-- Extensionality for bundled continuous maps out of `OpenCone X`. -/
theorem continuousMap_ext {Z : Type*} [TopologicalSpace Z] {f g : C(OpenCone X, Z)}
    (ha : f (apex X) = g (apex X)) (hm : ∀ q r, f (mk X q r) = g (mk X q r)) : f = g :=
  DFunLike.coe_injective (hom_ext X ha hm)

end OpenCone

end TauCeti
