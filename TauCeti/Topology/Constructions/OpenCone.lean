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

@[simp] private theorem openConeZeroSection_apply (X : Type u) (q : X) :
    openConeZeroSection X q = (q, 0) := rfl

private def openConeApexMap (X : Type u) : X ⟶ PUnit.{u + 1} :=
  TypeCat.ofHom fun _ ↦ PUnit.unit

private instance (X : Type u) : Mono (openConeZeroSection X) :=
  (mono_iff_injective _).mpr fun _ _ h ↦ by simpa using congrArg Prod.fst h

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

private theorem quot_mk_inl (qr : X × NNReal) :
    Quot.mk (Pushout.Rel (openConeZeroSection X) (openConeApexMap X)) (.inl qr) =
      mk X qr.1 qr.2 := rfl

private theorem quot_mk_inr (u : PUnit.{u + 1}) :
    Quot.mk (Pushout.Rel (openConeZeroSection X) (openConeApexMap X)) (.inr u) = apex X := rfl

/-- Eliminate a cone point by checking the apex and each ray. -/
@[elab_as_elim] protected theorem ind {P : OpenCone X → Prop} (ha : P (apex X))
    (hm : ∀ q r, P (mk X q r)) (x : OpenCone X) : P x := by
  induction x using Quot.ind with
  | mk y =>
    cases y with
    | inr u => rw [quot_mk_inr]; exact ha
    | inl qr => rw [quot_mk_inl]; exact hm _ _

/-- Every point of `OpenCone X` is either `apex` or `mk q r` with `0 < r`. -/
theorem eq_apex_or_exists_pos (x : OpenCone X) :
    x = apex X ∨ ∃ (q : X) (r : NNReal), 0 < r ∧ x = mk X q r := by
  refine OpenCone.ind X (P := fun y ↦ y = apex X ∨ ∃ q r, 0 < r ∧ y = mk X q r)
    (Or.inl rfl) (fun q r ↦ ?_) x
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
    (hg : ∀ q, g q 0 = z₀) : lift X z₀ g hg (apex X) = z₀ := by
  rw [← quot_mk_inr X PUnit.unit]
  rfl

/-- Evaluating `OpenCone.lift` on a cone ray `mk q r`. -/
@[simp] theorem lift_mk {Z : Sort*} (z₀ : Z) (g : X → NNReal → Z)
    (hg : ∀ q, g q 0 = z₀) (q : X) (r : NNReal) :
    lift X z₀ g hg (mk X q r) = g q r := by
  rw [← quot_mk_inl X (q, r)]
  rfl

/-- A point on a cone ray equals the apex exactly at height zero. -/
@[simp] theorem mk_eq_apex_iff (q : X) (r : NNReal) : mk X q r = apex X ↔ r = 0 := by
  refine (Pushout.inl_eq_inr_iff (openConeZeroSection X) (openConeApexMap X)
    (q, r) PUnit.unit).trans ?_
  exact ⟨fun ⟨_, h, _⟩ ↦ (congrArg Prod.snd h).symm, fun h ↦ ⟨q, by simp [h], rfl⟩⟩

@[simp] theorem apex_eq_mk_iff (q : X) (r : NNReal) : apex X = mk X q r ↔ r = 0 :=
  eq_comm.trans (mk_eq_apex_iff X q r)

private theorem rel_inl_iff (q q' : X) (r r' : NNReal) :
    Pushout.Rel' (openConeZeroSection X) (openConeApexMap X)
      (.inl (q, r)) (.inl (q', r')) ↔ (r = 0 ∧ r' = 0) ∨ (q = q' ∧ r = r') := by
  rw [Pushout.inl_rel'_inl_iff]
  simp [openConeApexMap, or_comm]

/-- Two points on cone rays agree when both heights vanish, or both bases and heights agree. -/
@[simp] theorem mk_eq_mk_iff (q q' : X) (r r' : NNReal) :
    mk X q r = mk X q' r' ↔ (r = 0 ∧ r' = 0) ∨ (q = q' ∧ r = r') := by
  refine (Pushout.quot_mk_eq_iff (openConeZeroSection X) (openConeApexMap X)
    (.inl (q, r)) (.inl (q', r'))).trans ?_
  exact rel_inl_iff X q q' r r'

/-- Extensionality for functions out of `OpenCone X`. -/
protected theorem funext {Z : Sort*} {f g : OpenCone X → Z}
    (ha : f (apex X) = g (apex X)) (hm : ∀ q r, f (mk X q r) = g (mk X q r)) : f = g := by
  exact _root_.funext (OpenCone.ind X ha hm)

/-- Apply a function to the base coordinate while preserving height. -/
def map {X : Type u} {Y : Type*} (f : X → Y) : OpenCone X → OpenCone Y :=
  lift X (apex Y) (fun q r ↦ mk Y (f q) r) (fun _ ↦ mk_zero _ _)

@[simp] theorem map_mk {X : Type u} {Y : Type*} (f : X → Y) (q : X) (r : NNReal) :
    map f (mk X q r) = mk Y (f q) r := lift_mk _ _ _ _ _ _

@[simp] theorem map_apex {X : Type u} {Y : Type*} (f : X → Y) :
    map f (apex X) = apex Y := lift_apex _ _ _ _

@[simp] theorem map_id : map (id : X → X) = id :=
  OpenCone.funext X (by simp) (by simp)

theorem map_comp {X Y Z : Type*} (g : Y → Z) (f : X → Y) :
    map (g ∘ f) = map g ∘ map f :=
  OpenCone.funext X (by simp) (by simp)

@[simp] theorem map_map {X Y Z : Type*} (g : Y → Z) (f : X → Y) (x : OpenCone X) :
    map g (map f x) = map (g ∘ f) x := (congrFun (map_comp g f) x).symm

/-- The nonnegative radial coordinate, zero at the apex. -/
def height {X : Type u} : OpenCone X → NNReal :=
  lift X 0 (fun _ r ↦ r) (fun _ ↦ rfl)

@[simp] theorem height_apex : height (apex X) = 0 := lift_apex ..

@[simp] theorem height_mk (q : X) (r : NNReal) : height (mk X q r) = r := lift_mk ..

@[simp] theorem height_map {X Y : Type*} (f : X → Y) (x : OpenCone X) :
    height (map f x) = height x := by
  induction x using OpenCone.ind X <;> simp

/-- Scale each ray by multiplying its height, fixing the apex. -/
noncomputable instance : SMul NNReal (OpenCone X) where
  smul a := lift X (apex X) (fun q r ↦ mk X q (a * r)) (by simp)

@[simp] theorem smul_apex (a : NNReal) : a • apex X = apex X := lift_apex ..

@[simp] theorem smul_mk (a : NNReal) (q : X) (r : NNReal) :
    a • mk X q r = mk X q (a * r) := lift_mk ..

@[simp] theorem height_smul (a : NNReal) (x : OpenCone X) :
    height (a • x) = a * height x := by
  induction x using OpenCone.ind X <;> simp

noncomputable instance : MulAction NNReal (OpenCone X) where
  one_smul x := by induction x using OpenCone.ind X <;> simp
  mul_smul a b x := by induction x using OpenCone.ind X <;> simp [mul_assoc]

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
      induction x using OpenCone.ind X with
      | ha => exact ⟨Sum.inl PUnit.unit, quot_mk_inr X PUnit.unit⟩
      | hm q r => exact ⟨Sum.inr (q, r), quot_mk_inl X (q, r)⟩ }

/-- A map out of `OpenCone X` is continuous iff `q, r ↦ f (mk q r)` is continuous. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : OpenCone X → Z} :
    Continuous f ↔ Continuous (fun qr : X × NNReal ↦ f (mk X qr.1 qr.2)) := by
  rw [(isQuotientMap_sumElim_apex_mk X).continuous_iff, continuous_sum_dom]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨continuous_of_discreteTopology, h⟩⟩

@[continuity, fun_prop]
theorem continuous_height : Continuous (height (X := X)) := by
  rw [continuous_iff]
  simp only [height_mk]
  exact continuous_snd

/-- The cone ray map `(q, r) ↦ mk X q r` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mk : Continuous (fun qr : X × NNReal ↦ mk X qr.1 qr.2) :=
  (continuous_iff X).mp continuous_id

/-- A continuous map on the base induces a continuous map of open cones. -/
noncomputable def mapContinuousMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : C(OpenCone X, OpenCone Y) where
  toFun := map f
  continuous_toFun := by
    rw [continuous_iff]
    simp only [map_mk]
    exact (continuous_mk Y).comp ((f.continuous.comp continuous_fst).prodMk continuous_snd)

@[simp] theorem mapContinuousMap_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : OpenCone X) : mapContinuousMap f x = map f x := (rfl)

@[simp] theorem mapContinuousMap_id :
    mapContinuousMap (ContinuousMap.id X) = ContinuousMap.id (OpenCone X) :=
  ContinuousMap.ext fun x ↦ congrFun (map_id X) x

theorem mapContinuousMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    mapContinuousMap (g.comp f) = (mapContinuousMap g).comp (mapContinuousMap f) :=
  ContinuousMap.ext fun x ↦ congrFun (map_comp g f) x

/-- Universal property of `OpenCone X` for continuous maps. -/
noncomputable def liftContinuousMap {Z : Type*} [TopologicalSpace Z] (z₀ : Z)
    (g : C(X × NNReal, Z)) (hg : ∀ q, g (q, 0) = z₀) : C(OpenCone X, Z) where
  toFun := lift X z₀ (fun q r ↦ g (q, r)) hg
  continuous_toFun := (continuous_iff X).mpr g.continuous

/-- Evaluating `OpenCone.liftContinuousMap` at the apex. -/
@[simp] theorem liftContinuousMap_apex {Z : Type*} [TopologicalSpace Z] (z₀ : Z)
    (g : C(X × NNReal, Z)) (hg : ∀ q, g (q, 0) = z₀) :
    liftContinuousMap X z₀ g hg (apex X) = z₀ :=
  lift_apex X z₀ (fun q r ↦ g (q, r)) hg

/-- Evaluating `OpenCone.liftContinuousMap` on a cone ray `mk q r`. -/
@[simp] theorem liftContinuousMap_mk {Z : Type*} [TopologicalSpace Z] (z₀ : Z)
    (g : C(X × NNReal, Z)) (hg : ∀ q, g (q, 0) = z₀) (q : X)
    (r : NNReal) : liftContinuousMap X z₀ g hg (mk X q r) = g (q, r) :=
  lift_mk X z₀ (fun q r ↦ g (q, r)) hg q r

/-- Extensionality for bundled continuous maps out of `OpenCone X`. -/
theorem continuousMap_ext {Z : Type*} [TopologicalSpace Z] {f g : C(OpenCone X, Z)}
    (ha : f (apex X) = g (apex X)) (hm : ∀ q r, f (mk X q r) = g (mk X q r)) : f = g :=
  DFunLike.coe_injective (OpenCone.funext X ha hm)

end OpenCone

end TauCeti
