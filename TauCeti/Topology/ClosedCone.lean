/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Constructions

/-!
# Closed topological cone

`TauCeti.ClosedCone X` is the quotient of `PUnit ⊕ (X × NNReal)` that identifies the
height-zero slice with the explicit apex. This construction also gives an apex when `X` is
empty. Maps out of the cone are determined by their values on the apex and the rays.
-/

public section

open TopologicalSpace Topology

namespace TauCeti

private inductive ClosedConeRel (X : Type u) :
    PUnit.{u + 1} ⊕ (X × NNReal) → PUnit.{u + 1} ⊕ (X × NNReal) → Prop
  | zero (q : X) : ClosedConeRel X (Sum.inr (q, 0)) (Sum.inl PUnit.unit)

/-- The topological **cone** over `X`, obtained from `PUnit ⊕ (X × NNReal)` by
collapsing all height-zero points `(q, 0)` to the explicit apex. (When `X` is empty, the
cone consists of the apex alone.) -/
def ClosedCone (X : Type u) : Type u := Quot (ClosedConeRel X)

namespace ClosedCone

variable (X : Type u)

/-- The apex of the topological cone `ClosedCone X`. -/
def apex : ClosedCone X := Quot.mk _ (Sum.inl PUnit.unit)

/-- The point of `ClosedCone X` at base `q : X` and height `r : NNReal`. -/
def mk (q : X) (r : NNReal) : ClosedCone X := Quot.mk _ (Sum.inr (q, r))

/-- Every height-zero point in `ClosedCone X` equals the apex. -/
@[simp] theorem mk_zero (q : X) : mk X q 0 = apex X :=
  Quot.sound (ClosedConeRel.zero q)

/-- Every point of `ClosedCone X` is either `apex` or `mk q r` with `0 < r`. -/
theorem eq_apex_or_exists_pos (x : ClosedCone X) :
    x = apex X ∨ ∃ (q : X) (r : NNReal), 0 < r ∧ x = mk X q r := by
  induction x using Quot.ind with
  | mk y =>
    cases y with
    | inl u => exact Or.inl rfl
    | inr qr =>
      rcases eq_zero_or_pos qr.2 with h0 | hpos
      · rw [show qr = (qr.1, 0) from Prod.ext rfl h0]
        exact Or.inl (mk_zero X qr.1)
      · exact Or.inr ⟨qr.1, qr.2, hpos, rfl⟩

/-- Universal property of `ClosedCone X` on sets. -/
def lift {Z : Sort*} (z₀ : Z) (g : X → NNReal → Z) (hg : ∀ q, g q 0 = z₀) :
    ClosedCone X → Z :=
  Quot.lift (Sum.elim (fun _ ↦ z₀) (fun qr ↦ g qr.1 qr.2)) fun _ _ h ↦ by
    cases h with
    | zero q => exact hg q

/-- Evaluating `ClosedCone.lift` at the apex. -/
@[simp] theorem lift_apex {Z : Sort*} (z₀ : Z) (g : X → NNReal → Z)
    (hg : ∀ q, g q 0 = z₀) : lift X z₀ g hg (apex X) = z₀ := by rfl

/-- Evaluating `ClosedCone.lift` on a cone ray `mk q r`. -/
@[simp] theorem lift_mk {Z : Sort*} (z₀ : Z) (g : X → NNReal → Z)
    (hg : ∀ q, g q 0 = z₀) (q : X) (r : NNReal) :
    lift X z₀ g hg (mk X q r) = g q r := by rfl

/-- A point on a cone ray equals the apex exactly at height zero. -/
@[simp] theorem mk_eq_apex_iff (q : X) (r : NNReal) : mk X q r = apex X ↔ r = 0 :=
  ⟨fun h ↦ congrArg (lift X 0 (fun _ r' ↦ r') fun _ ↦ rfl) h, fun h ↦ h ▸ mk_zero X q⟩

/-- Two points on cone rays agree when both heights vanish, or both bases and heights agree. -/
theorem mk_eq_mk_iff (q q' : X) (r r' : NNReal) :
    mk X q r = mk X q' r' ↔ (r = 0 ∧ r' = 0) ∨ (q = q' ∧ r = r') := by
  classical
  constructor
  · intro h
    have hr : r = r' := congrArg (lift X 0 (fun _ t ↦ t) fun _ ↦ rfl) h
    subst r'
    by_cases h0 : r = 0
    · exact Or.inl ⟨h0, h0⟩
    · have hq := congrArg (lift X none (fun x t ↦ if t = 0 then none else some x)
        (fun _ ↦ ite_eq_left rfl)) h
      rw [lift_mk, lift_mk, ite_eq_right h0, ite_eq_right h0, Option.some.injEq] at hq
      exact Or.inr ⟨hq, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp
    · rfl

/-- Extensionality for functions out of `ClosedCone X`. -/
theorem hom_ext {Z : Sort*} {f g : ClosedCone X → Z}
    (ha : f (apex X) = g (apex X)) (hm : ∀ q r, f (mk X q r) = g (mk X q r)) : f = g := by
  funext x
  induction x using Quot.ind with
  | mk y =>
    cases y with
    | inl _ => exact ha
    | inr qr => exact hm qr.1 qr.2

variable [TopologicalSpace X]

/-- Quotient topology on `ClosedCone X` coinduced from `PUnit ⊕ (X × NNReal)`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (ClosedCone X) :=
  coinduced (Sum.elim (fun _ : PUnit.{u + 1} ↦ apex X)
    (fun qr : X × NNReal ↦ mk X qr.1 qr.2)) inferInstance

/-- The quotient map `PUnit ⊕ (X × NNReal) → ClosedCone X`. -/
theorem isQuotientMap_mk :
    IsQuotientMap (Sum.elim (fun _ : PUnit.{u + 1} ↦ apex X)
      (fun qr : X × NNReal ↦ mk X qr.1 qr.2)) :=
  { isCoinducing := ⟨rfl⟩
    surjective := fun x ↦ by
      induction x using Quot.ind with
      | mk y =>
        cases y with
        | inl u => exact ⟨Sum.inl u, rfl⟩
        | inr qr => exact ⟨Sum.inr qr, rfl⟩ }

/-- A map out of `ClosedCone X` is continuous iff `q, r ↦ f (mk q r)` is continuous. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : ClosedCone X → Z} :
    Continuous f ↔ Continuous (fun qr : X × NNReal ↦ f (mk X qr.1 qr.2)) := by
  rw [(isQuotientMap_mk X).continuous_iff, continuous_sum_dom]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨continuous_of_discreteTopology, h⟩⟩

/-- The cone ray map `(q, r) ↦ mk X q r` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mk : Continuous (fun qr : X × NNReal ↦ mk X qr.1 qr.2) :=
  (continuous_iff X).mp continuous_id

/-- Universal property of `ClosedCone X` for continuous maps. -/
noncomputable def desc {Z : Type*} [TopologicalSpace Z] (z₀ : Z)
    (g : C(X × NNReal, Z)) (hg : ∀ q, g (q, 0) = z₀) : C(ClosedCone X, Z) where
  toFun := lift X z₀ (fun q r ↦ g (q, r)) hg
  continuous_toFun := (continuous_iff X).mpr g.continuous

/-- Evaluating `ClosedCone.desc` at the apex. -/
@[simp] theorem desc_apex {Z : Type*} [TopologicalSpace Z] (z₀ : Z)
    (g : C(X × NNReal, Z)) (hg : ∀ q, g (q, 0) = z₀) :
    desc X z₀ g hg (apex X) = z₀ := by rfl

/-- Evaluating `ClosedCone.desc` on a cone ray `mk q r`. -/
@[simp] theorem desc_mk {Z : Type*} [TopologicalSpace Z] (z₀ : Z)
    (g : C(X × NNReal, Z)) (hg : ∀ q, g (q, 0) = z₀) (q : X)
    (r : NNReal) : desc X z₀ g hg (mk X q r) = g (q, r) := by rfl

/-- Extensionality for bundled continuous maps out of `ClosedCone X`. -/
theorem continuousMap_ext {Z : Type*} [TopologicalSpace Z] {f g : C(ClosedCone X, Z)}
    (ha : f (apex X) = g (apex X)) (hm : ∀ q r, f (mk X q r) = g (mk X q r)) : f = g :=
  DFunLike.coe_injective (hom_ext X ha hm)

end ClosedCone

end TauCeti
