/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.LightProfinite.Sequence
public import Mathlib.Topology.Connected.Separation
public import TauCeti.Topology.Category.LightProfinite.Cartesian

import TauCeti.Topology.Compactification.OnePoint.Basic

/-!
# A universe-lifted convergent sequence

The finite points and limit point describe the lifted one-point compactification without
exposing its carrier presentation. Successor fixes the limit point, and the first point, taken
as a constant family over a parameter space, is natural in the parameter. The finite points are
isolated, so a map into the sequence is continuous as soon as its fibres over the finite points
are clopen. In particular, for every set `X` of points there is a continuous self-map
`TauCeti.collapseToInfty X` sending the points of `X` to the limit point and fixing the others;
its image meets `X` only at the limit point.
-/

public section

universe u

open CategoryTheory OnePoint Filter

namespace TauCeti

/-- The convergent sequence, with carrier lifted to the universe of the light profinite site. -/
noncomputable def liftedSequence : LightProfinite.{u} :=
  let e : ULift.{u} (OnePoint ℕ) ≃ₜ OnePoint ℕ := Homeomorph.ulift
  haveI := e.secondCountableTopology
  haveI := e.symm.totallyDisconnectedSpace
  LightProfinite.of (ULift.{u} (OnePoint ℕ))

/-- The underlying one-point compactification of the lifted sequence. -/
noncomputable def liftedSequenceEquiv : liftedSequence.{u} ≃ₜ OnePoint ℕ := Homeomorph.ulift

/-- The finite point of the convergent sequence indexed by `n`. -/
noncomputable def sequencePoint (n : ℕ) : liftedSequence.{u} := ULift.up (n : OnePoint ℕ)

/-- The limit point of the convergent sequence. -/
noncomputable def sequenceInfty : liftedSequence.{u} := ULift.up ∞

@[simp]
lemma liftedSequenceEquiv_apply_point (n : ℕ) :
    liftedSequenceEquiv (sequencePoint.{u} n) = n := by rfl

@[simp]
lemma liftedSequenceEquiv_apply_infty :
    liftedSequenceEquiv sequenceInfty.{u} = ∞ := by rfl

/-- Distinct indices give distinct finite points of the lifted sequence. -/
lemma sequencePoint_injective : Function.Injective sequencePoint.{u} := by
  intro m n h
  apply OnePoint.coe_injective
  simpa only [liftedSequenceEquiv_apply_point] using congrArg liftedSequenceEquiv h

@[simp]
lemma sequencePoint_inj {m n : ℕ} : sequencePoint.{u} m = sequencePoint n ↔ m = n :=
  sequencePoint_injective.eq_iff

@[simp]
lemma sequencePoint_ne_sequenceInfty (n : ℕ) : sequencePoint.{u} n ≠ sequenceInfty := by
  intro h
  apply OnePoint.coe_ne_infty n
  simpa only [liftedSequenceEquiv_apply_point, liftedSequenceEquiv_apply_infty] using
    congrArg liftedSequenceEquiv h

@[simp]
lemma sequenceInfty_ne_sequencePoint (n : ℕ) : sequenceInfty.{u} ≠ sequencePoint n :=
  (sequencePoint_ne_sequenceInfty n).symm

@[simp]
lemma liftedSequenceEquiv_symm_apply_coe (n : ℕ) :
    liftedSequenceEquiv.symm (n : OnePoint ℕ) = sequencePoint.{u} n := by rfl

@[simp]
lemma liftedSequenceEquiv_symm_apply_infty :
    liftedSequenceEquiv.symm ∞ = sequenceInfty.{u} := by rfl

/-- Every point of the sequence is finite or its limit point. -/
lemma liftedSequence_cases {P : liftedSequence.{u} → Prop}
    (hpoint : ∀ n, P (sequencePoint n)) (hinfty : P sequenceInfty) (x) : P x := by
  obtain ⟨x⟩ := x
  induction x using OnePoint.rec with
  | infty => exact hinfty
  | coe n => exact hpoint n

/-- The lifted sequence is also the one-point compactification of the lifted natural numbers. -/
noncomputable def liftedSequenceHomeomorph : liftedSequence.{u} ≃ₜ OnePoint (ULift.{u} ℕ) :=
  liftedSequenceEquiv.trans
    ((Homeomorph.ulift : ULift.{u} ℕ ≃ₜ ℕ).symm.onePointCongr)

@[simp↓]
lemma liftedSequenceHomeomorph_apply_sequencePoint (n : ℕ) :
    liftedSequenceHomeomorph (sequencePoint.{u} n) =
      (ULift.up n : ULift.{u} ℕ) := by rfl

@[simp↓]
lemma liftedSequenceHomeomorph_apply_infty :
    liftedSequenceHomeomorph sequenceInfty.{u} = ∞ := by rfl

/-- Successor on the finite terms of the lifted sequence, fixing infinity. -/
noncomputable def natShift : liftedSequence.{u} ⟶ liftedSequence.{u} :=
  ConcreteCategory.ofHom ⟨ULift.map (OnePoint.map Nat.succ), continuous_uliftMap _ <|
    OnePoint.continuous_map continuous_of_discreteTopology (by
      rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite]
      exact Nat.succ_injective.tendsto_cofinite)⟩

@[simp↓]
lemma natShift_apply_sequencePoint (n : ℕ) :
    natShift (sequencePoint.{u} n) =
      sequencePoint (n + 1) := by rfl

@[simp↓]
lemma natShift_apply_infty :
    natShift sequenceInfty.{u} = sequenceInfty := by rfl

/-- The inclusion of the point at infinity in the lifted sequence. -/
noncomputable def inftyPoint : LightProfinite.of PUnit.{u + 1} ⟶ liftedSequence.{u} :=
  CompHausLike.const _ sequenceInfty

@[simp↓]
lemma inftyPoint_apply (x : LightProfinite.of PUnit.{u + 1}) :
    inftyPoint x = sequenceInfty.{u} := by rfl

@[reassoc (attr := simp)]
lemma inftyPoint_comp_natShift : inftyPoint.{u} ≫ natShift = inftyPoint := by
  ext x
  rfl

/-- The shift never reaches the first point. -/
@[simp]
lemma natShift_ne_sequencePoint_zero (c : liftedSequence.{u}) : natShift c ≠ sequencePoint 0 := by
  induction c using liftedSequence_cases with
  | hpoint n => simp
  | hinfty => simp

/-- The shift only reaches infinity from infinity. -/
@[simp]
lemma natShift_eq_sequenceInfty_iff {c : liftedSequence.{u}} :
    natShift c = sequenceInfty ↔ c = sequenceInfty := by
  induction c using liftedSequence_cases with
  | hpoint n => simp
  | hinfty => simp

section SequenceHead

open MonoidalCategory CartesianMonoidalCategory

/-- The first point of the convergent sequence, as a family over `X`. -/
noncomputable def sequenceHead (X : LightProfinite.{u}) : X ⟶ liftedSequence ⊗ X :=
  lift (CompHausLike.const X (sequencePoint.{u} 0)) (𝟙 X)

@[simp]
lemma sequenceHead_apply {X : LightProfinite.{u}} (x : X) :
    sequenceHead X x = LightProfinite.prodMk (sequencePoint 0) x := (rfl)

/-- The first point of the convergent sequence, followed by the projection to `X`, is the
identity. -/
@[reassoc (attr := simp)]
lemma sequenceHead_comp_snd (X : LightProfinite.{u}) : sequenceHead X ≫ snd _ _ = 𝟙 X :=
  lift_snd _ _

/-- The first point of the convergent sequence is natural in the parameter space. -/
@[reassoc]
lemma sequenceHead_comp_whiskerLeft {X Y : LightProfinite.{u}} (g : X ⟶ Y) :
    sequenceHead X ≫ (liftedSequence ◁ g) = g ≫ sequenceHead Y := (rfl)

end SequenceHead

/-- Finite points of the lifted sequence are isolated. -/
lemma isClopen_singleton_sequencePoint (j : ℕ) :
    IsClopen ({sequencePoint.{u} j} : Set liftedSequence.{u}) := by
  have h : ({sequencePoint.{u} j} : Set liftedSequence.{u}) =
      liftedSequenceEquiv ⁻¹' {(j : OnePoint ℕ)} := by
    ext p
    induction p using liftedSequence_cases with
    | hinfty => simp [(sequencePoint_ne_sequenceInfty j).symm]
    | hpoint n => simp
  rw [h]
  exact ⟨isClosed_singleton.preimage liftedSequenceEquiv.continuous,
    (OnePoint.isOpen_singleton_coe.mpr (isOpen_discrete _)).preimage
      liftedSequenceEquiv.continuous⟩

/-- A map into the lifted sequence is continuous when its fibres over the finite points are
clopen. -/
lemma continuous_of_isClopen_preimage_sequencePoint {W : Type*} [TopologicalSpace W]
    {f : W → liftedSequence.{u}} (h : ∀ k, IsClopen (f ⁻¹' {sequencePoint k})) :
    Continuous f := by
  have hc : Continuous (liftedSequenceEquiv ∘ f) :=
    OnePoint.continuous_iff_isClopen_preimage_coe.mpr fun k ↦ by
      convert h k using 1
      ext w
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff]
      rw [← liftedSequenceEquiv_apply_point.{u}, liftedSequenceEquiv.injective.eq_iff]
  exact (liftedSequenceEquiv.symm.continuous.comp hc).congr fun w ↦
    liftedSequenceEquiv.symm_apply_apply (f w)

open Classical in
/-- The function underlying `collapseToInfty`. -/
private noncomputable def collapseToInftyFun (X : Set liftedSequence.{u}) (c : liftedSequence.{u}) :
    liftedSequence.{u} :=
  if c ∈ X then sequenceInfty else c

private lemma continuous_collapseToInftyFun (X : Set liftedSequence.{u}) :
    Continuous (collapseToInftyFun X) := by
  refine continuous_of_isClopen_preimage_sequencePoint fun k ↦ ?_
  by_cases hk : sequencePoint k ∈ X
  · convert isClopen_empty
    ext c
    simp only [collapseToInftyFun, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    split_ifs with hc
    · exact sequenceInfty_ne_sequencePoint k
    · rintro rfl
      exact hc hk
  · convert isClopen_singleton_sequencePoint k
    ext c
    simp only [collapseToInftyFun, Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs with hc
    · exact ⟨fun h ↦ absurd h (sequenceInfty_ne_sequencePoint k), fun h ↦ absurd (h ▸ hc) hk⟩
    · rfl

/-- The map from `ℕ∪{∞}` to itself sending the points of `X` to infinity and fixing the other
points. -/
noncomputable def collapseToInfty (X : Set liftedSequence.{u}) :
    liftedSequence.{u} ⟶ liftedSequence.{u} :=
  ConcreteCategory.ofHom ⟨collapseToInftyFun X, continuous_collapseToInftyFun X⟩

section CollapseToInfty

variable {X : Set liftedSequence.{u}} {c : liftedSequence.{u}}

@[simp]
lemma collapseToInfty_apply_of_mem (hc : c ∈ X) : collapseToInfty X c = sequenceInfty :=
  ite_eq_left hc

@[simp]
lemma collapseToInfty_apply_of_notMem (hc : c ∉ X) : collapseToInfty X c = c :=
  ite_eq_right hc

@[simp]
lemma collapseToInfty_apply_sequenceInfty (X : Set liftedSequence.{u}) :
    collapseToInfty X sequenceInfty = sequenceInfty := by
  by_cases hc : sequenceInfty ∈ X
  · exact collapseToInfty_apply_of_mem hc
  · exact collapseToInfty_apply_of_notMem hc

@[reassoc (attr := simp)]
lemma inftyPoint_comp_collapseToInfty (X : Set liftedSequence.{u}) :
    inftyPoint ≫ collapseToInfty X = inftyPoint :=
  ConcreteCategory.hom_ext _ _ fun _ ↦ by
    rw [ConcreteCategory.comp_apply, inftyPoint_apply, collapseToInfty_apply_sequenceInfty]

variable (X) in
/-- Every point of `ℕ∪{∞}` lies in `X` or is fixed by `collapseToInfty X`. -/
lemma mem_or_collapseToInfty_eq (c : liftedSequence.{u}) : c ∈ X ∨ collapseToInfty X c = c :=
  (em (c ∈ X)).imp_right collapseToInfty_apply_of_notMem

/-- The image of `collapseToInfty X` meets `X` only at infinity. -/
lemma eq_sequenceInfty_of_collapseToInfty_eq {d : liftedSequence.{u}}
    (h : collapseToInfty X c = d) (hd : d ∈ X) : d = sequenceInfty := by
  by_cases hc : c ∈ X
  · rw [← h, collapseToInfty_apply_of_mem hc]
  · rw [collapseToInfty_apply_of_notMem hc] at h
    exact absurd (h ▸ hd) hc

end CollapseToInfty

end TauCeti
