/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Pairing
public import TauCeti.Topology.Category.LightProfinite.Approximation

import TauCeti.Topology.Category.LightProfinite.AsLimit

/-!
# Indexing the cells of a light profinite set by the convergent sequence

The fibres of the projections of a light profinite set `S` to its finite quotients `S_m` are its
*cells*. Coding the points of each `S_m` injectively by natural numbers and pairing with the
level `m` gives an injective index `LightProfinite.cellIndex S m s ∈ ℕ` of the cell of `s` at
level `m`. These indices assemble into a continuous map `LightProfinite.levelCell S` from
`ℕ∪{∞} × S` to `ℕ∪{∞}`, sending `(m, s)` to the index of the cell of `s` at level `m` and the copy
of `S` at infinity to infinity. Two points with the same image lie both at infinity, or at the
same level and in the same cell (`LightProfinite.levelCell_eq_imp`).

The map `TauCeti.collapseToInfty X` from `ℕ∪{∞}` to itself sends the points of a set `X` to
infinity and fixes the other points. Its image meets `X` only at infinity, so together with a map
whose image is `X` it covers `ℕ∪{∞}`. These are the two maps along which a section over
`ℕ∪{∞} × S` that factors through `levelCell S` is glued with `0` to a section over `ℕ∪{∞}`, as
in `TauCeti.isSeparator_lightSolidPi`.
-/

public section

universe u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory TauCeti

namespace TauCeti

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
  CompHausLike.ofHom _ ⟨collapseToInftyFun X, continuous_collapseToInftyFun X⟩

variable {X : Set liftedSequence.{u}} {c : liftedSequence.{u}}

lemma collapseToInfty_apply_of_mem (hc : c ∈ X) : collapseToInfty X c = sequenceInfty :=
  ite_eq_left hc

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

end TauCeti

namespace LightProfinite

variable (S : LightProfinite.{u})

/-- An injective coding by natural numbers of the points of the `m`th finite quotient of `S`. -/
noncomputable def cellCode (m : ℕ) : S.fintypeDiagram.obj (op m) → ℕ :=
  (Countable.exists_injective_nat (S.fintypeDiagram.obj (op m))).choose

lemma cellCode_injective (m : ℕ) : Function.Injective (S.cellCode m) :=
  (Countable.exists_injective_nat (S.fintypeDiagram.obj (op m))).choose_spec

/-- The index of the cell of `s` at level `m`: the fibre through `s` of the projection of `S` to
its `m`th finite quotient. -/
noncomputable def cellIndex (m : ℕ) (s : S) : ℕ := Nat.pair m (S.cellCode m (S.proj m s))

lemma cellIndex_def (m : ℕ) (s : S) : S.cellIndex m s = Nat.pair m (S.cellCode m (S.proj m s)) :=
  (rfl)

variable {S}

@[simp]
lemma unpair_cellIndex_fst (m : ℕ) (s : S) : (Nat.unpair (S.cellIndex m s)).1 = m := by
  simp [cellIndex_def]

lemma cellIndex_eq_cellIndex_iff {m : ℕ} {s s' : S} :
    S.cellIndex m s = S.cellIndex m s' ↔ S.proj m s = S.proj m s' := by
  refine ⟨fun h ↦ S.cellCode_injective m ?_, fun h ↦ by rw [cellIndex_def, cellIndex_def, h]⟩
  simpa [cellIndex_def] using h

/-- Cells with the same index are at the same level. -/
lemma eq_of_cellIndex_eq_cellIndex {m m' : ℕ} {s s' : S}
    (h : S.cellIndex m s = S.cellIndex m' s') : m = m' := by
  rw [← unpair_cellIndex_fst m s, h, unpair_cellIndex_fst]

/-- The function underlying `levelCell`. -/
private noncomputable def levelCellFun (p : (liftedSequence ⊗ S : LightProfinite.{u})) :
    liftedSequence.{u} :=
  (liftedSequenceEquiv (fst liftedSequence.{u} S p)).elim sequenceInfty fun m ↦
    sequencePoint (S.cellIndex m (snd liftedSequence.{u} S p))

private lemma levelCellFun_prodMk_sequencePoint (m : ℕ) (s : S) :
    levelCellFun (prodMk (sequencePoint m) s) = sequencePoint (S.cellIndex m s) := by
  simp [levelCellFun]

private lemma levelCellFun_prodMk_sequenceInfty (s : S) :
    levelCellFun (prodMk sequenceInfty s) = sequenceInfty := by
  simp [levelCellFun]

private lemma continuous_levelCellFun : Continuous (levelCellFun (S := S)) := by
  refine continuous_of_isClopen_preimage_sequencePoint fun k ↦ ?_
  have hset : levelCellFun ⁻¹' {sequencePoint k} =
      fst liftedSequence.{u} S ⁻¹' {sequencePoint k.unpair.1} ∩
        (S.proj k.unpair.1 ∘ snd liftedSequence.{u} S) ⁻¹'
          {c | S.cellCode k.unpair.1 c = k.unpair.2} := by
    ext p
    induction p using prodMk_induction with | h c s
    induction c using liftedSequence_cases with
    | hpoint n =>
      simp only [Set.mem_preimage, levelCellFun_prodMk_sequencePoint, Set.mem_singleton_iff,
        sequencePoint_inj, Set.mem_inter_iff, fst_prodMk, Function.comp_apply, snd_prodMk,
        Set.mem_ofPred_eq, cellIndex_def]
      constructor
      · rintro rfl
        rw [Nat.unpair_pair]
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, h⟩
        rw [h, Nat.pair_unpair]
    | hinfty => simp [levelCellFun_prodMk_sequenceInfty]
  rw [hset]
  exact ((isClopen_singleton_sequencePoint _).preimage
    (fst liftedSequence.{u} S).hom.hom.continuous).inter
      ((isClopen_discrete _).preimage
        ((S.proj _).hom.hom.continuous.comp (snd liftedSequence.{u} S).hom.hom.continuous))

variable (S) in
/-- The map `ℕ∪{∞} × S ⟶ ℕ∪{∞}` sending `(m, s)` to the index of the cell of `s` at level
`m`, and the copy of `S` at infinity to infinity. -/
noncomputable def levelCell : liftedSequence.{u} ⊗ S ⟶ liftedSequence.{u} :=
  CompHausLike.ofHom _ ⟨levelCellFun, continuous_levelCellFun⟩

@[simp]
lemma levelCell_prodMk_sequencePoint (m : ℕ) (s : S) :
    levelCell S (prodMk (sequencePoint m) s) = sequencePoint (S.cellIndex m s) :=
  levelCellFun_prodMk_sequencePoint m s

@[simp]
lemma levelCell_prodMk_sequenceInfty (s : S) :
    levelCell S (prodMk sequenceInfty s) = sequenceInfty :=
  levelCellFun_prodMk_sequenceInfty s

lemma levelCell_eq_sequenceInfty_iff (p : (liftedSequence ⊗ S : LightProfinite.{u})) :
    levelCell S p = sequenceInfty ↔ fst liftedSequence.{u} S p = sequenceInfty := by
  induction p using prodMk_induction with | h c s
  induction c using liftedSequence_cases with
  | hpoint n => simp
  | hinfty => simp

/-- The shift followed by `levelCell S` reaches infinity only from infinity. -/
lemma levelCell_natShift_eq_sequenceInfty_iff (p : (liftedSequence ⊗ S : LightProfinite.{u})) :
    levelCell S ((natShift ▷ S) p) = sequenceInfty ↔
      fst liftedSequence.{u} S p = sequenceInfty := by
  induction p using prodMk_induction with | h c s
  rw [levelCell_eq_sequenceInfty_iff, whiskerRight_prodMk, fst_prodMk, fst_prodMk,
    natShift_eq_sequenceInfty_iff]

/-- Two points with the same image under `levelCell S` lie both at infinity, or at the same
finite level `m` and in the same cell at level `m`. -/
lemma levelCell_eq_imp {p q : (liftedSequence ⊗ S : LightProfinite.{u})}
    (h : levelCell S p = levelCell S q) :
    (fst liftedSequence.{u} S p = sequenceInfty ∧ fst liftedSequence.{u} S q = sequenceInfty) ∨
      ∃ m, fst liftedSequence.{u} S p = sequencePoint m ∧
        fst liftedSequence.{u} S q = sequencePoint m ∧
        S.proj m (snd liftedSequence.{u} S p) = S.proj m (snd liftedSequence.{u} S q) := by
  induction p using prodMk_induction with | h c s
  induction q using prodMk_induction with | h c' s'
  induction c using liftedSequence_cases with
  | hinfty =>
    induction c' using liftedSequence_cases with
    | hinfty => exact Or.inl ⟨rfl, rfl⟩
    | hpoint n' => simp at h
  | hpoint n =>
    induction c' using liftedSequence_cases with
    | hinfty => simp at h
    | hpoint n' =>
      rw [levelCell_prodMk_sequencePoint, levelCell_prodMk_sequencePoint, sequencePoint_inj] at h
      obtain rfl := eq_of_cellIndex_eq_cellIndex h
      exact Or.inr ⟨n, rfl, rfl, by simpa using cellIndex_eq_cellIndex_iff.mp h⟩

/-- Two points whose shifts have the same image under `levelCell S` lie both at infinity, or have
the same images under the approximation family `S.sequenceApprox` and under its shift. -/
lemma levelCell_natShift_eq_imp {p q : (liftedSequence ⊗ S : LightProfinite.{u})}
    (h : levelCell S ((natShift ▷ S) p) = levelCell S ((natShift ▷ S) q)) :
    (fst liftedSequence.{u} S p = sequenceInfty ∧ fst liftedSequence.{u} S q = sequenceInfty) ∨
      (S.sequenceApprox p = S.sequenceApprox q ∧
        S.sequenceApprox ((natShift ▷ S) p) = S.sequenceApprox ((natShift ▷ S) q)) := by
  induction p using prodMk_induction with | h c s
  induction q using prodMk_induction with | h c' s'
  rcases levelCell_eq_imp h with ⟨h₁, h₂⟩ | ⟨m, h₁, h₂, h₃⟩
  · simp only [whiskerRight_prodMk, fst_prodMk, natShift_eq_sequenceInfty_iff] at h₁ h₂
    exact Or.inl ⟨h₁, h₂⟩
  · simp only [whiskerRight_prodMk, fst_prodMk, snd_prodMk] at h₁ h₂ h₃
    right
    induction c using liftedSequence_cases with
    | hinfty => simp at h₁
    | hpoint n =>
      induction c' using liftedSequence_cases with
      | hinfty => simp at h₂
      | hpoint n' =>
        simp only [natShift_apply_sequencePoint, sequencePoint_inj] at h₁ h₂
        subst h₁
        obtain rfl : n = n' := by omega
        simp only [whiskerRight_prodMk, natShift_apply_sequencePoint,
          sequenceApprox_prodMk_sequencePoint]
        exact ⟨S.approx_eq_of_proj_eq (proj_eq_of_le n.le_succ h₃), S.approx_eq_of_proj_eq h₃⟩

end LightProfinite
