/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Pairing
public import TauCeti.Topology.Category.LightProfinite.Approximation
public import TauCeti.Topology.Category.LightProfinite.AsLimit

/-!
# Indexing the cells of a light profinite set by the convergent sequence

The fibres of the projections of a light profinite set `S` to its finite quotients `S_m` are its
*cells*. Coding the points of each `S_m` injectively by natural numbers and pairing with the
level `m` gives an injective index `LightProfinite.cellIndex S m s ∈ ℕ` of the cell of `s` at
level `m`. These indices assemble into a continuous map `LightProfinite.levelCell S` from
`ℕ∪{∞} × S` to `ℕ∪{∞}`, sending `(m, s)` to the index of the cell of `s` at level `m` and the copy
of `S` at infinity to infinity. Two points with the same image lie both at infinity, or at the
same level and in the same cell (`LightProfinite.eq_sequenceInfty_or_proj_eq_of_levelCell_eq`).

The image of `levelCell S` meets the image of the collapse `TauCeti.collapseToInfty` of its range
only over infinity (`LightProfinite.fst_eq_sequenceInfty_of_collapseToInfty_eq_levelCell`), and
together the two maps cover `ℕ∪{∞}`. These are the two maps along which a section over
`ℕ∪{∞} × S` that factors through `levelCell S` is glued with `0` to a section over `ℕ∪{∞}`, as
in `TauCeti.isSeparator_lightSolidPi`.
-/

public section

universe u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory TauCeti

namespace LightProfinite

variable (S : LightProfinite.{u})

/-- An injective coding by natural numbers of the points of the `m`th finite quotient of `S`. -/
noncomputable def cellCode (m : ℕ) : S.fintypeDiagram.obj (op m) → ℕ :=
  (Countable.exists_injective_nat (S.fintypeDiagram.obj (op m))).choose

lemma cellCode_injective (m : ℕ) : Function.Injective (S.cellCode m) :=
  (Countable.exists_injective_nat (S.fintypeDiagram.obj (op m))).choose_spec

/-- The index of the cell of `s` at level `m`: the fibre through `s` of the projection of `S` to
its `m`th finite quotient. -/
noncomputable def cellIndex (m : ℕ) (s : S) : ℕ := Nat.pair m (S.cellCode m (S.fintypeProj m s))

lemma cellIndex_def (m : ℕ) (s : S) :
    S.cellIndex m s = Nat.pair m (S.cellCode m (S.fintypeProj m s)) :=
  (rfl)

variable {S}

@[simp]
lemma unpair_cellIndex_fst (m : ℕ) (s : S) : (Nat.unpair (S.cellIndex m s)).1 = m := by
  simp [cellIndex_def]

@[simp]
lemma cellIndex_eq_cellIndex_iff {m : ℕ} {s s' : S} :
    S.cellIndex m s = S.cellIndex m s' ↔ S.proj m s = S.proj m s' := by
  rw [← fintypeProj_eq_fintypeProj_iff]
  refine ⟨fun h ↦ S.cellCode_injective m (Nat.pair_eq_pair.mp h).2,
    fun h ↦ by rw [cellIndex_def, cellIndex_def, h]⟩

/-- Cells with the same index are at the same level. -/
lemma eq_of_cellIndex_eq_cellIndex {m m' : ℕ} {s s' : S}
    (h : S.cellIndex m s = S.cellIndex m' s') : m = m' := by
  rw [← unpair_cellIndex_fst m s, h, unpair_cellIndex_fst]

/-- The index of the cell of `s` at level `m` is `j` exactly when `m` is the level coded by `j`
and `j` is the index of the cell of `s` at that level. -/
lemma cellIndex_eq_iff {m j : ℕ} {s : S} :
    S.cellIndex m s = j ↔ m = (Nat.unpair j).1 ∧ S.cellIndex (Nat.unpair j).1 s = j := by
  constructor
  · rintro rfl
    exact ⟨(unpair_cellIndex_fst m s).symm, by rw [unpair_cellIndex_fst]⟩
  · rintro ⟨rfl, h⟩
    exact h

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
        {p | S.cellCode k.unpair.1 (S.fintypeProj k.unpair.1 (snd liftedSequence.{u} S p)) =
          k.unpair.2} := by
    ext p
    induction p using prodMk_induction with | h c s
    induction c using liftedSequence_cases with
    | hpoint n =>
      simp only [Set.mem_preimage, levelCellFun_prodMk_sequencePoint, Set.mem_singleton_iff,
        sequencePoint_inj, Set.mem_inter_iff, fst_prodMk, snd_prodMk, Set.mem_ofPred_eq,
        cellIndex_def]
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
      ((((S.isLocallyConstant_fintypeProj _).comp_continuous
        (snd liftedSequence.{u} S).hom.hom.continuous).comp (S.cellCode _)).isClopen_fiber _)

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

@[simp]
lemma levelCell_eq_sequenceInfty_iff (p : (liftedSequence ⊗ S : LightProfinite.{u})) :
    levelCell S p = sequenceInfty ↔ fst liftedSequence.{u} S p = sequenceInfty := by
  induction p using prodMk_induction with | h c s
  induction c using liftedSequence_cases with
  | hpoint n => simp
  | hinfty => simp

/-- The shift followed by `levelCell S` reaches infinity only from infinity. -/
-- Not `@[simp]`: `levelCell_eq_sequenceInfty_iff` rewrites its left-hand side, so `simpNF`
-- rejects it.
lemma levelCell_natShift_eq_sequenceInfty_iff (p : (liftedSequence ⊗ S : LightProfinite.{u})) :
    levelCell S ((natShift ▷ S) p) = sequenceInfty ↔
      fst liftedSequence.{u} S p = sequenceInfty := by
  induction p using prodMk_induction with | h c s
  rw [levelCell_eq_sequenceInfty_iff, whiskerRight_prodMk, fst_prodMk, fst_prodMk,
    natShift_eq_sequenceInfty_iff]

/-- The finite points in the image of `levelCell S` are the cell indices. -/
lemma sequencePoint_mem_range_levelCell_iff {j : ℕ} :
    sequencePoint j ∈ Set.range (levelCell S) ↔ ∃ m s, S.cellIndex m s = j := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨m, s, hj⟩ ↦
    ⟨prodMk (sequencePoint m) s, by rw [levelCell_prodMk_sequencePoint, hj]⟩⟩
  induction p using prodMk_induction with | h c s
  induction c using liftedSequence_cases with
  | hpoint m =>
    rw [levelCell_prodMk_sequencePoint, sequencePoint_inj] at hp
    exact ⟨m, s, hp⟩
  | hinfty => simp at hp

/-- If the collapse of a set `X` takes the value `levelCell S p` and this value lies in `X`, then
`p` lies over infinity. -/
lemma fst_eq_sequenceInfty_of_collapseToInfty_eq_levelCell {X : Set liftedSequence.{u}}
    {c : liftedSequence.{u}} {p : (liftedSequence ⊗ S : LightProfinite.{u})}
    (h : collapseToInfty X c = levelCell S p) (hp : levelCell S p ∈ X) :
    fst liftedSequence.{u} S p = sequenceInfty :=
  (levelCell_eq_sequenceInfty_iff p).mp (eq_sequenceInfty_of_collapseToInfty_eq h hp)

/-- If the collapse of a set `X` takes the value `levelCell S ((natShift ▷ S) p)` and this value
lies in `X`, then `p` lies over infinity. -/
lemma fst_eq_sequenceInfty_of_collapseToInfty_eq_levelCell_natShift {X : Set liftedSequence.{u}}
    {c : liftedSequence.{u}} {p : (liftedSequence ⊗ S : LightProfinite.{u})}
    (h : collapseToInfty X c = levelCell S ((natShift ▷ S) p))
    (hp : levelCell S ((natShift ▷ S) p) ∈ X) :
    fst liftedSequence.{u} S p = sequenceInfty :=
  (levelCell_natShift_eq_sequenceInfty_iff p).mp (eq_sequenceInfty_of_collapseToInfty_eq h hp)

/-- Two points with the same image under `levelCell S` lie both at infinity, or at the same
finite level `m` and in the same cell at level `m`. -/
lemma eq_sequenceInfty_or_proj_eq_of_levelCell_eq
    {p q : (liftedSequence ⊗ S : LightProfinite.{u})}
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
lemma eq_sequenceInfty_or_sequenceApprox_eq_of_levelCell_natShift_eq
    {p q : (liftedSequence ⊗ S : LightProfinite.{u})}
    (h : levelCell S ((natShift ▷ S) p) = levelCell S ((natShift ▷ S) q)) :
    (fst liftedSequence.{u} S p = sequenceInfty ∧ fst liftedSequence.{u} S q = sequenceInfty) ∨
      (S.sequenceApprox p = S.sequenceApprox q ∧
        S.sequenceApprox ((natShift ▷ S) p) = S.sequenceApprox ((natShift ▷ S) q)) := by
  induction p using prodMk_induction with | h c s
  induction q using prodMk_induction with | h c' s'
  rcases eq_sequenceInfty_or_proj_eq_of_levelCell_eq h with ⟨h₁, h₂⟩ | ⟨m, h₁, h₂, h₃⟩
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
