/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.LevyHierarchy.Elementary
public import TauCeti.ModelTheory.SetTheory.Function
import TauCeti.ModelTheory.SetTheory.Absolute
import TauCeti.SetTheory.ZFC.Ordinal

/-!
# Preservation by Σ₀-elementary maps of transitive classes

A map preserving and reflecting bounded formulas acts on ordinals by a strictly increasing
map which can only move them upwards. It fixes the natural numbers and ω. On a finite set
its value is exactly the pointwise image, even when the source class lacks Pairing.

The graph and evaluation laws allow one to transport enumerations when studying the least
ordinal moved by an elementary embedding. All operation laws take the output as a member
of the source class, so that no closure axioms are required.
-/

public section

universe u

namespace FirstOrder.Language.IsSigmaElementary

open BoundedFormula ZFSet

variable {M N : ZFClass.{u}} {j : M → N} {n : ℕ}
    (hj : IsSigmaElementary n j) (hM : M.IsTransitive) (hN : N.IsTransitive)

include hj hM hN

/-- The empty set is fixed. -/
theorem eq_empty_iff (x : M) :
    (j x : ZFSet) = ∅ ↔
      (x : ZFSet) = ∅ := by
  have h := (hj.mono n.zero_le).realize_iff (v := ![x])
    (.zero set.isDeltaZero_emptyFormula)
  rw [hN.realize_emptyFormula, hM.realize_emptyFormula] at h
  exact h

/-- Unordered pairs are preserved and reflected. -/
theorem eq_upair_iff (x y z : M) :
    (j z : ZFSet) = {(j x : ZFSet), (j y : ZFSet)} ↔
      (z : ZFSet) = {(x : ZFSet), (y : ZFSet)} := by
  have h := (hj.mono n.zero_le).realize_iff (v := ![x, y, z])
    (.zero set.isDeltaZero_upairFormula)
  rw [hN.realize_upairFormula, hM.realize_upairFormula] at h
  exact h

/-- Kuratowski ordered pairs are preserved and reflected. -/
theorem eq_pair_iff (x y z : M) :
    (j z : ZFSet) = pair (j x : ZFSet) (j y : ZFSet) ↔
      (z : ZFSet) = pair (x : ZFSet) (y : ZFSet) := by
  have h := (hj.mono n.zero_le).realize_iff (v := ![x, y, z])
    (.zero set.isDeltaZero_pairFormula)
  rw [hN.realize_pairFormula, hM.realize_pairFormula] at h
  exact h

/-- Binary unions are preserved and reflected. -/
theorem eq_union_iff (x y z : M) :
    (j z : ZFSet) = (j x : ZFSet) ∪ (j y : ZFSet) ↔
      (z : ZFSet) = (x : ZFSet) ∪ (y : ZFSet) := by
  have h := (hj.mono n.zero_le).realize_iff (v := ![x, y, z])
    (.zero set.isDeltaZero_unionFormula)
  rw [hN.realize_unionFormula, hM.realize_unionFormula] at h
  exact h

/-- Unions of families are preserved and reflected. -/
theorem eq_sUnion_iff (x y : M) :
    (j y : ZFSet) = ⋃₀ (j x : ZFSet) ↔
      (y : ZFSet) = ⋃₀ (x : ZFSet) := by
  have h := (hj.mono n.zero_le).realize_iff (v := ![x, y])
    (.zero set.isDeltaZero_sUnionFormula)
  rw [hN.realize_sUnionFormula, hM.realize_sUnionFormula] at h
  exact h

/-- The set successor operation is preserved and reflected. -/
theorem eq_insert_self_iff (x y : M) :
    (j y : ZFSet) = insert (j x : ZFSet) (j x : ZFSet) ↔
      (y : ZFSet) = insert (x : ZFSet) (x : ZFSet) := by
  have h := (hj.mono n.zero_le).realize_iff (v := ![x, y])
    (.zero set.isDeltaZero_succFormula)
  rw [hN.realize_succFormula, hM.realize_succFormula] at h
  exact h

/-- The first infinite ordinal is fixed. -/
theorem eq_omega_iff (x : M) :
    (j x : ZFSet) = omega ↔
      (x : ZFSet) = omega := by
  have h := (hj.mono n.zero_le).realize_iff (v := ![x])
    (.zero set.isDeltaZero_omegaFormula)
  rw [hN.realize_omegaFormula, hM.realize_omegaFormula] at h
  exact h

/-- Being a function graph is preserved and reflected. -/
theorem isFunction_iff (f : M) :
    IsFunction (j f : ZFSet) ↔
      IsFunction (f : ZFSet) := by
  have h := (hj.mono n.zero_le).realize_iff (v := ![f])
    (.zero set.isDeltaZero_isFunctionFormula)
  rw [hN.realize_isFunctionFormula, hM.realize_isFunctionFormula] at h
  exact h

/-- Graph membership, in particular evaluation of functions, is preserved and reflected. -/
theorem pair_mem_iff (x y f : M) :
    pair (j x : ZFSet) (j y : ZFSet) ∈ (j f : ZFSet) ↔
      pair (x : ZFSet) (y : ZFSet) ∈ (f : ZFSet) := by
  have h := (hj.mono n.zero_le).realize_iff (v := ![x, y, f])
    (.zero set.isDeltaZero_pairMemFormula)
  rw [hN.realize_pairMemFormula, hM.realize_pairMemFormula] at h
  exact h

/-- The domain of a relation is preserved and reflected. -/
theorem dom_iff (f d : M) :
    (∀ a, a ∈ (j d : ZFSet) ↔ ∃ b, pair a b ∈ (j f : ZFSet)) ↔
      (∀ a, a ∈ (d : ZFSet) ↔ ∃ b, pair a b ∈ (f : ZFSet)) := by
  have h := (hj.mono n.zero_le).realize_iff (v := ![f, d])
    (.zero set.isDeltaZero_domFormula)
  rw [hN.realize_domFormula, hM.realize_domFormula] at h
  exact h

/-- The range of a relation is preserved and reflected. -/
theorem ran_iff (f r : M) :
    (∀ b, b ∈ (j r : ZFSet) ↔ ∃ a, pair a b ∈ (j f : ZFSet)) ↔
      (∀ b, b ∈ (r : ZFSet) ↔ ∃ a, pair a b ∈ (f : ZFSet)) := by
  have h := (hj.mono n.zero_le).realize_iff (v := ![f, r])
    (.zero set.isDeltaZero_ranFormula)
  rw [hN.realize_ranFormula, hM.realize_ranFormula] at h
  exact h

/-- Surjections between given sets are preserved and reflected. -/
theorem isSurjFunc_iff (x y f : M) :
    IsSurjFunc (j x : ZFSet) (j y : ZFSet) (j f : ZFSet) ↔
      IsSurjFunc (x : ZFSet) (y : ZFSet) (f : ZFSet) := by
  have h := (hj.mono n.zero_le).realize_iff (v := ![x, y, f])
    (.zero set.isDeltaZero_isSurjFuncFormula)
  rw [hN.realize_isSurjFuncFormula, hM.realize_isSurjFuncFormula] at h
  exact h

/-- Ordinalhood is absolute along the map. -/
theorem isOrdinal_iff (x : M) : (j x : ZFSet).IsOrdinal ↔ (x : ZFSet).IsOrdinal :=
  hM.isOrdinal_apply_iff hN
    (fun _ ↦ (hj.mono n.zero_le).realize_iff (.zero set.isDeltaZero_isOrdinalFormula)) x

/-- The ordinal action of a map on the ordinals belonging to its source. -/
noncomputable def mapOrdinal (hj : IsSigmaElementary n j) (hM : M.IsTransitive)
    (hN : N.IsTransitive) (a : {a : Ordinal.{u} // a.toZFSet ∈ M}) : Ordinal.{u} :=
  Ordinal.toZFSetIso.symm ⟨j ⟨a.val.toZFSet, a.prop⟩,
    (hj.isOrdinal_iff hM hN _).2 (ZFSet.isOrdinal_toZFSet _)⟩

/-- The ordinal action agrees with the original map on von Neumann ordinals. -/
@[simp]
theorem toZFSet_mapOrdinal (a : {a : Ordinal.{u} // a.toZFSet ∈ M}) :
    (hj.mapOrdinal hM hN a).toZFSet = (j ⟨a.val.toZFSet, a.prop⟩ : ZFSet) := by
  let b : {x : ZFSet // x.IsOrdinal} := ⟨j ⟨a.val.toZFSet, a.prop⟩,
    (hj.isOrdinal_iff hM hN _).2 (ZFSet.isOrdinal_toZFSet _)⟩
  exact congrArg Subtype.val (Ordinal.toZFSetIso.apply_symm_apply b)

/-- The action on ordinals is strictly increasing. -/
theorem mapOrdinal_strictMono : StrictMono (hj.mapOrdinal hM hN) := by
  intro a b hab
  rw [← Ordinal.toZFSet_mem_toZFSet_iff, hj.toZFSet_mapOrdinal hM hN,
    hj.toZFSet_mapOrdinal hM hN, hj.mem_iff]
  exact Ordinal.toZFSet_mem_toZFSet_iff.2 (Subtype.coe_lt_coe.mpr hab)

/-- No ordinal moves down. -/
theorem le_mapOrdinal (a : {a : Ordinal.{u} // a.toZFSet ∈ M}) :
    a.val ≤ hj.mapOrdinal hM hN a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_contra! h
    let b : {a : Ordinal.{u} // a.toZFSet ∈ M} :=
      ⟨hj.mapOrdinal hM hN a, hM.isLowerSet_ordinals h.le a.prop⟩
    have hba : b < a := Subtype.coe_lt_coe.mp h
    exact (hj.mapOrdinal_strictMono hM hN hba).not_ge (ih b hba)

/-- Every natural number in the source is fixed, even if ω is absent. -/
theorem map_natCast (k : ℕ) (hk : (k : Ordinal.{u}).toZFSet ∈ M) :
    (j ⟨_, hk⟩ : ZFSet) = (k : Ordinal.{u}).toZFSet := by
  induction k with
  | zero =>
    have he : (↑(0 : ℕ) : Ordinal.{u}).toZFSet = ∅ := by simp
    exact ((hj.eq_empty_iff hM hN ⟨_, hk⟩).2 he).trans he.symm
  | succ k ih =>
    have hk' := hM.isLowerSet_ordinals (Nat.cast_le.mpr k.le_succ) hk
    have hs : ((k + 1 : ℕ) : Ordinal.{u}).toZFSet =
        insert (k : Ordinal.{u}).toZFSet (k : Ordinal.{u}).toZFSet := by
      rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
    exact ((hj.eq_insert_self_iff hM hN ⟨_, hk'⟩ ⟨_, hk⟩).2 hs).trans
      (by rw [ih hk', hs])

/-- The ordinal action fixes each natural number belonging to the source. -/
@[simp]
theorem mapOrdinal_natCast (k : ℕ) (hk : (k : Ordinal.{u}).toZFSet ∈ M) :
    hj.mapOrdinal hM hN ⟨k, hk⟩ = k := by
  apply Ordinal.toZFSet_injective
  rw [hj.toZFSet_mapOrdinal hM hN, hj.map_natCast hM hN k hk]

/-- The ordinal action fixes ω when it belongs to the source. -/
@[simp]
theorem mapOrdinal_omega0 (hω : Ordinal.omega0.{u}.toZFSet ∈ M) :
    hj.mapOrdinal hM hN ⟨Ordinal.omega0, hω⟩ = Ordinal.omega0 := by
  apply Ordinal.toZFSet_injective
  rw [hj.toZFSet_mapOrdinal hM hN]
  exact ((hj.eq_omega_iff hM hN ⟨_, hω⟩).2 Ordinal.toZFSet_omega0).trans
    Ordinal.toZFSet_omega0.symm

omit hM in
/-- For a finite set, the members of its image are exactly the images of its members in M. -/
theorem mem_iff_of_finite (x : M) (hx : ((x : ZFSet) : Set ZFSet).Finite) (z : ZFSet.{u}) :
    z ∈ (j x : ZFSet) ↔ ∃ y : M, (y : ZFSet) ∈ (x : ZFSet) ∧ (j y : ZFSet) = z := by
  classical
  -- Name all members by free variables, avoiding any assumption that M contains sublists.
  let s := (hx.preimage (f := (Subtype.val : M → ZFSet)) Subtype.val_injective.injOn).toFinset
  let atom : M → Language.set.BoundedFormula M 1 := fun y ↦ &0 =' var (Sum.inl y)
  let φ := (BoundedFormula.iSup fun y : s ↦ atom y.val).allMem (var (Sum.inl x))
  have hφ : φ.IsDeltaZero := by
    apply IsDeltaZero.allMem
    exact (IsQF.iSup fun _ ↦ (IsAtomic.equal _ _).isQF).isDeltaZero
  have meaning {C : ZFClass.{u}} (v : M → C) :
      Formula.Realize φ v ↔ ∀ a : C, (a : ZFSet) ∈ (v x : ZFSet) →
        ∃ y : M, (y : ZFSet) ∈ (x : ZFSet) ∧ a = v y := by
    simp [Formula.Realize, φ, realize_allMem, ZFClass.relMap_mem,
      realize_iSup, atom, s, Fin.snoc]
  constructor
  · intro hz
    have h := (hj.mono n.zero_le).realize_iff (v := id) (.zero hφ)
    rw [Function.comp_id, meaning, meaning] at h
    obtain ⟨y, hy, he⟩ :=
      h.2 (fun a ha ↦ ⟨a, ha, rfl⟩) ⟨z, hN.mem_trans hz (j x).prop⟩ hz
    exact ⟨y, hy, congrArg Subtype.val he.symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact (hj.mem_iff y x).2 hy

end FirstOrder.Language.IsSigmaElementary
