/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# Commutative formal Lie groups

`FormalLieGroup` bundles the dimension and coordinate series of a commutative
formal group law over a commutative ring. The axioms use `MvPowerSeries.subst`
for composition and `MvPowerSeries.rename` to place the inner laws in the
appropriate variable blocks for associativity.

## References

* J. Stix, *A course on finite flat group schemes and p-divisible groups* (2012), §10.2.2, p. 59.
-/

public section

open MvPowerSeries

namespace TauCeti

/-- A commutative formal Lie group in coordinates over `R`. The two blocks of
variables of each coordinate series represent the two inputs to the group law. -/
structure FormalLieGroup (R : Type*) [CommRing R] where
  /-- The number of coordinates of the formal Lie group. -/
  dimension : ℕ
  /-- The coordinate series of the group law in its two blocks of variables. -/
  law : Fin dimension → MvPowerSeries (Fin dimension ⊕ Fin dimension) R
  /-- The identity `F(0, Y) = Y` in each coordinate. -/
  law_zero_left (i : Fin dimension) :
    (law i).subst (Sum.elim (fun _ ↦ 0) X) = X (R := R) i
  /-- The identity `F(F(X, Y), Z) = F(X, F(Y, Z))` in three blocks of variables. -/
  law_assoc (i : Fin dimension) :
    (law i).subst
        (Sum.elim (fun j ↦ rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (law j))
          (X ∘ Sum.inr ∘ Sum.inr)) =
      (law i).subst (Sum.elim (X ∘ Sum.inl) (fun j ↦ rename Sum.inr (law j)))
  /-- The identity `F(Y, X) = F(X, Y)` in each coordinate. -/
  law_comm (i : Fin dimension) :
    (law i).subst (X ∘ Sum.swap) = law i

attribute [simp] FormalLieGroup.law_zero_left

namespace FormalLieGroup

variable {R : Type*} [CommRing R] {σ : Type*} (F : FormalLieGroup R)

/-- Commutativity of the coordinate law at any two substitutable families. -/
theorem law_comm' {f g : Fin F.dimension → MvPowerSeries σ R}
    (hf : HasSubst f) (hg : HasSubst g) (i : Fin F.dimension) :
    (F.law i).subst (Sum.elim g f) = (F.law i).subst (Sum.elim f g) := by
  have hfg := hf.sumElim hg
  have hswap : HasSubst (X (R := R) ∘ (Sum.swap : Fin F.dimension ⊕ Fin F.dimension → _)) :=
    HasSubst.X_comp _
  have hfamily :
      (fun j ↦ subst (Sum.elim f g) ((X (R := R) ∘ Sum.swap) j)) = Sum.elim g f := by
    funext j
    cases j <;> simp [subst_X hfg]
  simpa only [subst_comp_subst_apply hswap hfg, hfamily] using
    congrArg (subst (Sum.elim f g)) (F.law_comm i)

/-- The left unit law at any substitutable family. -/
@[simp]
theorem law_zero_left' {f : Fin F.dimension → MvPowerSeries σ R}
    (hf : HasSubst f) (i : Fin F.dimension) :
    (F.law i).subst (Sum.elim (fun _ ↦ 0) f) = f i := by
  have hleft : HasSubst (Sum.elim (fun _ : Fin F.dimension ↦ 0) (X (R := R))) :=
    (HasSubst.zero (σ := Fin F.dimension)).sumElim (HasSubst.X (σ := Fin F.dimension))
  have hfamily :
      (fun j : Fin F.dimension ⊕ Fin F.dimension ↦
        subst f (Sum.elim (fun _ ↦ 0) (X (R := R)) j)) = Sum.elim (fun _ ↦ 0) f := by
    funext j
    cases j <;> simp only [Sum.elim_inl, Sum.elim_inr, ← coe_substAlgHom hf,
      map_zero, substAlgHom_X]
  simpa only [subst_comp_subst_apply hleft hf, hfamily, subst_X hf] using
    congrArg (subst f) (F.law_zero_left i)

/-- The right unit law at any substitutable family, by commutativity. -/
@[simp]
theorem law_zero_right' {f : Fin F.dimension → MvPowerSeries σ R}
    (hf : HasSubst f) (i : Fin F.dimension) :
    (F.law i).subst (Sum.elim f (fun _ ↦ 0)) = f i :=
  (F.law_comm' HasSubst.zero hf i).trans (F.law_zero_left' hf i)

/-- Setting the second input block to zero leaves the first input unchanged. -/
@[simp]
theorem law_zero_right (i : Fin F.dimension) :
    (F.law i).subst (Sum.elim X (fun _ ↦ 0)) = X (R := R) i :=
  F.law_zero_right' HasSubst.X i

/-- Each coordinate of a formal Lie group law has zero constant coefficient. -/
@[simp]
theorem constantCoeff_law (i : Fin F.dimension) : (F.law i).constantCoeff = 0 := by
  have h := F.law_zero_left' (σ := Fin F.dimension) HasSubst.zero i
  rw [Sum.elim_lam_const_lam_const, ← Pi.zero_def, subst_zero_eq_C_constantCoeff] at h
  simpa using congrArg constantCoeff h

/-- The coordinate series of the law can be substituted into power series. -/
theorem hasSubst_law : HasSubst F.law :=
  hasSubst_of_constantCoeff_zero F.constantCoeff_law

/-- Renaming the variables of the coordinate series preserves substitutability. -/
theorem hasSubst_rename_law (e : Fin F.dimension ⊕ Fin F.dimension → σ) :
    HasSubst (fun i ↦ rename e (F.law i)) := by
  simpa only [rename_eq_subst, substAlgHom_apply] using
    F.hasSubst_law.comp (HasSubst.X_comp e)

/-- The first block of the linear part is the identity matrix, by the right unit law. -/
@[simp]
theorem coeff_law_single_inl (i j : Fin F.dimension) :
    coeff (Finsupp.single (Sum.inl j) 1) (F.law i) = if i = j then 1 else 0 := by
  have he : (fun k ↦ killCompl (R := R) Function.Embedding.inl (X k)) =
      (Sum.elim X (fun _ ↦ 0) : Fin F.dimension ⊕ Fin F.dimension → _) := by
    funext k
    rcases k with k | k
    · exact killCompl_X (e := Function.Embedding.inl) k
    · exact killCompl_X_eq_zero (e := Function.Embedding.inl) (by simp)
  have h := congrArg (coeff (Finsupp.single j 1)) (F.law_zero_right i)
  rw [← he, ← killCompl_eq_subst, coeff_killCompl, Finsupp.embDomain_single] at h
  simpa [coeff_index_single_X, eq_comm] using h

/-- The second block of the linear part is the identity matrix, by the left unit law. -/
@[simp]
theorem coeff_law_single_inr (i j : Fin F.dimension) :
    coeff (Finsupp.single (Sum.inr j) 1) (F.law i) = if i = j then 1 else 0 := by
  have he : (fun k ↦ killCompl (R := R) Function.Embedding.inr (X k)) =
      (Sum.elim (fun _ ↦ 0) X : Fin F.dimension ⊕ Fin F.dimension → _) := by
    funext k
    rcases k with k | k
    · exact killCompl_X_eq_zero (e := Function.Embedding.inr) (by simp)
    · exact killCompl_X (e := Function.Embedding.inr) k
  have h := congrArg (coeff (Finsupp.single j 1)) (F.law_zero_left i)
  rw [← he, ← killCompl_eq_subst, coeff_killCompl, Finsupp.embDomain_single] at h
  simpa [coeff_index_single_X, eq_comm] using h

/-- Associativity of the coordinate law at any three substitutable families. -/
theorem law_assoc' {f g h : Fin F.dimension → MvPowerSeries σ R}
    (hf : HasSubst f) (hg : HasSubst g) (hh : HasSubst h) (i : Fin F.dimension) :
    (F.law i).subst (Sum.elim (fun j ↦ (F.law j).subst (Sum.elim f g)) h) =
      (F.law i).subst (Sum.elim f (fun j ↦ (F.law j).subst (Sum.elim g h))) := by
  let a := Sum.elim f (Sum.elim g h)
  let e : Fin F.dimension ⊕ Fin F.dimension → Fin F.dimension ⊕ Fin F.dimension ⊕
      Fin F.dimension := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let left := Sum.elim (fun j ↦ rename e (F.law j))
    (X ∘ Sum.inr ∘ Sum.inr : Fin F.dimension → _)
  let right := Sum.elim (X ∘ Sum.inl)
    (fun j ↦ rename (Sum.inr : _ → Fin F.dimension ⊕ _) (F.law j))
  have ha : HasSubst a := hf.sumElim (hg.sumElim hh)
  have hl : HasSubst left := (F.hasSubst_rename_law e).sumElim (HasSubst.X_comp _)
  have hr : HasSubst right := (HasSubst.X_comp _).sumElim (F.hasSubst_rename_law Sum.inr)
  have he : a ∘ e = Sum.elim f g := by ext (j | j) <;> rfl
  have hleft : (fun j ↦ subst a (left j)) =
      Sum.elim (fun j ↦ (F.law j).subst (Sum.elim f g)) h := by
    funext j
    rcases j with j | j
    · exact (subst_rename e (F.law j) ha).trans (congrArg (fun b ↦ (F.law j).subst b) he)
    · exact subst_X ha _
  have hright : (fun j ↦ subst a (right j)) =
      Sum.elim f (fun j ↦ (F.law j).subst (Sum.elim g h)) := by
    funext j
    rcases j with j | j
    · exact subst_X ha _
    · exact subst_rename Sum.inr (F.law j) ha
  have hassoc : (F.law i).subst left = (F.law i).subst right := F.law_assoc i
  simpa only [subst_comp_subst_apply hl ha, subst_comp_subst_apply hr ha, hleft, hright]
    using congrArg (subst a) hassoc

end FormalLieGroup

end TauCeti
