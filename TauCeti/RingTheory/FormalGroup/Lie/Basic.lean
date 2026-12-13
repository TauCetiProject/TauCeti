/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FormalGroup.Basic
public import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# Commutative formal Lie groups

`FormalLieGroup` bundles the dimension and coordinate series of a commutative
formal group law over a commutative ring. The axioms use `MvPowerSeries.subst`
for composition and `MvPowerSeries.rename` to place the inner laws in the
appropriate variable blocks for associativity. Use `FormalLieGroup.hasSubst_law`,
`FormalLieGroup.hasSubst_law_subst` and `FormalLieGroup.law_assoc'` to compose laws,
`FormalLieGroup.law_law_law_comm'` to interchange two pairs of inputs, and
`FormalLieGroup.coeff_single_inl_law` and `FormalLieGroup.coeff_single_inr_law` to read off the
linear part `X + Y`.

The comparison `FormalGroup.toFormalLieGroup` turns a commutative Mathlib `FormalGroup`
into a formal Lie group of dimension one, and `FormalGroup.toFormalLieGroup_law_subst` computes
substitution in its coordinate law. The substituted laws extend the one-dimensional API:
`FormalGroup.comm'`, `FormalGroup.assoc'`, `FormalGroup.zero_add`, and `FormalGroup.add_zero`.

## References

* J. Stix, *A course on finite flat group schemes and p-divisible groups* (2012), §10.2.2, p. 59.
-/

public section

open MvPowerSeries

namespace TauCeti

/-- A commutative formal Lie group in coordinates over `R`. The two blocks of
variables of each coordinate series represent the two inputs to the group law. -/
@[ext]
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

attribute [simp] FormalLieGroup.law_comm

namespace FormalLieGroup

variable {R : Type*} [CommRing R]

private theorem subst_rename_formalGroup (F : FormalGroup R)
    {τ : Type*} {g : Fin 1 ⊕ Fin 1 → MvPowerSeries τ R} (hg : HasSubst g) :
    (rename (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm F.toPowerSeries).subst g =
      F.toPowerSeries.subst ![g (Sum.inl 0), g (Sum.inr 0)] := by
  rw [subst_rename _ _ hg]
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem rename_formalGroup_eq_subst (F : FormalGroup R)
    {τ : Type} (k : Fin 1 ⊕ Fin 1 → τ) :
    rename k (rename (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm F.toPowerSeries) =
      F.toPowerSeries.subst ![X (k (Sum.inl 0)), X (k (Sum.inr 0))] := by
  rw [rename_eq_subst]
  exact subst_rename_formalGroup F (HasSubst.X_comp k)

private theorem hasSubst_rename_formalGroup (F : FormalGroup R) :
    HasSubst (fun _ : Fin 1 ↦
      rename (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm F.toPowerSeries) :=
  hasSubst_of_constantCoeff_zero fun _ ↦ (constantCoeff_rename _ _).trans F.zero_constantCoeff

/-- The dimension-one formal Lie group of a commutative formal group law `F`,
with its two variables placed in the left and right input blocks (Stix, §10.2.2). -/
noncomputable def _root_.FormalGroup.toFormalLieGroup (F : FormalGroup R) [F.IsComm] :
    FormalLieGroup R where
  dimension := 1
  law _ := rename (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm F.toPowerSeries
  law_zero_left i := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [subst_rename_formalGroup F (HasSubst.zero.sumElim HasSubst.X)]
    simpa only [Sum.elim_inl, Sum.elim_inr] using F.zero_add (PowerSeries.HasSubst.X 0)
  law_assoc _ := by
    have hleft := ((hasSubst_rename_formalGroup F).rename
      (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl))).sumElim
        (HasSubst.X_comp (Sum.inr ∘ Sum.inr : Fin 1 → Fin 1 ⊕ (Fin 1 ⊕ Fin 1)))
    have hright := (HasSubst.X_comp (Sum.inl : Fin 1 → Fin 1 ⊕ (Fin 1 ⊕ Fin 1))).sumElim
      ((hasSubst_rename_formalGroup F).rename Sum.inr)
    rw [subst_rename_formalGroup F hleft, subst_rename_formalGroup F hright]
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, rename_formalGroup_eq_subst]
    exact F.assoc' (PowerSeries.HasSubst.X _) (PowerSeries.HasSubst.X _) (PowerSeries.HasSubst.X _)
  law_comm _ := by
    rw [subst_rename_formalGroup F (HasSubst.X_comp Sum.swap)]
    simpa only [Function.comp_apply, Sum.swap_inl, Sum.swap_inr, rename_id, AlgHom.id_apply] using
      (F.comm' (f := X (Sum.inr (0 : Fin 1))) (g := X (Sum.inl (0 : Fin 1)))
        (PowerSeries.HasSubst.X _) (PowerSeries.HasSubst.X _)).trans
        (rename_formalGroup_eq_subst F id).symm

/-- The formal Lie group built from a commutative formal group law has dimension `1`. -/
@[simp]
theorem _root_.FormalGroup.toFormalLieGroup_dimension (F : FormalGroup R) [F.IsComm] :
    F.toFormalLieGroup.dimension = 1 := by
  rw [FormalGroup.toFormalLieGroup]

/-- The sole coordinate law of `toFormalLieGroup F` is the relabelled series of `F`.
The two singleton variable blocks are identified using `toFormalLieGroup_dimension`. -/
@[simp]
theorem _root_.FormalGroup.toFormalLieGroup_law (F : FormalGroup R) [F.IsComm]
    (i : Fin F.toFormalLieGroup.dimension) :
    F.toFormalLieGroup.law i =
      rename ((finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm.trans
        (Equiv.sumCongr (finCongr F.toFormalLieGroup_dimension.symm)
          (finCongr F.toFormalLieGroup_dimension.symm))) F.toPowerSeries := by
  have hcast : finCongr F.toFormalLieGroup_dimension.symm = Equiv.refl (Fin 1) :=
    finCongr_refl _
  have he : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm.trans
      (Equiv.sumCongr (finCongr F.toFormalLieGroup_dimension.symm)
        (finCongr F.toFormalLieGroup_dimension.symm)) = finSumFinEquiv.symm := by
    calc
      _ = finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)) :=
        congrArg₂ (fun e f ↦ finSumFinEquiv.symm.trans (Equiv.sumCongr e f)) hcast hcast
      _ = _ := by rw [Equiv.sumCongr_refl, Equiv.trans_refl]
  -- The law on the left is the renamed series by definition.
  exact congrArg (fun e : Fin 2 ≃ Fin 1 ⊕ Fin 1 ↦ rename e F.toPowerSeries) he.symm

/-- Substituting into the law of `toFormalLieGroup F` evaluates `F` at the two singleton
block values. The family `g` must be admissible for substitution. -/
@[simp↓]
theorem _root_.FormalGroup.toFormalLieGroup_law_subst (F : FormalGroup R) [F.IsComm]
    (i : Fin F.toFormalLieGroup.dimension) {τ : Type*}
    {g : Fin F.toFormalLieGroup.dimension ⊕ Fin F.toFormalLieGroup.dimension → MvPowerSeries τ R}
    (hg : HasSubst g) :
    (F.toFormalLieGroup.law i).subst g =
      F.toPowerSeries.subst ![g (Sum.inl ⟨0, by simp⟩), g (Sum.inr ⟨0, by simp⟩)] :=
  subst_rename_formalGroup F hg

variable {σ : Type*} (F : FormalLieGroup R)

/-- Commutativity of the coordinate law at any two substitutable families. -/
theorem law_comm' {f g : Fin F.dimension → MvPowerSeries σ R}
    (hf : HasSubst f) (hg : HasSubst g) (i : Fin F.dimension) :
    (F.law i).subst (Sum.elim g f) = (F.law i).subst (Sum.elim f g) := by
  have hswap : rename Sum.swap (F.law i) = F.law i := by
    rw [rename_eq_subst, F.law_comm]
  simpa only [subst_rename _ _ (hf.sumElim hg), Sum.elim_swap] using
    congrArg (subst (Sum.elim f g)) hswap

/-- The left unit law at any substitutable family. -/
@[simp]
theorem law_zero_left' {f : Fin F.dimension → MvPowerSeries σ R}
    (hf : HasSubst f) (i : Fin F.dimension) :
    (F.law i).subst (Sum.elim (fun _ ↦ 0) f) = f i := by
  have hleft : HasSubst (Sum.elim (fun _ : Fin F.dimension ↦ 0) (X (R := R))) :=
    (HasSubst.zero (σ := Fin F.dimension)).sumElim (HasSubst.X (σ := Fin F.dimension))
  have hfamily : (fun j ↦ subst f (Sum.elim (fun _ : Fin F.dimension ↦ 0) (X (R := R)) j)) =
      Sum.elim (fun _ ↦ 0) f := by
    rw [← Function.comp_def, Sum.comp_elim]
    simp only [Function.comp_def, ← coe_substAlgHom hf, map_zero, substAlgHom_X]
  simpa only [subst_comp_subst_apply hleft hf, hfamily, subst_X hf] using
    congrArg (subst f) (F.law_zero_left i)

/-- The right unit law at any substitutable family, by commutativity. -/
@[simp]
theorem law_zero_right' {f : Fin F.dimension → MvPowerSeries σ R}
    (hf : HasSubst f) (i : Fin F.dimension) :
    (F.law i).subst (Sum.elim f (fun _ ↦ 0)) = f i :=
  (F.law_comm' HasSubst.zero hf i).trans (F.law_zero_left' hf i)

/-- Setting the second input block to zero leaves the first input unchanged. -/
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

/-- The value `F(f, g)` of the law at substitutable families `f` and `g` is substitutable. -/
theorem hasSubst_law_subst {f g : Fin F.dimension → MvPowerSeries σ R}
    (hf : HasSubst f) (hg : HasSubst g) :
    HasSubst fun j ↦ (F.law j).subst (Sum.elim f g) := by
  simpa only [substAlgHom_apply] using F.hasSubst_law.comp (hf.sumElim hg)

/-- Restricting the law to the first input gives the corresponding variable. -/
@[simp] theorem killCompl_inl_law (i : Fin F.dimension) :
    killCompl Function.Embedding.inl (F.law i) = X i := by
  simpa only [subst_sumElim_X_zero] using F.law_zero_right i

/-- Restricting the law to the second input gives the corresponding variable. -/
@[simp] theorem killCompl_inr_law (i : Fin F.dimension) :
    killCompl Function.Embedding.inr (F.law i) = X i := by
  simpa only [subst_sumElim_zero_X] using F.law_zero_left i

/-- A pure first-block coefficient of the law equals the corresponding coefficient of `X i`. -/
theorem coeff_embDomain_inl_law (i : Fin F.dimension) (n : Fin F.dimension →₀ ℕ) :
    coeff (n.embDomain Function.Embedding.inl) (F.law i) = coeff n (X i) := by
  rw [← coeff_killCompl, F.killCompl_inl_law]

/-- A pure second-block coefficient of the law equals the corresponding coefficient of `X i`. -/
theorem coeff_embDomain_inr_law (i : Fin F.dimension) (n : Fin F.dimension →₀ ℕ) :
    coeff (n.embDomain Function.Embedding.inr) (F.law i) = coeff n (X i) := by
  rw [← coeff_killCompl, F.killCompl_inr_law]

/-- The first block of the linear part is the identity matrix, by the right unit law. -/
@[simp] theorem coeff_single_inl_law (i j : Fin F.dimension) :
    coeff (Finsupp.single (Sum.inl j) 1) (F.law i) = if i = j then 1 else 0 := by
  simpa only [Finsupp.embDomain_single, Function.Embedding.inl_apply, coeff_index_single_X,
    eq_comm] using F.coeff_embDomain_inl_law i (Finsupp.single j 1)

/-- The second block of the linear part is the identity matrix, by the left unit law. -/
@[simp] theorem coeff_single_inr_law (i j : Fin F.dimension) :
    coeff (Finsupp.single (Sum.inr j) 1) (F.law i) = if i = j then 1 else 0 := by
  simpa only [Finsupp.embDomain_single, Function.Embedding.inr_apply, coeff_index_single_X,
    eq_comm] using F.coeff_embDomain_inr_law i (Finsupp.single j 1)

/-- Associativity of the coordinate law at any three substitutable families. -/
theorem law_assoc' {f g h : Fin F.dimension → MvPowerSeries σ R}
    (hf : HasSubst f) (hg : HasSubst g) (hh : HasSubst h) (i : Fin F.dimension) :
    (F.law i).subst (Sum.elim (fun j ↦ (F.law j).subst (Sum.elim f g)) h) =
      (F.law i).subst (Sum.elim f (fun j ↦ (F.law j).subst (Sum.elim g h))) := by
  let a := Sum.elim f (Sum.elim g h)
  let e : _ → Fin F.dimension ⊕ Fin F.dimension ⊕ Fin F.dimension :=
    Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let left := Sum.elim (fun j ↦ rename e (F.law j))
    (X ∘ Sum.inr ∘ Sum.inr : Fin F.dimension → _)
  let right := Sum.elim (X ∘ Sum.inl)
    (fun j ↦ rename (Sum.inr : _ → Fin F.dimension ⊕ _) (F.law j))
  have ha : HasSubst a := hf.sumElim (hg.sumElim hh)
  have hl : HasSubst left := (F.hasSubst_law.rename e).sumElim (HasSubst.X_comp _)
  have hr : HasSubst right := (HasSubst.X_comp _).sumElim (F.hasSubst_law.rename Sum.inr)
  have he : a ∘ e = Sum.elim f g := by
    simp only [e, Sum.comp_elim, ← Function.comp_assoc, a, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hleft : (fun j ↦ subst a (left j)) =
      Sum.elim (fun j ↦ (F.law j).subst (Sum.elim f g)) h := by
    simp only [left, ← Function.comp_def (subst a), Sum.comp_elim]
    simp only [Function.comp_def, subst_rename _ _ ha, subst_X ha]
    rw [← Function.comp_def a e, he]
    simp only [a, Sum.elim_inr]
  have hright : (fun j ↦ subst a (right j)) =
      Sum.elim f (fun j ↦ (F.law j).subst (Sum.elim g h)) := by
    simp only [right, ← Function.comp_def (subst a), Sum.comp_elim]
    simp only [Function.comp_def, subst_rename _ _ ha, subst_X ha, a, Sum.elim_inl, Sum.elim_inr]
  have hassoc : (F.law i).subst left = (F.law i).subst right := F.law_assoc i
  simpa only [subst_comp_subst_apply hl ha, subst_comp_subst_apply hr ha, hleft, hright]
    using congrArg (subst a) hassoc

/-- The interchange identity for `F.law` on four inputs satisfying `HasSubst`. -/
theorem law_law_law_comm' {f g h k : Fin F.dimension → MvPowerSeries σ R}
    (hf : HasSubst f) (hg : HasSubst g) (hh : HasSubst h) (hk : HasSubst k)
    (i : Fin F.dimension) :
    (F.law i).subst (Sum.elim (fun j ↦ (F.law j).subst (Sum.elim f g))
      (fun j ↦ (F.law j).subst (Sum.elim h k))) =
    (F.law i).subst (Sum.elim (fun j ↦ (F.law j).subst (Sum.elim f h))
      (fun j ↦ (F.law j).subst (Sum.elim g k))) := by
  let op (a b : Fin F.dimension → MvPowerSeries σ R) j :=
    (F.law j).subst (Sum.elim a b)
  have hassoc {a b c : Fin F.dimension → MvPowerSeries σ R}
      (ha : HasSubst a) (hb : HasSubst b) (hc : HasSubst c) :
      op (op a b) c = op a (op b c) :=
    funext (F.law_assoc' ha hb hc)
  have hcomm : op g h = op h g := funext (F.law_comm' hh hg)
  calc
    op (op f g) (op h k) i = op f (op g (op h k)) i :=
      F.law_assoc' hf hg (F.hasSubst_law_subst hh hk) i
    _ = op f (op (op g h) k) i := by rw [← hassoc hg hh hk]
    _ = op f (op (op h g) k) i := by rw [hcomm]
    _ = op f (op h (op g k)) i := by rw [hassoc hh hg hk]
    _ = op (op f h) (op g k) i := (F.law_assoc' hf hh (F.hasSubst_law_subst hg hk) i).symm

end FormalLieGroup

end TauCeti
