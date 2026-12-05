/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.ZFSet
public import TauCeti.SetTheory.Forcing.BName.Check
public import TauCeti.SetTheory.Forcing.BName.Separated

/-!
# The two-valued universe of names is the universe of sets

Over the two-element algebra `Prop`, a Boolean-weighted name `x` denotes the set
`x.toZFSet = ZFSet.mk (x.val {⊤})`, the class of its valuation at the ultrafilter `{⊤}`. Boolean
equality and membership of names are then equality and membership of the sets they denote, and
every set is denoted by a name, for instance by the canonical name of a pre-set representing it.

This file extends that atomic agreement to all formulas of set theory: over a domain `D` of
two-valued names that denotes every set (for example any domain containing the canonical names),
the Boolean value of a formula, which is a proposition, holds exactly when the formula is satisfied
in Mathlib's universe of sets `ZFSet` at the sets denoted by the assigned names. In particular the
Boolean value of every axiom of ZFC is true. The universe of sets is that of the child-index
universe `w` of the names.

The separated quotient of the two-valued universe, by Boolean equality `⊤`, is therefore the
universe of sets: `TauCeti.Forcing.SeparatedBName.equivZFSet` identifies the two, and turns the
Boolean values of formulas over separated names into satisfaction in `ZFSet`. Over a nontrivial
complete Boolean algebra the separated quotient is still Boolean-valued
(`TauCeti.Forcing.SeparatedBName.exists_eqVal_eq`); only in the two-element algebra does it
become an ordinary model, and that model is the universe of sets.

## Main declarations

* `TauCeti.Forcing.BName.toZFSet`: the set denoted by a two-valued name.
* `TauCeti.Forcing.BName.toZFSet_eq_toZFSet_iff`, `TauCeti.Forcing.BName.toZFSet_mem_toZFSet_iff`:
  Boolean equality and membership of two-valued names are equality and membership of the sets
  they denote.
* `TauCeti.Forcing.BName.surjOn_toZFSet`: a domain containing the canonical names denotes every
  set.
* `TauCeti.Forcing.BName.truth_iff_realize`: agreement of the two-valued Boolean value of a
  formula with its satisfaction in `ZFSet`, with the forms
  `TauCeti.Forcing.BName.truth_iff_realize_formula` and
  `TauCeti.Forcing.BName.truth_iff_realize_sentence` for formulas and sentences, and
  `TauCeti.Forcing.BName.truth_of_mem_zfc` for the axioms of ZFC.
* `TauCeti.Forcing.SeparatedBName.equivZFSet`: the separated two-valued universe is the universe
  of sets, with `TauCeti.Forcing.SeparatedBName.truth_iff_realize`.

## References

* John L. Bell, *Set Theory: Boolean-Valued Models and Independence Proofs*, third edition,
  Oxford Logic Guides 47, Oxford University Press (2005), Chapter 1 (the two-valued case of the
  Boolean-valued universe).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14.
-/

public section

universe w

namespace TauCeti.Forcing

open FirstOrder Language BoundedFormula Set

namespace BName

/-! ### The set denoted by a two-valued name -/

/-- The set denoted by a name over the two-element algebra: the class of its valuation at the
ultrafilter `{⊤}`. -/
def toZFSet (x : BName.{0, w} Prop) : ZFSet.{w} :=
  ZFSet.mk (x.val {⊤})

theorem toZFSet_def (x : BName.{0, w} Prop) : x.toZFSet = ZFSet.mk (x.val {⊤}) :=
  (rfl)

/-- Two two-valued names denote the same set exactly when they are Boolean-equal. -/
@[simp]
theorem toZFSet_eq_toZFSet_iff {x y : BName.{0, w} Prop} : x.toZFSet = y.toZFSet ↔ eqVal x y := by
  rw [toZFSet_def, toZFSet_def, ZFSet.eq, eqVal_iff_val_equiv]

/-- The set denoted by one two-valued name is a member of the set denoted by another exactly when
the first name is a Boolean member of the second. -/
@[simp]
theorem toZFSet_mem_toZFSet_iff {x y : BName.{0, w} Prop} :
    x.toZFSet ∈ y.toZFSet ↔ memVal x y := by
  rw [toZFSet_def, toZFSet_def, ZFSet.mk_mem_iff, memVal_iff_val_mem]

/-- The canonical name of a pre-set denotes the set it represents. -/
@[simp]
theorem toZFSet_toBName (x : PSet.{w}) : (x.toBName : BName.{0, w} Prop).toZFSet = ZFSet.mk x :=
  ZFSet.sound (PSet.toBName_val_equiv x rfl)

/-- A domain of two-valued names containing the canonical names of all pre-sets denotes every
set. -/
theorem surjOn_toZFSet {D : Set (BName.{0, w} Prop)} (hD : range PSet.toBName ⊆ D) :
    SurjOn toZFSet D univ := fun z _ ↦
  ⟨z.out.toBName, hD (mem_range_self _), by rw [toZFSet_toBName, ZFSet.mk_out]⟩

theorem toZFSet_surjective : Function.Surjective (toZFSet : BName.{0, w} Prop → ZFSet.{w}) :=
  surjOn_univ.1 (surjOn_toZFSet (subset_univ _))

/-! ### Agreement of two-valued truth with satisfaction in the universe of sets -/

variable {D : Set (BName.{0, w} Prop)} {α : Type*} {n : ℕ}

/-- **The two-valued Boolean value is truth in the universe of sets.** Over a domain `D` of
two-valued names denoting every set, the Boolean value of a bounded formula of set theory holds
exactly when the formula is satisfied in `ZFSet` at the sets denoted by the assigned names. -/
theorem truth_iff_realize (hD : SurjOn toZFSet D univ) (φ : Language.set.BoundedFormula α n)
    (v : α → D) (xs : Fin n → D) :
    truth D φ v xs ↔ φ.Realize (fun a ↦ (v a).val.toZFSet) fun i ↦ (xs i).val.toZFSet := by
  -- The assignment of sets to all variables is that of names, followed by `toZFSet`.
  have he {m : ℕ} (ys : Fin m → D) :
      Sum.elim (fun a ↦ (v a).val.toZFSet) (fun i ↦ (ys i).val.toZFSet) =
        fun x ↦ (Sum.elim v ys x).val.toZFSet :=
    (Sum.comp_elim (fun d : D ↦ d.val.toZFSet) v ys).symm
  induction φ with
  | falsum =>
    -- `realize_bot` is stated for `⊥`, which is `falsum` by definition.
    rw [truth_falsum, Prop.bot_eq_false]
    exact realize_bot.symm
  | equal t₁ t₂ =>
    obtain ⟨a, rfl⟩ := t₁.exists_eq_var_of_isRelational
    obtain ⟨b, rfl⟩ := t₂.exists_eq_var_of_isRelational
    -- `realize_bdEqual` is stated for `Term.bdEqual`, which is `equal` by definition.
    refine Iff.trans ?_ (realize_bdEqual _ _).symm
    simp only [truth_equal, Term.realize_var, Term.toVar_var, he, toZFSet_eq_toZFSet_iff]
  | @rel _ l R ts =>
    obtain rfl : l = 2 := by cases R; rfl
    obtain ⟨a, ha⟩ := (ts 0).exists_eq_var_of_isRelational
    obtain ⟨b, hb⟩ := (ts 1).exists_eq_var_of_isRelational
    -- `realize_rel` is stated for `Relations.boundedFormula`, which is `rel` by definition.
    refine Iff.trans ?_ realize_rel.symm
    rw [truth_rel]
    cases R
    simp only [ZFSet.relMap_mem, ha, hb, Term.realize_var, Term.toVar_var, he,
      toZFSet_mem_toZFSet_iff]
  | imp φ ψ ih₁ ih₂ => simp only [truth_imp, himp_iff_imp, realize_imp, ih₁, ih₂]
  | all φ ih =>
    -- Both sides quantify over the sets denoted by the names in `D`, which are all sets.
    have hsnoc (d : D) :
        (fun i ↦ (Fin.snoc (α := fun _ ↦ D) xs d i).val.toZFSet) =
          Fin.snoc (α := fun _ ↦ ZFSet) (fun i ↦ (xs i).val.toZFSet) d.val.toZFSet :=
      Fin.comp_snoc (fun d : D ↦ d.val.toZFSet) xs d
    rw [truth_all, iInf_Prop_eq, realize_all]
    simp only [ih, hsnoc]
    refine ⟨fun h z ↦ ?_, fun h d ↦ h _⟩
    obtain ⟨d, hd, rfl⟩ := hD (mem_univ z)
    exact h ⟨d, hd⟩

/-- **The two-valued Boolean value is truth in the universe of sets**, for formulas. -/
theorem truth_iff_realize_formula (hD : SurjOn toZFSet D univ) (φ : Language.set.Formula α)
    (v : α → D) : truth D φ v finZeroElim ↔ φ.Realize fun a ↦ (v a).val.toZFSet := by
  rw [Formula.Realize, truth_iff_realize hD]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

/-- **The two-valued Boolean value is truth in the universe of sets**, for sentences: the Boolean
value of a sentence holds exactly when the sentence holds in `ZFSet`. -/
theorem truth_iff_realize_sentence (hD : SurjOn toZFSet D univ) (φ : Language.set.Sentence) :
    truth D φ isEmptyElim finZeroElim ↔ ZFSet.{w} ⊨ φ := by
  rw [Sentence.Realize, truth_iff_realize_formula hD]
  exact iff_of_eq (congrArg (Formula.Realize φ) (Subsingleton.elim _ _))

/-- Over a domain of two-valued names denoting every set, the Boolean value of every axiom of ZFC
is true. -/
theorem truth_of_mem_zfc (hD : SurjOn toZFSet D univ) {φ : Language.set.Sentence}
    (hφ : φ ∈ Theory.zfc) : truth D φ isEmptyElim finZeroElim :=
  (truth_iff_realize_sentence hD φ).2 (Theory.realize_sentence_of_mem Theory.zfc hφ)

end BName

/-! ### The separated two-valued universe -/

namespace SeparatedBName

/-- In the two-element algebra, separated names are sets: the separated name of a name `x`
corresponds to the set `x.toZFSet` it denotes, and a set `ZFSet.mk y` to the separated name of the
canonical name of `y`. -/
noncomputable def equivZFSet : SeparatedBName.{0, w} Prop ≃ ZFSet.{w} where
  toFun := lift BName.toZFSet fun _ _ h ↦ BName.toZFSet_eq_toZFSet_iff.2 (of_eq_true h)
  invFun z := mk z.out.toBName
  left_inv a := by
    induction a using ind with
    | h x =>
      rw [lift_mk, mk_eq_mk]
      refine eq_true (BName.toZFSet_eq_toZFSet_iff.1 ?_)
      rw [BName.toZFSet_toBName, ZFSet.mk_out]
  right_inv z := by rw [lift_mk, BName.toZFSet_toBName, ZFSet.mk_out]

@[simp]
theorem equivZFSet_mk (x : BName.{0, w} Prop) : equivZFSet (mk x) = x.toZFSet :=
  lift_mk _ _ x

/-- The set represented by a pre-set corresponds to the separated name of its canonical name. -/
@[simp]
theorem equivZFSet_symm_mk (y : PSet.{w}) : equivZFSet.symm (ZFSet.mk y) = mk y.toBName := by
  rw [Equiv.symm_apply_eq, equivZFSet_mk, BName.toZFSet_toBName]

/-- Over the two-element algebra, Boolean equality of separated names is equality. -/
@[simp]
theorem eqVal_iff_eq {a b : SeparatedBName.{0, w} Prop} : eqVal a b ↔ a = b := by
  rw [← eqVal_eq_top_iff, Prop.top_eq_true, eq_iff_iff, iff_true]

/-- Over the two-element algebra, Boolean membership of separated names is membership of the sets
they correspond to. -/
@[simp]
theorem memVal_iff_equivZFSet_mem {a b : SeparatedBName.{0, w} Prop} :
    memVal a b ↔ equivZFSet a ∈ equivZFSet b := by
  induction a using ind
  induction b using ind
  rw [memVal_mk_mk, equivZFSet_mk, equivZFSet_mk, BName.toZFSet_mem_toZFSet_iff]

/-- **The separated two-valued universe is the universe of sets**: the Boolean value of a bounded
formula of set theory over all separated names holds exactly when the formula is satisfied in
`ZFSet` at the corresponding sets. -/
theorem truth_iff_realize {α : Type*} {n : ℕ} (φ : Language.set.BoundedFormula α n)
    (v : α → (univ : Set (SeparatedBName.{0, w} Prop))) (xs : Fin n → univ) :
    truth univ φ v xs ↔
      φ.Realize (fun a ↦ equivZFSet (v a).val) fun i ↦ equivZFSet (xs i).val := by
  obtain ⟨v₀, rfl⟩ := exists_restrict_comp_eq v
  obtain ⟨xs₀, rfl⟩ := exists_restrict_comp_eq xs
  rw [truth_restrict (mapsTo_preimage mk univ) mk_surjective.surjOn_preimage,
    BName.truth_iff_realize (D := mk ⁻¹' univ) (BName.surjOn_toZFSet fun _ _ ↦ mem_univ _)]
  simp only [Function.comp_apply, MapsTo.val_restrict_apply, equivZFSet_mk]

end SeparatedBName

end TauCeti.Forcing
