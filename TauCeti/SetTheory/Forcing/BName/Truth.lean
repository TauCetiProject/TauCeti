/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory
public import TauCeti.ModelTheory.Syntax
public import TauCeti.SetTheory.Forcing.BName

/-!
# Boolean values of formulas of set theory

Given a set `D` of Boolean-weighted names over a complete lattice of truth values `B`, every
formula of the first-order language of set theory `FirstOrder.Language.set` receives a Boolean
value once its free and bound variables are assigned names in `D`. Logical equality is
interpreted by Boolean equality `TauCeti.Forcing.BName.eqVal`, membership by Boolean membership
`TauCeti.Forcing.BName.memVal`, implication by Heyting implication, and the universal quantifier
by the infimum over `D`: the quantifiers range over the stated domain `D`, not over all names.
The Boolean-valued universe of set theory takes `D` to be all names; comparison with forcing over
a ground model takes it to be the translated ground names.

As for `TauCeti.Forcing.BName.eqVal`, the definition and the structural lemmas only use that `B` is
a frame; the derived connectives `⊓`, `⊔`, `⇔` and `∃` take their classical values when `B` is a
complete Boolean algebra.

The Boolean value commutes with Mathlib's syntactic operations on bounded formulas: relabelling of
variables (`BoundedFormula.relabel`), lifting of bound variables (`BoundedFormula.liftAt`) and
capture-avoiding substitution of terms for free variables (`BoundedFormula.subst`). It is
extensional: replacing the assigned names by Boolean-equal ones changes the value by at most the
value of those equalities.

## Main declarations

* `TauCeti.Forcing.BName.truth D φ v xs`: the Boolean value of the bounded formula `φ`, with its
  free variables assigned by `v` and its bound variables by `xs`, the quantifiers ranging over `D`.
* `TauCeti.Forcing.BName.truth_relabel`, `TauCeti.Forcing.BName.truth_liftAt` and
  `TauCeti.Forcing.BName.truth_subst`: the Boolean value under relabelling, lifting and
  substitution.
* `TauCeti.Forcing.BName.inf_truth_le_truth`: extensionality of the Boolean value under
  Boolean-equal assignments; `TauCeti.Forcing.BName.truth_congr` is the case of equality value
  `⊤`.
* `TauCeti.Forcing.BName.truth_eq_truth_of_eqVal_eq_top`: two sets of names with the same members
  up to Boolean equality `⊤` give formulas the same Boolean values.
* `TauCeti.Forcing.BName.iInf_eqVal_himp_truth`, `TauCeti.Forcing.BName.iSup_eqVal_inf_truth`:
  the one-point rules `⟦∀ x, x = c → φ(x)⟧ = ⟦φ(c)⟧` and `⟦∃ x, x = c ∧ φ(x)⟧ = ⟦φ(c)⟧` for a
  name `c` of the domain.

## Implementation notes

The proofs of `TauCeti.Forcing.BName.truth_mapTermRel_add_castLE`,
`TauCeti.Forcing.BName.truth_liftAt` and `TauCeti.Forcing.BName.truth_subst` follow those of
Mathlib's `FirstOrder.Language.BoundedFormula.realize_mapTermRel_add_castLe`,
`FirstOrder.Language.BoundedFormula.realize_liftAt` and
`FirstOrder.Language.BoundedFormula.realize_subst` for two-valued semantics.

## References

* John L. Bell, *Set Theory: Boolean-Valued Models and Independence Proofs*, third edition,
  Oxford Logic Guides 47, Oxford University Press (2005), Chapter 1.
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14.
* Jesse Michael Han and Floris van Doorn, *A formal proof of the independence of the continuum
  hypothesis*, CPP 2020: the Flypitch project formalizes Boolean values of first-order formulas
  over Boolean-valued names in Lean 3.
-/

public section

universe v w

namespace TauCeti.Forcing

namespace BName

open FirstOrder Language BoundedFormula

variable {B : Type v} (D : Set (BName.{v, w} B)) {α β : Type*} {n : ℕ}

section Frame

variable [Order.Frame B]

/-- The Boolean value of a bounded formula of set theory, with its free variables assigned names
by `v` and its bound variables by `xs`, the quantifiers ranging over the set `D` of names. Logical
equality is Boolean equality, membership is Boolean membership, implication is Heyting implication
and `∀` is the infimum over `D`. -/
def truth : ∀ {n : ℕ}, Language.set.BoundedFormula α n → (α → D) → (Fin n → D) → B
  | _, falsum, _, _ => ⊥
  | _, equal t₁ t₂, v, xs => eqVal (Sum.elim v xs t₁.toVar).val (Sum.elim v xs t₂.toVar).val
  | _, rel .mem ts, v, xs =>
      memVal (Sum.elim v xs (ts 0).toVar).val (Sum.elim v xs (ts 1).toVar).val
  | _, imp φ ψ, v, xs => truth φ v xs ⇨ truth ψ v xs
  | _, all φ, v, xs => ⨅ d : D, truth φ v (Fin.snoc xs d)

variable {D} {v : α → D} {xs : Fin n → D}

@[simp]
theorem truth_falsum : truth D (falsum : Language.set.BoundedFormula α n) v xs = ⊥ := by
  rw [truth]

@[simp]
theorem truth_bot : truth D (⊥ : Language.set.BoundedFormula α n) v xs = ⊥ :=
  truth_falsum

/-- Logical equality is interpreted by Boolean equality. -/
@[simp]
theorem truth_equal (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    truth D (equal t₁ t₂) v xs =
      eqVal (Sum.elim v xs t₁.toVar).val (Sum.elim v xs t₂.toVar).val := by
  rw [truth]

@[simp]
theorem truth_bdEqual (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    truth D (t₁.bdEqual t₂) v xs =
      eqVal (Sum.elim v xs t₁.toVar).val (Sum.elim v xs t₂.toVar).val :=
  truth_equal t₁ t₂

/-- The membership symbol is interpreted by Boolean membership. -/
@[simp]
theorem truth_rel (R : Language.set.Relations 2) (ts : Fin 2 → Language.set.Term (α ⊕ Fin n)) :
    truth D (rel R ts) v xs =
      memVal (Sum.elim v xs (ts 0).toVar).val (Sum.elim v xs (ts 1).toVar).val := by
  cases R
  rw [truth]

@[simp]
theorem truth_mem_boundedFormula₂ (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    truth D (mem.boundedFormula₂ t₁ t₂) v xs =
      memVal (Sum.elim v xs t₁.toVar).val (Sum.elim v xs t₂.toVar).val :=
  truth_rel _ _

@[simp]
theorem truth_imp (φ ψ : Language.set.BoundedFormula α n) :
    truth D (φ.imp ψ) v xs = truth D φ v xs ⇨ truth D ψ v xs := by
  rw [truth]

/-- The universal quantifier is interpreted by the infimum over the domain `D`. -/
@[simp]
theorem truth_all (φ : Language.set.BoundedFormula α (n + 1)) :
    truth D φ.all v xs = ⨅ d : D, truth D φ v (Fin.snoc xs d) := by
  rw [truth]

@[simp]
theorem truth_not (φ : Language.set.BoundedFormula α n) :
    truth D φ.not v xs = (truth D φ v xs)ᶜ := by
  simp [BoundedFormula.not]

@[simp]
theorem truth_top : truth D (⊤ : Language.set.BoundedFormula α n) v xs = ⊤ := by
  simp [top_def]

/-! ### Syntactic operations on formulas -/

theorem truth_castLE_of_eq {m : ℕ} (h : m = n) {h' : m ≤ n}
    (φ : Language.set.BoundedFormula α m) (v : α → D) (xs : Fin n → D) :
    truth D (φ.castLE h') v xs = truth D φ v (xs ∘ Fin.cast h) := by
  subst h
  rw [castLE_rfl, Fin.cast_refl, Function.comp_id]

/-- The Boolean value of a formula is unchanged by a map of terms and relation symbols that
preserves the names assigned to the terms. -/
theorem truth_mapTermRel_id
    {ft : ∀ n, Language.set.Term (α ⊕ Fin n) → Language.set.Term (β ⊕ Fin n)}
    {fr : ∀ n, Language.set.Relations n → Language.set.Relations n}
    (φ : Language.set.BoundedFormula α n) {v : α → D} {v' : β → D} (xs : Fin n → D)
    (h : ∀ (n) (t : Language.set.Term (α ⊕ Fin n)) (xs : Fin n → D),
      Sum.elim v' xs (ft n t).toVar = Sum.elim v xs t.toVar) :
    truth D (φ.mapTermRel ft fr fun _ ↦ id) v' xs = truth D φ v xs := by
  induction φ with
  | falsum => simp only [mapTermRel, truth_falsum]
  | equal => simp only [mapTermRel, truth_equal, h]
  | @rel _ l R _ =>
    obtain rfl : l = 2 := by cases R; rfl
    simp only [mapTermRel, truth_rel, h]
  | imp _ _ ih₁ ih₂ => simp only [mapTermRel, truth_imp, ih₁, ih₂]
  | all _ ih => simp only [mapTermRel, truth_all, id, ih]

/-- The Boolean value of a formula under a map of terms and relation symbols that adds `k` new
bound variables in front, for assignments of free variables that may depend on the names of
those new bound variables. -/
theorem truth_mapTermRel_add_castLE {k : ℕ}
    {ft : ∀ n, Language.set.Term (α ⊕ Fin n) → Language.set.Term (β ⊕ Fin (k + n))}
    {fr : ∀ n, Language.set.Relations n → Language.set.Relations n}
    (φ : Language.set.BoundedFormula α n) (v : ∀ {n}, (Fin (k + n) → D) → α → D) {v' : β → D}
    (xs : Fin (k + n) → D)
    (h : ∀ (n) (t : Language.set.Term (α ⊕ Fin n)) (xs : Fin (k + n) → D),
      Sum.elim v' xs (ft n t).toVar = Sum.elim (v xs) (xs ∘ Fin.natAdd k) t.toVar)
    (hv : ∀ (n) (xs : Fin (k + n) → D) (d : D), v (n := n + 1) (Fin.snoc xs d) = v xs) :
    truth D (φ.mapTermRel ft fr fun _ ↦ castLE (add_assoc _ _ _).symm.le) v' xs =
      truth D φ (v xs) (xs ∘ Fin.natAdd k) := by
  induction φ with
  | falsum => simp only [mapTermRel, truth_falsum]
  | equal => simp only [mapTermRel, truth_equal, h]
  | @rel _ l R _ =>
    obtain rfl : l = 2 := by cases R; rfl
    simp only [mapTermRel, truth_rel, h]
  | imp _ _ ih₁ ih₂ => simp only [mapTermRel, truth_imp, ih₁, ih₂]
  | all _ ih => simp [mapTermRel, ih, hv, Fin.snoc_comp_natAdd]

/-- The Boolean value of a relabelled formula. -/
@[simp]
theorem truth_relabel {m : ℕ} (g : α → β ⊕ Fin m) (φ : Language.set.BoundedFormula α n)
    (v : β → D) (xs : Fin (m + n) → D) :
    truth D (φ.relabel g) v xs =
      truth D φ (Sum.elim v (xs ∘ Fin.castAdd n) ∘ g) (xs ∘ Fin.natAdd m) :=
  truth_mapTermRel_add_castLE φ (fun {n} xs ↦ Sum.elim v (xs ∘ Fin.castAdd n) ∘ g) xs
    (fun n t xs ↦ by
      rw [Term.toVar_relabel, ← Function.comp_apply (f := Sum.elim v xs), sumElim_comp_relabelAux])
    (fun n xs d ↦ by simp)

/-- The Boolean value of a formula whose bound variables from `m` on are raised by `n'`. -/
theorem truth_liftAt {n' m : ℕ} (φ : Language.set.BoundedFormula α n) (v : α → D)
    (xs : Fin (n + n') → D) (hmn : m ≤ n) :
    truth D (φ.liftAt n' m) v xs =
      truth D φ v (xs ∘ fun i ↦ if ↑i < m then Fin.castAdd n' i else Fin.addNat i n') := by
  rw [liftAt]
  induction φ with
  | falsum => simp only [mapTermRel, truth_falsum]
  | equal =>
    simp only [mapTermRel, Term.liftAt, truth_equal, Term.toVar_relabel, Sum.elim_map,
      Function.comp_id]
  | @rel _ l R _ =>
    obtain rfl : l = 2 := by cases R; rfl
    simp only [mapTermRel, Term.liftAt, truth_rel, Term.toVar_relabel, Sum.elim_map,
      Function.comp_id]
  | imp _ _ ih₁ ih₂ => simp only [mapTermRel, truth_imp, ih₁ _ hmn, ih₂ _ hmn]
  | @all k _ ih =>
    have h : k + 1 + n' = k + n' + 1 := by omega
    simp only [mapTermRel, truth_all, truth_castLE_of_eq h, ih _ (hmn.trans k.le_succ)]
    refine iInf_congr fun d ↦ congrArg _ (funext (Fin.lastCases ?_ fun i ↦ ?_))
    · simp only [Function.comp_apply, Fin.val_last, Fin.snoc_last]
      refine (congrArg _ (Fin.ext ?_)).trans (Fin.snoc_last _ _)
      split_ifs <;> simp; omega
    · simp only [Function.comp_apply, Fin.snoc_castSucc]
      refine (congrArg _ (Fin.ext ?_)).trans (Fin.snoc_castSucc _ _ _)
      simp only [Fin.val_castSucc, Fin.val_cast]
      split_ifs <;> simp

/-- Lifting the last bound variable leaves it unused. -/
@[simp]
theorem truth_liftAt_one_self (φ : Language.set.BoundedFormula α n) (v : α → D)
    (xs : Fin (n + 1) → D) :
    truth D (φ.liftAt 1 n) v xs = truth D φ v (xs ∘ Fin.castSucc) := by
  rw [truth_liftAt φ v xs le_rfl]
  congr 1
  funext i
  simp [Fin.castSucc]

/-- The Boolean value of a formula after capture-avoiding substitution of terms for its free
variables. -/
@[simp]
theorem truth_subst (φ : Language.set.BoundedFormula α n) (tf : α → Language.set.Term β)
    (v : β → D) (xs : Fin n → D) :
    truth D (φ.subst tf) v xs = truth D φ (fun a ↦ v (tf a).toVar) xs :=
  truth_mapTermRel_id φ xs fun n t xs ↦ by
    rw [Term.toVar_subst]
    rcases t.toVar with a | i <;> simp

/-! ### Extensionality -/

/-- Componentwise Boolean equality of two pairs of assignments, as one assignment of all
variables. -/
private theorem le_eqVal_sumElim {b : B} {v v' : α → D} {xs xs' : Fin n → D}
    (hv : ∀ a, b ≤ eqVal (v a).val (v' a).val) (hxs : ∀ i, b ≤ eqVal (xs i).val (xs' i).val)
    (x : α ⊕ Fin n) : b ≤ eqVal (Sum.elim v xs x).val (Sum.elim v' xs' x).val := by
  cases x <;> simp only [Sum.elim_inl, Sum.elim_inr, hv, hxs]

/-- The Boolean value of a formula is extensional: if `b` lies below the Boolean equality of the
names assigned to each variable by two assignments, then together with `b` the value under the
first assignment lies below the value under the second. -/
theorem inf_truth_le_truth {b : B} (φ : Language.set.BoundedFormula α n) {v v' : α → D}
    {xs xs' : Fin n → D} (hv : ∀ a, b ≤ eqVal (v a).val (v' a).val)
    (hxs : ∀ i, b ≤ eqVal (xs i).val (xs' i).val) :
    b ⊓ truth D φ v xs ≤ truth D φ v' xs' := by
  induction φ generalizing v v' with
  | falsum => simp only [truth_falsum, inf_bot_eq, le_refl]
  | equal t₁ t₂ =>
    have h := le_eqVal_sumElim hv hxs
    rw [truth_equal, truth_equal]
    exact (inf_le_inf_right _ (le_inf (h _) (h _))).trans (eqVal_congr _ _ _ _)
  | @rel _ l R ts =>
    obtain rfl : l = 2 := by cases R; rfl
    have h := le_eqVal_sumElim hv hxs
    rw [truth_rel, truth_rel]
    exact (inf_le_inf_right _ (le_inf (h _) (h _))).trans (memVal_congr _ _ _ _)
  | imp φ ψ ih₁ ih₂ =>
    -- The hypothesis of the second implication is pulled back to the first by symmetry.
    have h₁ : b ⊓ truth D φ v' xs' ≤ truth D φ v xs :=
      ih₁ (fun a ↦ (hv a).trans_eq (eqVal_comm _ _)) fun i ↦ (hxs i).trans_eq (eqVal_comm _ _)
    rw [truth_imp, truth_imp, le_himp_iff]
    calc b ⊓ (truth D φ v xs ⇨ truth D ψ v xs) ⊓ truth D φ v' xs'
        _ ≤ b ⊓ ((truth D φ v xs ⇨ truth D ψ v xs) ⊓ truth D φ v xs) :=
          le_inf (inf_le_left.trans inf_le_left)
            (le_inf (inf_le_left.trans inf_le_right) (inf_le_inf_right _ inf_le_left |>.trans h₁))
        _ ≤ b ⊓ truth D ψ v xs := inf_le_inf_left _ himp_inf_le
        _ ≤ truth D ψ v' xs' := ih₂ hv hxs
  | all φ ih =>
    rw [truth_all, truth_all]
    refine le_iInf fun d ↦ (inf_le_inf_left _ (iInf_le _ d)).trans (ih hv fun i ↦ ?_)
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last, eqVal_self, le_top]
    | cast i => simp only [Fin.snoc_castSucc, hxs]

/-- Assignments whose names are pairwise Boolean-equal with value `⊤` give every formula the
same Boolean value. -/
theorem truth_congr (φ : Language.set.BoundedFormula α n) {v v' : α → D} {xs xs' : Fin n → D}
    (hv : ∀ a, eqVal (v a).val (v' a).val = ⊤) (hxs : ∀ i, eqVal (xs i).val (xs' i).val = ⊤) :
    truth D φ v xs = truth D φ v' xs' := by
  refine le_antisymm ?_ ?_
  · simpa only [top_inf_eq] using
      inf_truth_le_truth (b := ⊤) φ (fun a ↦ (hv a).ge) fun i ↦ (hxs i).ge
  · simpa only [top_inf_eq] using
      inf_truth_le_truth (b := ⊤) φ (fun a ↦ (eqVal_comm _ _).trans (hv a) |>.ge)
        fun i ↦ (eqVal_comm _ _).trans (hxs i) |>.ge

/-- **Change of domain.** Let `D` and `D'` be sets of names with the same members up to Boolean
equality `⊤`: each member of either has Boolean equality `⊤` with a member of the other. Then a
formula has the same Boolean value over `D` and over `D'`, at assignments whose corresponding
names have Boolean equality `⊤`. -/
theorem truth_eq_truth_of_eqVal_eq_top {D D' : Set (BName.{v, w} B)}
    (hD : ∀ x ∈ D, ∃ y ∈ D', eqVal x y = ⊤) (hD' : ∀ y ∈ D', ∃ x ∈ D, eqVal x y = ⊤)
    (φ : Language.set.BoundedFormula α n) {v : α → D} {v' : α → D'} {xs : Fin n → D}
    {xs' : Fin n → D'} (hv : ∀ a, eqVal (v a).val (v' a).val = ⊤)
    (hxs : ∀ i, eqVal (xs i).val (xs' i).val = ⊤) :
    truth D φ v xs = truth D' φ v' xs' := by
  have hsum {m : ℕ} {ys : Fin m → D} {ys' : Fin m → D'}
      (hys : ∀ i, eqVal (ys i).val (ys' i).val = ⊤) (x : α ⊕ Fin m) :
      eqVal (Sum.elim v ys x).val (Sum.elim v' ys' x).val = ⊤ := by
    cases x with
    | inl a => exact hv a
    | inr i => exact hys i
  induction φ with
  | falsum => simp only [truth_falsum]
  | equal =>
    rw [truth_equal, truth_equal]
    exact eqVal_eq_of_eqVal_eq_top (hsum hxs _) (hsum hxs _)
  | @rel _ l R _ =>
    obtain rfl : l = 2 := by cases R; rfl
    rw [truth_rel, truth_rel]
    exact memVal_eq_of_eqVal_eq_top (hsum hxs _) (hsum hxs _)
  | imp _ _ ih₁ ih₂ => rw [truth_imp, truth_imp, ih₁ hxs, ih₂ hxs]
  | all φ ih =>
    have hsnoc {d : D} {d' : D'} (h : eqVal d.val d'.val = ⊤) (i : Fin (_ + 1)) :
        eqVal (Fin.snoc (α := fun _ ↦ D) xs d i).val
          (Fin.snoc (α := fun _ ↦ D') xs' d' i).val = ⊤ := by
      induction i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using h
      | cast i => simpa only [Fin.snoc_castSucc] using hxs i
    rw [truth_all, truth_all]
    refine le_antisymm (le_iInf fun d' ↦ ?_) (le_iInf fun d ↦ ?_)
    · obtain ⟨d, hd, h⟩ := hD' d'.val d'.property
      exact (iInf_le _ ⟨d, hd⟩).trans_eq (ih (hsnoc h))
    · obtain ⟨d', hd', h⟩ := hD d.val d.property
      exact (iInf_le _ ⟨d', hd'⟩).trans_eq (ih (hsnoc h)).symm

/-- The step shared by the one-point rules: replacing the last name `d` of an assignment by a
name `c` costs at most the value of `d = c`. -/
private theorem eqVal_inf_truth_snoc_le (φ : Language.set.BoundedFormula α (n + 1)) (v : α → D)
    (xs : Fin n → D) (c d : D) :
    eqVal d.val c.val ⊓ truth D φ v (Fin.snoc xs d) ≤ truth D φ v (Fin.snoc xs c) := by
  refine inf_truth_le_truth φ (fun a ↦ by rw [eqVal_self]; exact le_top) fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => simp only [Fin.snoc_last, le_refl]
  | cast i => simp only [Fin.snoc_castSucc, eqVal_self, le_top]

/-- The one-point rule for the universal quantifier: the value of `∀ x, x = c → φ(x)`, with `x`
ranging over `D`, is the value of `φ(c)`. -/
theorem iInf_eqVal_himp_truth (φ : Language.set.BoundedFormula α (n + 1)) (v : α → D)
    (xs : Fin n → D) (c : D) :
    ⨅ d : D, eqVal d.val c.val ⇨ truth D φ v (Fin.snoc xs d) = truth D φ v (Fin.snoc xs c) := by
  refine le_antisymm ((iInf_le _ c).trans_eq (by rw [eqVal_self, top_himp])) ?_
  refine le_iInf fun d ↦ le_himp_iff.2 ?_
  rw [inf_comm, eqVal_comm]
  exact eqVal_inf_truth_snoc_le φ v xs d c

/-- The one-point rule for the existential quantifier: the value of `∃ x, x = c ∧ φ(x)`, with `x`
ranging over `D`, is the value of `φ(c)`. -/
theorem iSup_eqVal_inf_truth (φ : Language.set.BoundedFormula α (n + 1)) (v : α → D)
    (xs : Fin n → D) (c : D) :
    ⨆ d : D, eqVal d.val c.val ⊓ truth D φ v (Fin.snoc xs d) = truth D φ v (Fin.snoc xs c) :=
  le_antisymm (iSup_le (eqVal_inf_truth_snoc_le φ v xs c))
    (le_iSup_of_le c (by rw [eqVal_self, top_inf_eq]))

end Frame

section CompleteBooleanAlgebra

variable [CompleteBooleanAlgebra B] {D} {v : α → D} {xs : Fin n → D}

@[simp]
theorem truth_inf (φ ψ : Language.set.BoundedFormula α n) :
    truth D (φ ⊓ ψ) v xs = truth D φ v xs ⊓ truth D ψ v xs := by
  simp [inf_def, himp_eq, inf_comm]

@[simp]
theorem truth_sup (φ ψ : Language.set.BoundedFormula α n) :
    truth D (φ ⊔ ψ) v xs = truth D φ v xs ⊔ truth D ψ v xs := by
  simp [sup_def, himp_eq, sup_comm]

@[simp]
theorem truth_iff (φ ψ : Language.set.BoundedFormula α n) :
    truth D (φ.iff ψ) v xs = bihimp (truth D φ v xs) (truth D ψ v xs) := by
  simp [BoundedFormula.iff, bihimp, inf_comm]

/-- The existential quantifier is interpreted by the supremum over the domain `D`. -/
@[simp]
theorem truth_ex (φ : Language.set.BoundedFormula α (n + 1)) :
    truth D φ.ex v xs = ⨆ d : D, truth D φ v (Fin.snoc xs d) := by
  simp [BoundedFormula.ex, compl_iInf]

end CompleteBooleanAlgebra

end BName

end TauCeti.Forcing
