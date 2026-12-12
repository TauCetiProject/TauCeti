/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.DeltaZero
public import TauCeti.SetTheory.Forcing.BName.Check
public import TauCeti.SetTheory.Forcing.BName.Truth

/-!
# Bounded quantifiers and `Δ₀` absoluteness in the Boolean-valued universe

The Boolean value of a bounded quantifier `∀ x ∈ y, φ(x)` over a domain `D` of names is the
infimum over all `d ∈ D` of `⟦d ∈ y⟧ ⇨ ⟦φ(d)⟧`. When the children of the name `y` lie in `D`,
it only depends on these children:
`⟦∀ x ∈ y, φ(x)⟧ = ⨅ j, w_y j ⇨ ⟦φ(y_j)⟧`,
and dually `⟦∃ x ∈ y, φ(x)⟧ = ⨆ j, w_y j ⊓ ⟦φ(y_j)⟧`. For the canonical name of a pre-set `z`,
whose children are the canonical names of the members of `z`, each with weight `⊤`, the bounded
quantifiers range over these canonical names.

Consequently `Δ₀` formulas are absolute for canonical names: let `S` be a set of pre-sets closed
under members, and `D` a domain containing the canonical names of the members of `S`. A `Δ₀`
formula with parameters in `S` has Boolean value `⊤` over `D` when it holds of its parameters
and `⊥` otherwise, in every frame of truth values `B`. Here holding means taking the value `⊤` in
the two-element algebra `Prop` over any domain with the same property, such as the full
two-valued universe, which is the ordinary universe of pre-sets
(`TauCeti.Forcing.BName.eqVal_iff_val_equiv`, `TauCeti.Forcing.BName.memVal_iff_val_mem`). The
domain is only required to contain the canonical names of the transitive closure of the
parameters, not all canonical names nor all names.

## Main declarations

* `TauCeti.Forcing.BName.truth_allMem`, `TauCeti.Forcing.BName.truth_exMem`: the Boolean values
  of the bounded quantifiers.
* `TauCeti.Forcing.BName.truth_allMem_of_child_mem`,
  `TauCeti.Forcing.BName.truth_exMem_of_child_mem`: the bounded quantifiers range over the
  children of the bounding name when these lie in the domain.
* `TauCeti.Forcing.BName.truth_allMem_of_eq_toBName`,
  `TauCeti.Forcing.BName.truth_exMem_of_eq_toBName`: for the canonical name of a pre-set, the
  bounded quantifiers range over the canonical names of its members.
* `TauCeti.Forcing.BName.truth_eq_ite_of_isDeltaZero`: `Δ₀` absoluteness for canonical names.
* `TauCeti.Forcing.BName.truth_eq_top_iff_of_isDeltaZero`,
  `TauCeti.Forcing.BName.truth_eq_bot_iff_of_isDeltaZero`: over a nontrivial frame, a `Δ₀`
  formula has value `⊤` at canonical names exactly when it holds, and `⊥` exactly when it fails.

## References

* John L. Bell, *Set Theory: Boolean-Valued Models and Independence Proofs*, third edition,
  Oxford Logic Guides 47, Oxford University Press (2005), Chapter 1 (the values of bounded
  quantifiers, and the absoluteness of restricted formulas for canonical names).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (canonical
  names and `Δ₀` formulas in the Boolean-valued model `V^B`).
* Jesse Michael Han and Floris van Doorn, *A formal proof of the independence of the continuum
  hypothesis*, CPP 2020: the Flypitch project proves the bounded-quantifier equations for
  Boolean-valued names in Lean 3 (`bounded_forall`, `bounded_exists`).
-/

public section

universe v w

namespace TauCeti.Forcing

namespace BName

open FirstOrder Language BoundedFormula

variable {B : Type v} {D : Set (BName.{v, w} B)} {α : Type*} {n : ℕ}

/-! ### Bounded quantifiers -/

section Frame

variable [Order.Frame B]

/-- The bounded universal quantifier `∀ x ∈ y, φ(x)` is interpreted by the infimum over
`d ∈ D` of `⟦d ∈ y⟧ ⇨ ⟦φ(d)⟧`. -/
@[simp]
theorem truth_allMem (φ : Language.set.BoundedFormula α (n + 1))
    (t : Language.set.Term (α ⊕ Fin n)) (v : α → D) (xs : Fin n → D) :
    truth D (φ.allMem t) v xs =
      ⨅ d : D, memVal d.val (Sum.elim v xs t.toVar).val ⇨ truth D φ v (Fin.snoc xs d) := by
  simp [allMem_def, Sum.elim_map]

/-- The bounded universal quantifier over a weighted join of equalities with names `c j` of the
domain is the meet of the values of `φ(c j)` weighted by `f j`. -/
private theorem iInf_iSup_inf_eqVal_himp_truth {ι : Sort*}
    (φ : Language.set.BoundedFormula α (n + 1)) (v : α → D) (xs : Fin n → D) (f : ι → B)
    (c : ι → D) :
    ⨅ d : D, (⨆ j, f j ⊓ eqVal d.val (c j).val) ⇨ truth D φ v (Fin.snoc xs d) =
      ⨅ j, f j ⇨ truth D φ v (Fin.snoc xs (c j)) := by
  simp_rw [iSup_himp_eq, ← himp_himp]
  rw [iInf_comm]
  simp_rw [← himp_iInf_eq, iInf_eqVal_himp_truth]

/-- When the children of the bounding name `y` lie in the domain, the bounded universal
quantifier `∀ x ∈ y, φ(x)` is the meet over the children `y_j` of `w_y j ⇨ ⟦φ(y_j)⟧`. -/
theorem truth_allMem_of_child_mem (φ : Language.set.BoundedFormula α (n + 1))
    (t : Language.set.Term (α ⊕ Fin n)) (v : α → D) (xs : Fin n → D)
    (c : (Sum.elim v xs t.toVar).val.Index → D)
    (hc : ∀ j, (c j).val = (Sum.elim v xs t.toVar).val.child j) :
    truth D (φ.allMem t) v xs =
      ⨅ j, (Sum.elim v xs t.toVar).val.weight j ⇨ truth D φ v (Fin.snoc xs (c j)) := by
  simp_rw [truth_allMem, memVal_def, ← hc]
  exact iInf_iSup_inf_eqVal_himp_truth φ v xs _ c

/-- When the bounding name is the canonical name of a pre-set `z` whose members have their
canonical names in the domain, the bounded universal quantifier `∀ x ∈ z, φ(x)` is the meet of
the values of `φ` at the canonical names of the members of `z`. -/
theorem truth_allMem_of_eq_toBName (φ : Language.set.BoundedFormula α (n + 1))
    (t : Language.set.Term (α ⊕ Fin n)) (v : α → D) (xs : Fin n → D) {z : PSet.{w}}
    (hz : (Sum.elim v xs t.toVar).val = z.toBName) (c : z.Type → D)
    (hc : ∀ b, (c b).val = (z.Func b).toBName) :
    truth D (φ.allMem t) v xs = ⨅ b, truth D φ v (Fin.snoc xs (c b)) := by
  simp_rw [truth_allMem, hz, memVal_toBName_eq_iSup, ← hc]
  simpa using iInf_iSup_inf_eqVal_himp_truth φ v xs (fun _ ↦ ⊤) c

end Frame

section CompleteBooleanAlgebra

variable [CompleteBooleanAlgebra B]

/-- The bounded existential quantifier `∃ x ∈ y, φ(x)` is interpreted by the supremum over
`d ∈ D` of `⟦d ∈ y⟧ ⊓ ⟦φ(d)⟧`. -/
@[simp]
theorem truth_exMem (φ : Language.set.BoundedFormula α (n + 1))
    (t : Language.set.Term (α ⊕ Fin n)) (v : α → D) (xs : Fin n → D) :
    truth D (φ.exMem t) v xs =
      ⨆ d : D, memVal d.val (Sum.elim v xs t.toVar).val ⊓ truth D φ v (Fin.snoc xs d) := by
  simp [exMem_def, compl_iInf, himp_eq, inf_comm]

/-- When the children of the bounding name `y` lie in the domain, the bounded existential
quantifier `∃ x ∈ y, φ(x)` is the join over the children `y_j` of `w_y j ⊓ ⟦φ(y_j)⟧`. -/
theorem truth_exMem_of_child_mem (φ : Language.set.BoundedFormula α (n + 1))
    (t : Language.set.Term (α ⊕ Fin n)) (v : α → D) (xs : Fin n → D)
    (c : (Sum.elim v xs t.toVar).val.Index → D)
    (hc : ∀ j, (c j).val = (Sum.elim v xs t.toVar).val.child j) :
    truth D (φ.exMem t) v xs =
      ⨆ j, (Sum.elim v xs t.toVar).val.weight j ⊓ truth D φ v (Fin.snoc xs (c j)) := by
  rw [exMem_def, truth_not, truth_allMem_of_child_mem _ t v xs c hc]
  simp [compl_iInf, himp_eq, inf_comm]

/-- When the bounding name is the canonical name of a pre-set `z` whose members have their
canonical names in the domain, the bounded existential quantifier `∃ x ∈ z, φ(x)` is the join of
the values of `φ` at the canonical names of the members of `z`. -/
theorem truth_exMem_of_eq_toBName (φ : Language.set.BoundedFormula α (n + 1))
    (t : Language.set.Term (α ⊕ Fin n)) (v : α → D) (xs : Fin n → D) {z : PSet.{w}}
    (hz : (Sum.elim v xs t.toVar).val = z.toBName) (c : z.Type → D)
    (hc : ∀ b, (c b).val = (z.Func b).toBName) :
    truth D (φ.exMem t) v xs = ⨆ b, truth D φ v (Fin.snoc xs (c b)) := by
  rw [exMem_def, truth_not, truth_allMem_of_eq_toBName _ t v xs hz c hc]
  simp [compl_iInf]

end CompleteBooleanAlgebra

/-! ### `Δ₀` absoluteness for canonical names -/

section Absoluteness

variable {S : Set PSet.{w}}

/-- Under the assignment of canonical names to pre-sets of `S`, each variable is assigned the
canonical name of its pre-set. -/
private theorem val_sumElim_restrict [Top B] (hD : Set.MapsTo PSet.toBName S D) (x : α → S)
    (xs : Fin n → S) (i : α ⊕ Fin n) :
    (Sum.elim (hD.restrict _ _ _ ∘ x) (hD.restrict _ _ _ ∘ xs) i).val =
      (Sum.elim x xs i).val.toBName := by
  cases i <;> exact hD.val_restrict_apply _

open scoped Classical in
/-- **`Δ₀` absoluteness for canonical names.** Let `S` be a set of pre-sets closed under members,
`D` a domain of names over a frame `B`, and `D'` a domain of two-valued names, both containing the
canonical names of the members of `S`. A `Δ₀` formula with parameters in `S` has Boolean value
`⊤` over `D` at their canonical names when it holds of them, that is when its two-valued value
over `D'` is true, and `⊥` otherwise. -/
theorem truth_eq_ite_of_isDeltaZero [Order.Frame B] {φ : Language.set.BoundedFormula α n}
    (hφ : φ.IsDeltaZero) (hS : ∀ x ∈ S, ∀ b, x.Func b ∈ S) (hD : Set.MapsTo PSet.toBName S D)
    {D' : Set (BName.{0, w} Prop)} (hD' : Set.MapsTo PSet.toBName S D') (x : α → S)
    (xs : Fin n → S) :
    truth D φ (hD.restrict _ _ _ ∘ x) (hD.restrict _ _ _ ∘ xs) =
      if truth D' φ (hD'.restrict _ _ _ ∘ x) (hD'.restrict _ _ _ ∘ xs) then ⊤ else ⊥ := by
  induction hφ with
  | falsum => simp
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      simp only [truth_bdEqual, val_sumElim_restrict]
      by_cases h : (Sum.elim x xs t₁.toVar).val.Equiv (Sum.elim x xs t₂.toVar).val <;> simp [h]
    | @rel l R ts =>
      obtain rfl : l = 2 := by cases R; rfl
      simp only [Relations.boundedFormula, truth_rel, val_sumElim_restrict]
      by_cases h : (Sum.elim x xs (ts 0).toVar).val ∈ (Sum.elim x xs (ts 1).toVar).val <;>
        simp [h]
  | imp _ _ ih₁ ih₂ =>
    rw [truth_imp, truth_imp, ih₁, ih₂]
    split_ifs <;> simp_all
  | @allMem n φ t _ ih =>
    -- Both bounded quantifiers range over the canonical names of the members of the pre-set
    -- assigned to the bound `t`, which lie in `S`.
    have hmem (b : (Sum.elim x xs t.toVar).val.Type) : (Sum.elim x xs t.toVar).val.Func b ∈ S :=
      hS _ (Sum.elim x xs t.toVar).property b
    rw [truth_allMem_of_eq_toBName φ t _ _ (val_sumElim_restrict hD x xs _)
        (fun b ↦ hD.restrict _ _ _ ⟨_, hmem b⟩) fun _ ↦ Set.MapsTo.val_restrict_apply _ _,
      truth_allMem_of_eq_toBName φ t _ _ (val_sumElim_restrict hD' x xs _)
        (fun b ↦ hD'.restrict _ _ _ ⟨_, hmem b⟩) fun _ ↦ Set.MapsTo.val_restrict_apply _ _]
    simp_rw [← Fin.comp_snoc, ih, iInf_Prop_eq]
    split_ifs with h
    · simp [h]
    · obtain ⟨b, hb⟩ := not_forall.1 h
      exact eq_bot_iff.2 ((iInf_le _ b).trans_eq (by simp [hb]))

/-- Over a nontrivial frame, a `Δ₀` formula has Boolean value `⊤` at the canonical names of its
parameters exactly when it holds of them. -/
theorem truth_eq_top_iff_of_isDeltaZero [Order.Frame B] [Nontrivial B]
    {φ : Language.set.BoundedFormula α n} (hφ : φ.IsDeltaZero)
    (hS : ∀ x ∈ S, ∀ b, x.Func b ∈ S) (hD : Set.MapsTo PSet.toBName S D)
    {D' : Set (BName.{0, w} Prop)} (hD' : Set.MapsTo PSet.toBName S D') (x : α → S)
    (xs : Fin n → S) :
    truth D φ (hD.restrict _ _ _ ∘ x) (hD.restrict _ _ _ ∘ xs) = ⊤ ↔
      truth D' φ (hD'.restrict _ _ _ ∘ x) (hD'.restrict _ _ _ ∘ xs) := by
  classical
  rw [truth_eq_ite_of_isDeltaZero hφ hS hD hD' x xs]
  split_ifs with h <;> simp [h]

/-- Over a nontrivial frame, a `Δ₀` formula has Boolean value `⊥` at the canonical names of its
parameters exactly when it fails of them. -/
theorem truth_eq_bot_iff_of_isDeltaZero [Order.Frame B] [Nontrivial B]
    {φ : Language.set.BoundedFormula α n} (hφ : φ.IsDeltaZero)
    (hS : ∀ x ∈ S, ∀ b, x.Func b ∈ S) (hD : Set.MapsTo PSet.toBName S D)
    {D' : Set (BName.{0, w} Prop)} (hD' : Set.MapsTo PSet.toBName S D') (x : α → S)
    (xs : Fin n → S) :
    truth D φ (hD.restrict _ _ _ ∘ x) (hD.restrict _ _ _ ∘ xs) = ⊥ ↔
      ¬truth D' φ (hD'.restrict _ _ _ ∘ x) (hD'.restrict _ _ _ ∘ xs) := by
  classical
  rw [truth_eq_ite_of_isDeltaZero hφ hS hD hD' x xs]
  split_ifs with h <;> simp [h]

end Absoluteness

end BName

end TauCeti.Forcing
