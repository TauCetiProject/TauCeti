/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.BName.Truth
public import TauCeti.SetTheory.Forcing.PName.Forces
public import TauCeti.SetTheory.Forcing.RegularCompletion

/-!
# Forcing and Boolean values of poset names in a completion

Let `e : CompletionMap P B` be a completion map of a preorder `P` of forcing conditions into a
complete Boolean algebra `B`, and write `σ̂ = σ.relabel e` for the Boolean-weighted name obtained
from a poset name `σ` by replacing each condition by its image under `e`. This file describes the
conditions `p` whose image lies below the Boolean values `⟦σ̂ ∈ τ̂⟧` and `⟦σ̂ = τ̂⟧` by the clauses
with which atomic forcing is defined by recursion on names (Kunen, Chapter VII, §3), dense below
`p` meaning that every strengthening of `p` has a strengthening in the set:

* `e p ≤ ⟦σ̂ ∈ τ̂⟧` exactly when the conditions `q` with `q ≤ τ.cond j` and `e q ≤ ⟦τ̂ⱼ = σ̂⟧` for
  some child `τⱼ = τ.child j` of `τ` are dense below `p`;
* `e p ≤ ⟦σ̂ = τ̂⟧` exactly when, for each child `σᵢ` of `σ`, the conditions `q` such that
  `q ≤ σ.cond i` implies `q ≤ τ.cond j` and `e q ≤ ⟦σ̂ᵢ = τ̂ⱼ⟧` for some child `τⱼ` of `τ` are dense
  below `p`, and symmetrically for each child of `τ`.

The second clause is a recursion on the first name, so at most one relation between conditions and
pairs of names satisfies it, and `e p ≤ ⟦σ̂ = τ̂⟧` does. Hence a forcing relation for equality
defined by this recursion is the relation `e p ≤ ⟦σ̂ = τ̂⟧`, and by the first clause the forcing
relation for membership is `e p ≤ ⟦σ̂ ∈ τ̂⟧`: this is the atomic case of the comparison
`p ⊩ φ ↔ e p ≤ ⟦φ⟧` between forcing over poset names and Boolean values of the relabelled names.

By induction on formulas, the comparison extends to every formula of set theory. For a family `N`
of poset names, let `D` be the set of their relabellings. A condition `p` forces `φ` with the
quantifiers ranging over `N` exactly when `e p` lies below the Boolean value of `φ` with the
quantifiers ranging over `D`, the variables being assigned corresponding names. For implication
the inductive step is `TauCeti.Forcing.CompletionMap.apply_le_himp_iff`; for `∀`, every member of
`D` is the relabelling of a member of `N`.

## Main declarations

* `TauCeti.Forcing.CompletionMap.le_memVal_relabel_iff`: the membership clause.
* `TauCeti.Forcing.CompletionMap.le_eqVal_relabel_iff`: the equality clause.
* `TauCeti.Forcing.CompletionMap.iff_le_eqVal_relabel_of_forall_iff`: a relation satisfying the
  equality clause is the relation `e p ≤ ⟦σ̂ = τ̂⟧`.
* `TauCeti.Forcing.CompletionMap.forcesEq_iff_le_eqVal_relabel` and
  `TauCeti.Forcing.CompletionMap.forcesMem_iff_le_memVal_relabel`: the recursively defined atomic
  forcing relations agree with the Boolean values in the completion.
* `TauCeti.Forcing.CompletionMap.forces_iff_le_truth`: forcing a formula over a family of poset
  names is lying below its Boolean value over the relabelled family.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §3 (the definition of the forcing relation by recursion on names and on
  formulas).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (forcing and
  Boolean values in the completion).
-/

public section

universe u v w

namespace TauCeti.Forcing.CompletionMap

open PName

variable {P : Type u} {B : Type v} [Preorder P] [CompleteBooleanAlgebra B] (e : CompletionMap P B)
  {p : P} {σ τ : PName.{u, w} P}

/-- **The membership clause.** The image of `p` lies below `⟦σ̂ ∈ τ̂⟧` if and only if densely many
strengthenings `q` of `p` lie below the condition of a child `τⱼ` of `τ` with `e q ≤ ⟦τ̂ⱼ = σ̂⟧`. -/
theorem le_memVal_relabel_iff :
    e p ≤ BName.memVal (σ.relabel e) (τ.relabel e) ↔ ∀ r ≤ p, ∃ q ≤ r, ∃ j,
      q ≤ τ.cond j ∧ e q ≤ BName.eqVal ((τ.child j).relabel e) (σ.relabel e) := by
  rw [relabel_def e τ, BName.memVal_mk]
  simp only [BName.eqVal_comm (σ.relabel e), e.apply_le_iSup_apply_inf_iff]

/-- **The equality clause.** The image of `p` lies below `⟦σ̂ = τ̂⟧` if and only if, for each child
`σᵢ` of `σ`, densely many strengthenings `q` of `p` satisfy: if `q` lies below the condition of
`σᵢ`, then it lies below the condition of a child `τⱼ` of `τ` with `e q ≤ ⟦σ̂ᵢ = τ̂ⱼ⟧`; and
symmetrically for each child of `τ`. -/
theorem le_eqVal_relabel_iff :
    e p ≤ BName.eqVal (σ.relabel e) (τ.relabel e) ↔
      (∀ i, ∀ r ≤ p, ∃ q ≤ r, q ≤ σ.cond i →
        ∃ j, q ≤ τ.cond j ∧ e q ≤ BName.eqVal ((σ.child i).relabel e) ((τ.child j).relabel e)) ∧
      ∀ j, ∀ r ≤ p, ∃ q ≤ r, q ≤ τ.cond j →
        ∃ i, q ≤ σ.cond i ∧ e q ≤ BName.eqVal ((σ.child i).relabel e) ((τ.child j).relabel e) := by
  rw [relabel_def e σ, relabel_def e τ, BName.eqVal_mk_mk]
  simp only [le_inf_iff, le_iInf_iff, e.apply_le_apply_himp_iSup_apply_inf_iff]

/-- **Uniqueness of atomic forcing for equality.** A relation `R p σ τ` between conditions and
pairs of poset names that satisfies the equality clause of
`TauCeti.Forcing.CompletionMap.le_eqVal_relabel_iff`, with `R` in place of `e q ≤ ⟦· = ·⟧`, is
the relation `e p ≤ ⟦σ̂ = τ̂⟧`. That relation satisfies the clause, so the recursion has exactly one
solution. -/
theorem iff_le_eqVal_relabel_of_forall_iff {R : P → PName.{u, w} P → PName.{u, w} P → Prop}
    (hR : ∀ p σ τ, R p σ τ ↔
      (∀ i, ∀ r ≤ p, ∃ q ≤ r, q ≤ σ.cond i → ∃ j, q ≤ τ.cond j ∧ R q (σ.child i) (τ.child j)) ∧
        ∀ j, ∀ r ≤ p, ∃ q ≤ r, q ≤ τ.cond j → ∃ i, q ≤ σ.cond i ∧ R q (σ.child i) (τ.child j))
    (p : P) (σ τ : PName.{u, w} P) :
    R p σ τ ↔ e p ≤ BName.eqVal (σ.relabel e) (τ.relabel e) := by
  induction σ using wellFounded_isChild.induction generalizing p τ with
  | h σ ih =>
    have ih' (i : σ.Index) (q : P) (τ' : PName.{u, w} P) :=
      ih (σ.child i) (isChild_child σ i) q τ'
    rw [hR, le_eqVal_relabel_iff]
    simp only [ih']

/-- A condition forces equality exactly when its image lies below Boolean equality of the
relabelled names. -/
theorem forcesEq_iff_le_eqVal_relabel :
    σ.ForcesEq τ p ↔ e p ≤ BName.eqVal (σ.relabel e) (τ.relabel e) := by
  refine e.iff_le_eqVal_relabel_of_forall_iff (R := fun p σ τ ↦ σ.ForcesEq τ p) ?_ p σ τ
  intro p σ τ
  have clause (a : P) (A : P → Prop) : (∀ r ≤ p, r ≤ a → ∃ q ≤ r, A q) ↔
      ∀ r ≤ p, ∃ q ≤ r, q ≤ a → A q := by
    constructor
    · intro h r hr
      by_cases ha : r ≤ a
      · obtain ⟨q, hqr, hq⟩ := h r hr ha
        exact ⟨q, hqr, fun _ ↦ hq⟩
      · exact ⟨r, le_rfl, fun h ↦ (ha h).elim⟩
    · intro h r hr ha
      obtain ⟨q, hqr, hq⟩ := h r hr
      exact ⟨q, hqr, hq (hqr.trans ha)⟩
  simp only [← clause, forcesEq_iff (σ := σ) (τ := τ) (p := p)]

/-- A condition forces membership exactly when its image lies below Boolean membership of the
relabelled names. -/
theorem forcesMem_iff_le_memVal_relabel :
    σ.ForcesMem τ p ↔ e p ≤ BName.memVal (σ.relabel e) (τ.relabel e) := by
  rw [forcesMem_iff, e.le_memVal_relabel_iff]
  simp only [e.forcesEq_iff_le_eqVal_relabel, BName.eqVal_comm (σ.relabel e)]

open FirstOrder Language BoundedFormula Set in
/-- **Forcing and Boolean values.** Let `N` be a family of poset names and `D` the family of their
relabellings along `e`, each name `τ` of `N` corresponding to its relabelling `r τ` in `D`. A
condition `p` forces the formula `φ`, with its quantifiers ranging over `N` and its variables
assigned names by `v` and `xs`, exactly when `e p` lies below the Boolean value of `φ` with its
quantifiers ranging over `D` and its variables assigned the corresponding names `r ∘ v` and
`r ∘ xs`. -/
theorem forces_iff_le_truth {N : Set (PName.{u, w} P)} {α : Type*} {n : ℕ}
    (φ : Language.set.BoundedFormula α n) (v : α → N) (xs : Fin n → N) :
    Forces N φ v xs p ↔ e p ≤ BName.truth (PName.relabel e '' N) φ
      (imageFactorization (PName.relabel e) N ∘ v)
      (imageFactorization (PName.relabel e) N ∘ xs) := by
  -- The name assigned to a variable by the relabelled assignment is the relabelled name.
  have hsum {m : ℕ} (ys : Fin m → N) (x : α ⊕ Fin m) :
      (Sum.elim (imageFactorization (PName.relabel e) N ∘ v)
        (imageFactorization (PName.relabel e) N ∘ ys) x).val =
        (Sum.elim v ys x).val.relabel e := by
    cases x <;> exact congrFun imageFactorization_eq _
  induction φ generalizing p with
  | falsum =>
    simpa only [not_forces_falsum, false_iff, BName.truth_falsum, le_bot_iff] using e.ne_bot p
  | equal => rw [forces_equal, BName.truth_equal, hsum, hsum, e.forcesEq_iff_le_eqVal_relabel]
  | @rel _ l R _ =>
    obtain rfl : l = 2 := by cases R; rfl
    rw [forces_rel, BName.truth_rel, hsum, hsum, e.forcesMem_iff_le_memVal_relabel]
  | imp _ _ ihφ ihψ => simp only [forces_imp, BName.truth_imp, e.apply_le_himp_iff, ihφ, ihψ]
  | all _ ih =>
    rw [forces_all, BName.truth_all, le_iInf_iff, imageFactorization_surjective.forall]
    simp only [ih, Fin.comp_snoc]

end TauCeti.Forcing.CompletionMap
