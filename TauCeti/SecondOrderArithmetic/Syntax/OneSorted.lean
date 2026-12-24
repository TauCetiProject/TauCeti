/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Basic
public import TauCeti.SecondOrderArithmetic.Syntax.Semantics
public import Mathlib.ModelTheory.Satisfiability
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Finite.Range
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Basic
import TauCeti.Data.Fin.Tuple.Basic

/-!
# One-sorted translation of monadic second-order logic

This file translates monadic second-order syntax and extensional semantics over an arbitrary
first-order language `L` into Mathlib's one-sorted `FirstOrder.Language`, by adjoining two unary
sort predicates (`num` and `set`) and a binary membership relation (`mem`) to form `L.oneSorted`.

The sort theory `L.oneSortedSortTheory` axiomatizes that `num` and `set` partition the domain,
that both sorts are nonempty, that every function symbol of `L` maps `num`-tuples to `num`, and
that `set`-elements are determined by their `num`-members. Every second-order model `M` over `N`
yields a one-sorted model on `N ⊕ CodedSet M` agreeing on all translated formulas, and conversely
every one-sorted model `A ⊨ L.oneSortedSortTheory` yields an extensional second-order model on
`{a : A // L.OneSortedIsNum A a}` whose coded sets are in bijection with
`{a : A // L.OneSortedIsSet A a}`.

Transporting Mathlib's first-order compactness and downward Löwenheim–Skolem theorems along this
correspondence (using `TauCeti.SecondOrder.Theory.IsFinitelySatisfiable` and
`TauCeti.SecondOrder.ElementaryEmbedding` from `TauCeti.SecondOrderArithmetic.Syntax.Semantics`)
yields:

* `TauCeti.SecondOrder.Theory.Model.isSatisfiable` and
  `TauCeti.SecondOrder.Theory.Entails.realize`: universe transfer for satisfiability and semantic
  entailment;
* `TauCeti.SecondOrder.Theory.isSatisfiable_iff_isFinitelySatisfiable`: compactness for
  second-order theories with extensional semantics;
* `TauCeti.SecondOrder.Model.exists_elementaryEmbedding_card_eq_of_le` and
  `TauCeti.SecondOrder.Model.exists_countable_elementaryEmbedding`: downward Löwenheim–Skolem for
  extensional second-order models.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.2.1–I.2.3.
-/

public section

universe u v u' v' u'' w w₁ w₂

namespace TauCeti.SecondOrder.OneSorted

/-- Auxiliary relation symbols added to a first-order language `L` to encode monadic second-order
logic as a one-sorted language: unary sort predicates `num` and `set`, and binary membership
`mem`. -/
inductive SortRel : ℕ → Type
  /-- Unary predicate identifying first-order (number) elements. -/
  | num : SortRel 1
  /-- Unary predicate identifying second-order (set) elements. -/
  | set : SortRel 1
  /-- Binary membership relation between number and set elements. -/
  | mem : SortRel 2
  deriving DecidableEq

instance : Fintype (Σ n, SortRel n) where
  elems := {⟨1, .num⟩, ⟨1, .set⟩, ⟨2, .mem⟩}
  complete := by rintro ⟨_, r⟩; cases r <;> simp

/-- The purely relational language containing the three auxiliary sort and membership symbols
(`num`, `set`, `mem`). -/
@[expose] def sortLanguage : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations := SortRel

instance : Fintype sortLanguage.Symbols :=
  Fintype.ofEquiv (Σ n, SortRel n) (Equiv.emptySum (Σ _ : ℕ, Empty) (Σ n, SortRel n)).symm

@[simp] theorem card_sortLanguage : sortLanguage.card = 3 := by
  open scoped Cardinal in
  rw [FirstOrder.Language.card_eq_card_functions_add_card_relations]
  simp only [sortLanguage, Cardinal.lift_id, ← Cardinal.mk_sigma]
  have : IsEmpty (Σ _ : ℕ, Empty) := ⟨fun ⟨_, e⟩ => e.elim⟩
  rw [Cardinal.mk_eq_zero, zero_add, Cardinal.mk_fintype]
  norm_cast

end TauCeti.SecondOrder.OneSorted

namespace FirstOrder.Language

open TauCeti.SecondOrder.OneSorted

/-- The one-sorted first-order language extending `L` with unary sort predicates `num` and `set`
and binary membership `mem`. -/
abbrev oneSorted (L : Language.{u, v}) : Language.{u, v} :=
  L.sum sortLanguage

/-- Unary relation symbol for the number sort in `L.oneSorted`. -/
def oneSortedNumRel (L : Language.{u, v}) : L.oneSorted.Relations 1 := Sum.inr .num
/-- Unary relation symbol for the set sort in `L.oneSorted`. -/
def oneSortedSetRel (L : Language.{u, v}) : L.oneSorted.Relations 1 := Sum.inr .set
/-- Binary relation symbol for membership in `L.oneSorted`. -/
def oneSortedMemRel (L : Language.{u, v}) : L.oneSorted.Relations 2 := Sum.inr .mem

theorem oneSortedNumRel_def (L : Language.{u, v}) : L.oneSortedNumRel = Sum.inr .num := (rfl)
theorem oneSortedSetRel_def (L : Language.{u, v}) : L.oneSortedSetRel = Sum.inr .set := (rfl)
theorem oneSortedMemRel_def (L : Language.{u, v}) : L.oneSortedMemRel = Sum.inr .mem := (rfl)

/-- Interpretation of the number-sort predicate in an `L.oneSorted`-structure `A`. -/
def OneSortedIsNum (L : Language.{u, v}) (A : Type w) [L.oneSorted.Structure A] (a : A) : Prop :=
  Structure.RelMap (L := L.oneSorted) L.oneSortedNumRel ![a]
/-- Interpretation of the set-sort predicate in an `L.oneSorted`-structure `A`. -/
def OneSortedIsSet (L : Language.{u, v}) (A : Type w) [L.oneSorted.Structure A] (a : A) : Prop :=
  Structure.RelMap (L := L.oneSorted) L.oneSortedSetRel ![a]
/-- Interpretation of the membership predicate in an `L.oneSorted`-structure `A`. -/
def OneSortedIsMem (L : Language.{u, v}) (A : Type w) [L.oneSorted.Structure A] (x X : A) : Prop :=
  Structure.RelMap (L := L.oneSorted) L.oneSortedMemRel ![x, X]

theorem oneSortedIsNum_def {L : Language.{u, v}} {A : Type w} [L.oneSorted.Structure A] {a : A} :
    L.OneSortedIsNum A a ↔ Structure.RelMap (L := L.oneSorted) L.oneSortedNumRel ![a] := (Iff.rfl)
theorem oneSortedIsSet_def {L : Language.{u, v}} {A : Type w} [L.oneSorted.Structure A] {a : A} :
    L.OneSortedIsSet A a ↔ Structure.RelMap (L := L.oneSorted) L.oneSortedSetRel ![a] := (Iff.rfl)
theorem oneSortedIsMem_def {L : Language.{u, v}} {A : Type w} [L.oneSorted.Structure A]
    {x X : A} :
    L.OneSortedIsMem A x X ↔ Structure.RelMap (L := L.oneSorted) L.oneSortedMemRel ![x, X] :=
  (Iff.rfl)

/-- The cardinality of `L.oneSorted` is `L.card + 3`. -/
theorem card_oneSorted (L : Language.{u, v}) : L.oneSorted.card = L.card + 3 := by
  rw [oneSorted, Language.card_sum, card_sortLanguage, Cardinal.lift_id'.{0, max u v},
    Cardinal.lift_ofNat]

/-- For an infinite cardinal `κ`, `L.oneSorted` has cardinality at most `κ` whenever `L` does. -/
theorem card_oneSorted_le_of_aleph0_le {L : Language.{u, v}} {κ : Cardinal.{w}}
    (hκ : Cardinal.aleph0 ≤ κ)
    (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ) :
    Cardinal.lift.{w} L.oneSorted.card ≤ Cardinal.lift.{max u v} κ := by
  open scoped Cardinal in
  rw [card_oneSorted, Cardinal.lift_add, Cardinal.lift_ofNat]
  have h : Cardinal.aleph0 ≤ Cardinal.lift.{max u v} κ := Cardinal.aleph0_le_lift.mpr hκ
  exact Cardinal.add_le_of_le h hL (Cardinal.ofNat_le_aleph0.trans h)

section SortAxioms

open scoped FirstOrder

namespace Term

variable {L : Language.{u, v}} {α : Type u'} {n : ℕ}

/-- Formula asserting that a term belongs to the number sort of `L.oneSorted`. -/
def oneSortedNumFormula (t : L.oneSorted.Term (α ⊕ Fin n)) : L.oneSorted.BoundedFormula α n :=
  L.oneSortedNumRel.boundedFormula₁ t

/-- Formula asserting that a term belongs to the set sort of `L.oneSorted`. -/
def oneSortedSetFormula (t : L.oneSorted.Term (α ⊕ Fin n)) : L.oneSorted.BoundedFormula α n :=
  L.oneSortedSetRel.boundedFormula₁ t

/-- Formula asserting membership `t₁ ∈ t₂` in `L.oneSorted`. -/
def oneSortedMemFormula (t₁ t₂ : L.oneSorted.Term (α ⊕ Fin n)) : L.oneSorted.BoundedFormula α n :=
  L.oneSortedMemRel.boundedFormula₂ t₁ t₂

theorem oneSortedNumFormula_def (t : L.oneSorted.Term (α ⊕ Fin n)) :
    t.oneSortedNumFormula = L.oneSortedNumRel.boundedFormula₁ t := (rfl)
theorem oneSortedSetFormula_def (t : L.oneSorted.Term (α ⊕ Fin n)) :
    t.oneSortedSetFormula = L.oneSortedSetRel.boundedFormula₁ t := (rfl)
theorem oneSortedMemFormula_def (t₁ t₂ : L.oneSorted.Term (α ⊕ Fin n)) :
    t₁.oneSortedMemFormula t₂ = L.oneSortedMemRel.boundedFormula₂ t₁ t₂ := (rfl)
@[simp] theorem realize_oneSortedNumFormula {A : Type w} [L.oneSorted.Structure A]
    (t : L.oneSorted.Term (α ⊕ Fin n)) (v : α → A) (xs : Fin n → A) :
    t.oneSortedNumFormula.Realize v xs ↔ L.OneSortedIsNum A (t.realize (Sum.elim v xs)) := by
  simp [oneSortedNumFormula, oneSortedIsNum_def]
@[simp] theorem realize_oneSortedSetFormula {A : Type w} [L.oneSorted.Structure A]
    (t : L.oneSorted.Term (α ⊕ Fin n)) (v : α → A) (xs : Fin n → A) :
    t.oneSortedSetFormula.Realize v xs ↔ L.OneSortedIsSet A (t.realize (Sum.elim v xs)) := by
  simp [oneSortedSetFormula, oneSortedIsSet_def]
@[simp] theorem realize_oneSortedMemFormula {A : Type w} [L.oneSorted.Structure A]
    (t₁ t₂ : L.oneSorted.Term (α ⊕ Fin n)) (v : α → A) (xs : Fin n → A) :
    (t₁.oneSortedMemFormula t₂).Realize v xs ↔
      L.OneSortedIsMem A (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp [oneSortedMemFormula, oneSortedIsMem_def]

end Term

namespace BoundedFormula

/-- Universally quantify all `l` bound variables of `φ`, relativized to the number sort. -/
def allOneSortedNumGuard {L : Language.{u, v}} {l : ℕ}
    (φ : L.oneSorted.BoundedFormula Empty l) : L.oneSorted.Sentence :=
  ((List.ofFn fun i : Fin l => (&i : L.oneSorted.Term (Empty ⊕ Fin l)).oneSortedNumFormula).foldr
    BoundedFormula.imp φ).alls

@[simp] theorem realize_allOneSortedNumGuard {L : Language.{u, v}} {A : Type w}
    [L.oneSorted.Structure A] {l : ℕ} (φ : L.oneSorted.BoundedFormula Empty l) :
    A ⊨ φ.allOneSortedNumGuard ↔
      ∀ xs : Fin l → A, (∀ i, L.OneSortedIsNum A (xs i)) → φ.Realize Empty.elim xs := by
  rw [allOneSortedNumGuard, Sentence.Realize, realize_alls,
    Subsingleton.elim (default : Empty → A) Empty.elim]
  refine forall_congr' fun xs => ?_
  rw [realize_foldr_imp]
  simp only [List.forall_mem_ofFn_iff, Term.realize_oneSortedNumFormula, Function.comp_apply,
    Term.realize_var, Sum.elim_inr]

end BoundedFormula

namespace Functions

/-- Axiom asserting that an `l`-ary function symbol `f` of `L` maps `num`-tuples to `num`. -/
def oneSortedFunClosedSentence {L : Language.{u, v}} {l : ℕ} (f : L.Functions l) :
    L.oneSorted.Sentence :=
  ((Term.func (L := L.oneSorted) (Sum.inl f) fun i => &i).oneSortedNumFormula).allOneSortedNumGuard

@[simp] theorem realize_oneSortedFunClosedSentence {L : Language.{u, v}} {A : Type w}
    [L.oneSorted.Structure A] {l : ℕ} (f : L.Functions l) :
    A ⊨ f.oneSortedFunClosedSentence ↔
      ∀ xs : Fin l → A, (∀ i, L.OneSortedIsNum A (xs i)) →
        L.OneSortedIsNum A (Structure.funMap (L := L.oneSorted) (Sum.inl f) xs) := by
  simp only [oneSortedFunClosedSentence, BoundedFormula.realize_allOneSortedNumGuard,
    Term.realize_oneSortedNumFormula]
  refine forall_congr' fun xs => imp_congr_right fun _ => iff_of_eq (congrArg _ ?_)
  exact (Term.realize_func (L := L.oneSorted) (Sum.elim Empty.elim xs)
    ((LHom.sumInl : L →ᴸ L.oneSorted).onFunction f) fun i => &i).trans <| by
    simp only [LHom.sumInl_onFunction, Function.comp_apply, Term.realize_var, Sum.elim_inr]

end Functions

/-- Axiom asserting that `num` and `set` partition the domain of `L.oneSorted`. -/
def oneSortedPartitionSentence (L : Language.{u, v}) : L.oneSorted.Sentence :=
  ∀' ((&0 : L.oneSorted.Term _).oneSortedNumFormula ⇔
    ∼(&0 : L.oneSorted.Term _).oneSortedSetFormula)

/-- Axiom asserting that the number sort of `L.oneSorted` is nonempty. -/
def oneSortedNonemptyNumSentence (L : Language.{u, v}) : L.oneSorted.Sentence :=
  ∃' (&0 : L.oneSorted.Term _).oneSortedNumFormula

/-- Axiom asserting that the set sort of `L.oneSorted` is nonempty. -/
def oneSortedNonemptySetSentence (L : Language.{u, v}) : L.oneSorted.Sentence :=
  ∃' (&0 : L.oneSorted.Term _).oneSortedSetFormula

/-- Axiom asserting extensionality of elements of the set sort with respect to `num`-elements. -/
def oneSortedSetExtSentence (L : Language.{u, v}) : L.oneSorted.Sentence :=
  ∀' ((&0 : L.oneSorted.Term _).oneSortedSetFormula ⟹
    ∀' ((&1 : L.oneSorted.Term _).oneSortedSetFormula ⟹
      (∀' ((&2 : L.oneSorted.Term _).oneSortedNumFormula ⟹
        ((&2 : L.oneSorted.Term _).oneSortedMemFormula (&0) ⇔
          (&2 : L.oneSorted.Term _).oneSortedMemFormula (&1)))) ⟹
      (&0 =' &1)))

/-- The theory of valid one-sorted encodings of extensional monadic second-order `L`-structures. -/
def oneSortedSortTheory (L : Language.{u, v}) : L.oneSorted.Theory :=
  {L.oneSortedPartitionSentence, L.oneSortedNonemptyNumSentence,
    L.oneSortedNonemptySetSentence, L.oneSortedSetExtSentence} ∪
    Set.range fun p : Σ l, L.Functions l => p.2.oneSortedFunClosedSentence

theorem mem_oneSortedSortTheory_iff {L : Language.{u, v}} {φ : L.oneSorted.Sentence} :
    φ ∈ L.oneSortedSortTheory ↔
      φ = L.oneSortedPartitionSentence ∨
      φ = L.oneSortedNonemptyNumSentence ∨
      φ = L.oneSortedNonemptySetSentence ∨
      φ = L.oneSortedSetExtSentence ∨
      ∃ (l : ℕ) (f : L.Functions l), f.oneSortedFunClosedSentence = φ := by
  simp [oneSortedSortTheory, or_assoc]

section SortRealize

variable {L : Language.{u, v}} {A : Type w} [L.oneSorted.Structure A]

@[simp] theorem realize_oneSortedPartitionSentence :
    A ⊨ L.oneSortedPartitionSentence ↔ ∀ a : A, L.OneSortedIsNum A a ↔ ¬ L.OneSortedIsSet A a := by
  simp [oneSortedPartitionSentence, Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Fin 0 → A) ![], Matrix.Fin.snoc_vecEmpty]
@[simp] theorem realize_oneSortedNonemptyNumSentence :
    A ⊨ L.oneSortedNonemptyNumSentence ↔ ∃ a : A, L.OneSortedIsNum A a := by
  simp [oneSortedNonemptyNumSentence, Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Fin 0 → A) ![], Matrix.Fin.snoc_vecEmpty]
@[simp] theorem realize_oneSortedNonemptySetSentence :
    A ⊨ L.oneSortedNonemptySetSentence ↔ ∃ a : A, L.OneSortedIsSet A a := by
  simp [oneSortedNonemptySetSentence, Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Fin 0 → A) ![], Matrix.Fin.snoc_vecEmpty]
@[simp] theorem realize_oneSortedSetExtSentence :
    A ⊨ L.oneSortedSetExtSentence ↔
      ∀ a b : A, L.OneSortedIsSet A a → L.OneSortedIsSet A b →
        (∀ x : A, L.OneSortedIsNum A x →
          (L.OneSortedIsMem A x a ↔ L.OneSortedIsMem A x b)) → a = b := by
  simp only [oneSortedSetExtSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_iff,
    Term.realize_oneSortedNumFormula, Term.realize_oneSortedSetFormula,
    Term.realize_oneSortedMemFormula, BoundedFormula.realize_bdEqual,
    Subsingleton.elim (default : Fin 0 → A) ![], Matrix.Fin.snoc_vecEmpty,
    Matrix.Fin.snoc_vecCons]
  exact ⟨fun h a b ha hb hmem => h a ha b hb hmem, fun h a ha b hb hmem => h a b ha hb hmem⟩

/-- Semantic characterization of models of `L.oneSortedSortTheory`. -/
theorem model_oneSortedSortTheory_iff :
    A ⊨ L.oneSortedSortTheory ↔
      (∀ a : A, L.OneSortedIsNum A a ↔ ¬ L.OneSortedIsSet A a) ∧
      (∃ a : A, L.OneSortedIsNum A a) ∧
      (∃ a : A, L.OneSortedIsSet A a) ∧
      (∀ a b : A, L.OneSortedIsSet A a → L.OneSortedIsSet A b →
        (∀ x : A, L.OneSortedIsNum A x →
          (L.OneSortedIsMem A x a ↔ L.OneSortedIsMem A x b)) → a = b) ∧
      (∀ {l : ℕ} (f : L.Functions l) (xs : Fin l → A),
        (∀ i, L.OneSortedIsNum A (xs i)) →
          L.OneSortedIsNum A (Structure.funMap (L := L.oneSorted) (Sum.inl f) xs)) := by
  rw [oneSortedSortTheory, Theory.model_union_iff, Theory.model_insert_iff,
    Theory.model_insert_iff, Theory.model_insert_iff, Theory.model_singleton_iff]
  simp only [realize_oneSortedPartitionSentence, realize_oneSortedNonemptyNumSentence,
    realize_oneSortedNonemptySetSentence, realize_oneSortedSetExtSentence,
    Theory.model_iff, Set.forall_mem_range, Sigma.forall,
    Functions.realize_oneSortedFunClosedSentence, and_assoc]

end SortRealize

end SortAxioms

end FirstOrder.Language

namespace TauCeti.SecondOrder

open FirstOrder.Language

section Translation

open scoped FirstOrder

/-- General index-tracking translation of a monadic second-order bounded formula into a one-sorted
bounded formula in `L.oneSorted`. -/
def BoundedFormula.toOneSortedAux {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'}
    {γ : Type u''} (ρFreeN : α → γ) (ρFreeS : β → γ) :
    {n s k : ℕ} → (Fin n → Fin k) → (Fin s → Fin k) →
      BoundedFormula L α β n s → L.oneSorted.BoundedFormula γ k
  | _, _, _, _, _, .falsum => ⊥
  | _, _, _, ρN, _, .equal t₁ t₂ =>
    ((LHom.sumInl : L →ᴸ L.oneSorted).onTerm (t₁.relabel (Sum.map ρFreeN ρN))).bdEqual
      ((LHom.sumInl : L →ᴸ L.oneSorted).onTerm (t₂.relabel (Sum.map ρFreeN ρN)))
  | _, _, _, ρN, _, .rel R ts =>
    .rel (Sum.inl R) fun i =>
      (LHom.sumInl : L →ᴸ L.oneSorted).onTerm ((ts i).relabel (Sum.map ρFreeN ρN))
  | _, _, _, ρN, ρS, .mem t X =>
    ((LHom.sumInl : L →ᴸ L.oneSorted).onTerm (t.relabel (Sum.map ρFreeN ρN))).oneSortedMemFormula
      (.var (Sum.map ρFreeS ρS X))
  | _, _, _, ρN, ρS, .imp φ ψ =>
    φ.toOneSortedAux ρFreeN ρFreeS ρN ρS ⟹ ψ.toOneSortedAux ρFreeN ρFreeS ρN ρS
  | _, _, k, ρN, ρS, .allN φ =>
    ∀' ((&(Fin.last k) : L.oneSorted.Term _).oneSortedNumFormula ⟹
      φ.toOneSortedAux ρFreeN ρFreeS
        (Fin.snoc (Fin.castSucc ∘ ρN) (Fin.last k)) (Fin.castSucc ∘ ρS))
  | _, _, k, ρN, ρS, .allS φ =>
    ∀' ((&(Fin.last k) : L.oneSorted.Term _).oneSortedSetFormula ⟹
      φ.toOneSortedAux ρFreeN ρFreeS
        (Fin.castSucc ∘ ρN) (Fin.snoc (Fin.castSucc ∘ ρS) (Fin.last k)))

section ToOneSortedAuxSimp

variable {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'} {γ : Type u''}
  {ρFreeN : α → γ} {ρFreeS : β → γ} {n s k : ℕ} {ρN : Fin n → Fin k} {ρS : Fin s → Fin k}

@[simp] theorem BoundedFormula.toOneSortedAux_falsum :
    (.falsum : BoundedFormula L α β n s).toOneSortedAux ρFreeN ρFreeS ρN ρS = ⊥ := (rfl)
@[simp] theorem BoundedFormula.toOneSortedAux_bot :
    (⊥ : BoundedFormula L α β n s).toOneSortedAux ρFreeN ρFreeS ρN ρS = ⊥ := (rfl)
@[simp] theorem BoundedFormula.toOneSortedAux_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (t₁ =' t₂ : BoundedFormula L α β n s).toOneSortedAux ρFreeN ρFreeS ρN ρS =
      ((LHom.sumInl : L →ᴸ L.oneSorted).onTerm (t₁.relabel (Sum.map ρFreeN ρN))).bdEqual
        ((LHom.sumInl : L →ᴸ L.oneSorted).onTerm (t₂.relabel (Sum.map ρFreeN ρN))) := (rfl)
@[simp] theorem BoundedFormula.toOneSortedAux_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (.rel R ts : BoundedFormula L α β n s).toOneSortedAux ρFreeN ρFreeS ρN ρS =
      .rel (Sum.inl R) fun i =>
        (LHom.sumInl : L →ᴸ L.oneSorted).onTerm ((ts i).relabel (Sum.map ρFreeN ρN)) := (rfl)
@[simp] theorem BoundedFormula.toOneSortedAux_mem (t : L.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) :
    (.mem t X : BoundedFormula L α β n s).toOneSortedAux ρFreeN ρFreeS ρN ρS =
      ((LHom.sumInl : L →ᴸ L.oneSorted).onTerm (t.relabel (Sum.map ρFreeN ρN))).oneSortedMemFormula
        (.var (Sum.map ρFreeS ρS X)) := (rfl)
@[simp] theorem BoundedFormula.toOneSortedAux_imp (φ ψ : BoundedFormula L α β n s) :
    (φ ⟹ ψ).toOneSortedAux ρFreeN ρFreeS ρN ρS =
      φ.toOneSortedAux ρFreeN ρFreeS ρN ρS ⟹ ψ.toOneSortedAux ρFreeN ρFreeS ρN ρS := (rfl)
@[simp] theorem BoundedFormula.toOneSortedAux_allN (φ : BoundedFormula L α β (n + 1) s) :
    (∀ⁿ φ).toOneSortedAux ρFreeN ρFreeS ρN ρS =
      ∀' ((&(Fin.last k) : L.oneSorted.Term _).oneSortedNumFormula ⟹
        φ.toOneSortedAux ρFreeN ρFreeS
          (Fin.snoc (Fin.castSucc ∘ ρN) (Fin.last k)) (Fin.castSucc ∘ ρS)) := (rfl)
@[simp] theorem BoundedFormula.toOneSortedAux_allS (φ : BoundedFormula L α β n (s + 1)) :
    (∀ˢ φ).toOneSortedAux ρFreeN ρFreeS ρN ρS =
      ∀' ((&(Fin.last k) : L.oneSorted.Term _).oneSortedSetFormula ⟹
        φ.toOneSortedAux ρFreeN ρFreeS
          (Fin.castSucc ∘ ρN) (Fin.snoc (Fin.castSucc ∘ ρS) (Fin.last k))) := (rfl)
@[simp] theorem BoundedFormula.toOneSortedAux_exN (φ : BoundedFormula L α β (n + 1) s) :
    (∃ⁿ φ).toOneSortedAux ρFreeN ρFreeS ρN ρS =
      ∼(∀' ((&(Fin.last k) : L.oneSorted.Term _).oneSortedNumFormula ⟹
        ∼(φ.toOneSortedAux ρFreeN ρFreeS
          (Fin.snoc (Fin.castSucc ∘ ρN) (Fin.last k)) (Fin.castSucc ∘ ρS)))) := (rfl)
@[simp] theorem BoundedFormula.toOneSortedAux_exS (φ : BoundedFormula L α β n (s + 1)) :
    (∃ˢ φ).toOneSortedAux ρFreeN ρFreeS ρN ρS =
      ∼(∀' ((&(Fin.last k) : L.oneSorted.Term _).oneSortedSetFormula ⟹
        ∼(φ.toOneSortedAux ρFreeN ρFreeS
          (Fin.castSucc ∘ ρN) (Fin.snoc (Fin.castSucc ∘ ρS) (Fin.last k))))) := (rfl)
@[simp] theorem BoundedFormula.toOneSortedAux_not (φ : BoundedFormula L α β n s) :
    (∼φ).toOneSortedAux ρFreeN ρFreeS ρN ρS = ∼(φ.toOneSortedAux ρFreeN ρFreeS ρN ρS) := (rfl)
@[simp] theorem BoundedFormula.toOneSortedAux_top :
    (⊤ : BoundedFormula L α β n s).toOneSortedAux ρFreeN ρFreeS ρN ρS = ⊤ := by
  rw [top_def, toOneSortedAux_not, toOneSortedAux_bot]; rfl
@[simp] theorem BoundedFormula.toOneSortedAux_inf (φ ψ : BoundedFormula L α β n s) :
    (φ ⊓ ψ).toOneSortedAux ρFreeN ρFreeS ρN ρS =
      φ.toOneSortedAux ρFreeN ρFreeS ρN ρS ⊓ ψ.toOneSortedAux ρFreeN ρFreeS ρN ρS := by
  rw [inf_def, toOneSortedAux_not, toOneSortedAux_imp, toOneSortedAux_not]; rfl
@[simp] theorem BoundedFormula.toOneSortedAux_sup (φ ψ : BoundedFormula L α β n s) :
    (φ ⊔ ψ).toOneSortedAux ρFreeN ρFreeS ρN ρS =
      φ.toOneSortedAux ρFreeN ρFreeS ρN ρS ⊔ ψ.toOneSortedAux ρFreeN ρFreeS ρN ρS := by
  rw [sup_def, toOneSortedAux_imp, toOneSortedAux_not]; rfl
@[simp] theorem BoundedFormula.toOneSortedAux_iff (φ ψ : BoundedFormula L α β n s) :
    (φ ⇔ ψ).toOneSortedAux ρFreeN ρFreeS ρN ρS =
      (φ.toOneSortedAux ρFreeN ρFreeS ρN ρS ⇔ ψ.toOneSortedAux ρFreeN ρFreeS ρN ρS) := by
  rw [iff_def, toOneSortedAux_inf, toOneSortedAux_imp, toOneSortedAux_imp]; rfl

end ToOneSortedAuxSimp

/-- Translate a second-order bounded formula into a one-sorted bounded formula over `L.oneSorted`,
placing free number variables in the left summand of `α ⊕ β`, free set variables in the right,
bound number variables in `Fin.castAdd s`, and bound set variables in `Fin.natAdd n`. -/
def BoundedFormula.toOneSorted {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'}
    {n s : ℕ} (φ : BoundedFormula L α β n s) :
    L.oneSorted.BoundedFormula (α ⊕ β) (n + s) :=
  φ.toOneSortedAux Sum.inl Sum.inr (Fin.castAdd s) (Fin.natAdd n)

theorem BoundedFormula.toOneSorted_def {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'}
    {n s : ℕ} (φ : BoundedFormula L α β n s) :
    φ.toOneSorted = φ.toOneSortedAux Sum.inl Sum.inr (Fin.castAdd s) (Fin.natAdd n) := (rfl)

section ToOneSortedSimp

variable {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'} {n s : ℕ}

@[simp] theorem BoundedFormula.toOneSorted_falsum :
    (.falsum : BoundedFormula L α β n s).toOneSorted = ⊥ := (rfl)
@[simp] theorem BoundedFormula.toOneSorted_bot :
    (⊥ : BoundedFormula L α β n s).toOneSorted = ⊥ := (rfl)
@[simp] theorem BoundedFormula.toOneSorted_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (t₁ =' t₂ : BoundedFormula L α β n s).toOneSorted =
      ((LHom.sumInl : L →ᴸ L.oneSorted).onTerm
        (t₁.relabel (Sum.map Sum.inl (Fin.castAdd s)))).bdEqual
      ((LHom.sumInl : L →ᴸ L.oneSorted).onTerm
        (t₂.relabel (Sum.map Sum.inl (Fin.castAdd s)))) := (rfl)
@[simp] theorem BoundedFormula.toOneSorted_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (.rel R ts : BoundedFormula L α β n s).toOneSorted =
      .rel (Sum.inl R) fun i => (LHom.sumInl : L →ᴸ L.oneSorted).onTerm
        ((ts i).relabel (Sum.map Sum.inl (Fin.castAdd s))) := (rfl)
@[simp] theorem BoundedFormula.toOneSorted_mem (t : L.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) :
    (.mem t X : BoundedFormula L α β n s).toOneSorted =
      ((LHom.sumInl : L →ᴸ L.oneSorted).onTerm
        (t.relabel (Sum.map Sum.inl (Fin.castAdd s)))).oneSortedMemFormula
          (.var (Sum.map Sum.inr (Fin.natAdd n) X)) := (rfl)
@[simp] theorem BoundedFormula.toOneSorted_imp (φ ψ : BoundedFormula L α β n s) :
    (φ ⟹ ψ).toOneSorted = φ.toOneSorted ⟹ ψ.toOneSorted := (rfl)
@[simp] theorem BoundedFormula.toOneSorted_allN (φ : BoundedFormula L α β (n + 1) s) :
    (∀ⁿ φ).toOneSorted =
      ∀' ((&(Fin.last (n + s)) : L.oneSorted.Term _).oneSortedNumFormula ⟹
        φ.toOneSortedAux Sum.inl Sum.inr
          (Fin.snoc (Fin.castSucc ∘ Fin.castAdd s) (Fin.last (n + s)))
          (Fin.castSucc ∘ Fin.natAdd n)) := (rfl)
@[simp] theorem BoundedFormula.toOneSorted_allS (φ : BoundedFormula L α β n (s + 1)) :
    (∀ˢ φ).toOneSorted =
      ∀' ((&(Fin.last (n + s)) : L.oneSorted.Term _).oneSortedSetFormula ⟹ φ.toOneSorted) := by
  rw [toOneSorted_def, toOneSortedAux_allS, toOneSorted_def]
  have hN : (Fin.castSucc ∘ Fin.castAdd s : Fin n → Fin (n + s + 1)) = Fin.castAdd (s + 1) := by
    funext i; ext; simp
  have hS : Fin.snoc (Fin.castSucc ∘ Fin.natAdd n) (Fin.last (n + s)) =
      (Fin.natAdd n : Fin (s + 1) → Fin (n + s + 1)) := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> ext <;> simp
  rw [hN, hS]
@[simp] theorem BoundedFormula.toOneSorted_not (φ : BoundedFormula L α β n s) :
    (∼φ).toOneSorted = ∼φ.toOneSorted := (rfl)
@[simp] theorem BoundedFormula.toOneSorted_exN (φ : BoundedFormula L α β (n + 1) s) :
    (∃ⁿ φ).toOneSorted =
      ∼(∀' ((&(Fin.last (n + s)) : L.oneSorted.Term _).oneSortedNumFormula ⟹
        ∼(φ.toOneSortedAux Sum.inl Sum.inr
          (Fin.snoc (Fin.castSucc ∘ Fin.castAdd s) (Fin.last (n + s)))
          (Fin.castSucc ∘ Fin.natAdd n)))) := (rfl)
@[simp] theorem BoundedFormula.toOneSorted_exS (φ : BoundedFormula L α β n (s + 1)) :
    (∃ˢ φ).toOneSorted =
      ∼(∀' ((&(Fin.last (n + s)) : L.oneSorted.Term _).oneSortedSetFormula ⟹ ∼φ.toOneSorted)) := by
  rw [exS_def, toOneSorted_not, toOneSorted_allS, toOneSorted_not]
@[simp] theorem BoundedFormula.toOneSorted_top :
    (⊤ : BoundedFormula L α β n s).toOneSorted = ⊤ := BoundedFormula.toOneSortedAux_top
@[simp] theorem BoundedFormula.toOneSorted_inf (φ ψ : BoundedFormula L α β n s) :
    (φ ⊓ ψ).toOneSorted = φ.toOneSorted ⊓ ψ.toOneSorted := BoundedFormula.toOneSortedAux_inf φ ψ
@[simp] theorem BoundedFormula.toOneSorted_sup (φ ψ : BoundedFormula L α β n s) :
    (φ ⊔ ψ).toOneSorted = φ.toOneSorted ⊔ ψ.toOneSorted := BoundedFormula.toOneSortedAux_sup φ ψ
@[simp] theorem BoundedFormula.toOneSorted_iff (φ ψ : BoundedFormula L α β n s) :
    (φ ⇔ ψ).toOneSorted = (φ.toOneSorted ⇔ ψ.toOneSorted) := BoundedFormula.toOneSortedAux_iff φ ψ

end ToOneSortedSimp

/-- Translate a second-order sentence into a one-sorted sentence over `L.oneSorted`. -/
def Sentence.toOneSorted {L : FirstOrder.Language.{u, v}} (φ : Sentence L) :
    L.oneSorted.Sentence :=
  φ.toOneSortedAux id id Fin.elim0 Fin.elim0

theorem Sentence.toOneSorted_def {L : FirstOrder.Language.{u, v}} (φ : Sentence L) :
    φ.toOneSorted = φ.toOneSortedAux id id Fin.elim0 Fin.elim0 := (rfl)

section SentenceToOneSortedSimp

variable {L : FirstOrder.Language.{u, v}}

@[simp] theorem Sentence.toOneSorted_falsum :
    Sentence.toOneSorted (.falsum : Sentence L) = ⊥ := (rfl)
@[simp] theorem Sentence.toOneSorted_bot : Sentence.toOneSorted (⊥ : Sentence L) = ⊥ := (rfl)
@[simp] theorem Sentence.toOneSorted_equal (t₁ t₂ : L.Term (Empty ⊕ Fin 0)) :
    Sentence.toOneSorted (t₁ =' t₂ : Sentence L) =
      ((LHom.sumInl : L →ᴸ L.oneSorted).onTerm t₁).bdEqual
        ((LHom.sumInl : L →ᴸ L.oneSorted).onTerm t₂) := by
  simp [Sentence.toOneSorted_def, Subsingleton.elim (Sum.map (id : Empty → Empty) Fin.elim0) id]
@[simp] theorem Sentence.toOneSorted_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (Empty ⊕ Fin 0)) :
    Sentence.toOneSorted (.rel R ts : Sentence L) =
      .rel (Sum.inl R) fun i => (LHom.sumInl : L →ᴸ L.oneSorted).onTerm (ts i) := by
  simp [Sentence.toOneSorted_def, Subsingleton.elim (Sum.map (id : Empty → Empty) Fin.elim0) id]
@[simp] theorem Sentence.toOneSorted_mem (t : L.Term (Empty ⊕ Fin 0)) (X : Empty ⊕ Fin 0) :
    Sentence.toOneSorted (.mem t X : Sentence L) =
      ((LHom.sumInl : L →ᴸ L.oneSorted).onTerm t).oneSortedMemFormula (.var X) := by
  simp [Sentence.toOneSorted_def, Subsingleton.elim (Sum.map (id : Empty → Empty) Fin.elim0) id]
@[simp] theorem Sentence.toOneSorted_imp (φ ψ : Sentence L) :
    Sentence.toOneSorted (φ ⟹ ψ) = Sentence.toOneSorted φ ⟹ Sentence.toOneSorted ψ := (rfl)
@[simp] theorem Sentence.toOneSorted_not (φ : Sentence L) :
    Sentence.toOneSorted (∼φ) = ∼(Sentence.toOneSorted φ) := (rfl)
@[simp] theorem Sentence.toOneSorted_allN (φ : BareFormula L 1 0) :
    Sentence.toOneSorted (∀ⁿ φ) =
      ∀' ((&0 : L.oneSorted.Term _).oneSortedNumFormula ⟹
        φ.toOneSortedAux id id (fun _ => 0) Fin.elim0) := by
  rw [Sentence.toOneSorted_def, BoundedFormula.toOneSortedAux_allN,
    show Fin.snoc (Fin.castSucc ∘ (Fin.elim0 : Fin 0 → Fin 0)) (Fin.last 0) =
      (fun _ : Fin 1 => (0 : Fin 1)) from funext fun i => by rw [Fin.eq_zero i]; rfl,
    show (Fin.castSucc ∘ (Fin.elim0 : Fin 0 → Fin 0) : Fin 0 → Fin 1) = Fin.elim0 from
      funext fun i => i.elim0]; rfl
@[simp] theorem Sentence.toOneSorted_allS (φ : BareFormula L 0 1) :
    Sentence.toOneSorted (∀ˢ φ) =
      ∀' ((&0 : L.oneSorted.Term _).oneSortedSetFormula ⟹
        φ.toOneSortedAux id id Fin.elim0 (fun _ => 0)) := by
  rw [Sentence.toOneSorted_def, BoundedFormula.toOneSortedAux_allS,
    show Fin.snoc (Fin.castSucc ∘ (Fin.elim0 : Fin 0 → Fin 0)) (Fin.last 0) =
      (fun _ : Fin 1 => (0 : Fin 1)) from funext fun i => by rw [Fin.eq_zero i]; rfl,
    show (Fin.castSucc ∘ (Fin.elim0 : Fin 0 → Fin 0) : Fin 0 → Fin 1) = Fin.elim0 from
      funext fun i => i.elim0]; rfl
@[simp] theorem Sentence.toOneSorted_exN (φ : BareFormula L 1 0) :
    Sentence.toOneSorted (∃ⁿ φ) =
      ∼(∀' ((&0 : L.oneSorted.Term _).oneSortedNumFormula ⟹
        ∼(φ.toOneSortedAux id id (fun _ => 0) Fin.elim0))) := by
  rw [BoundedFormula.exN_def, Sentence.toOneSorted_not, Sentence.toOneSorted_allN,
    BoundedFormula.toOneSortedAux_not]
@[simp] theorem Sentence.toOneSorted_exS (φ : BareFormula L 0 1) :
    Sentence.toOneSorted (∃ˢ φ) =
      ∼(∀' ((&0 : L.oneSorted.Term _).oneSortedSetFormula ⟹
        ∼(φ.toOneSortedAux id id Fin.elim0 (fun _ => 0)))) := by
  rw [BoundedFormula.exS_def, Sentence.toOneSorted_not, Sentence.toOneSorted_allS,
    BoundedFormula.toOneSortedAux_not]
@[simp] theorem Sentence.toOneSorted_top : Sentence.toOneSorted (⊤ : Sentence L) = ⊤ :=
  BoundedFormula.toOneSortedAux_top
@[simp] theorem Sentence.toOneSorted_inf (φ ψ : Sentence L) :
    Sentence.toOneSorted (φ ⊓ ψ) = Sentence.toOneSorted φ ⊓ Sentence.toOneSorted ψ :=
  BoundedFormula.toOneSortedAux_inf φ ψ
@[simp] theorem Sentence.toOneSorted_sup (φ ψ : Sentence L) :
    Sentence.toOneSorted (φ ⊔ ψ) = Sentence.toOneSorted φ ⊔ Sentence.toOneSorted ψ :=
  BoundedFormula.toOneSortedAux_sup φ ψ
@[simp] theorem Sentence.toOneSorted_iff (φ ψ : Sentence L) :
    Sentence.toOneSorted (φ ⇔ ψ) = (Sentence.toOneSorted φ ⇔ Sentence.toOneSorted ψ) :=
  BoundedFormula.toOneSortedAux_iff φ ψ

end SentenceToOneSortedSimp

/-- Translate a second-order theory into the one-sorted theory consisting of `L.oneSortedSortTheory`
together with the translations of all sentences in `T`. -/
def Theory.toOneSorted {L : FirstOrder.Language.{u, v}} (T : Theory L) : L.oneSorted.Theory :=
  L.oneSortedSortTheory ∪ Sentence.toOneSorted '' T

section TheoryToOneSorted

variable {L : FirstOrder.Language.{u, v}}

theorem Theory.mem_toOneSorted_iff {T : Theory L} {ψ : L.oneSorted.Sentence} :
    ψ ∈ T.toOneSorted ↔ ψ ∈ L.oneSortedSortTheory ∨ ∃ φ ∈ T, φ.toOneSorted = ψ := (Iff.rfl)
theorem Theory.oneSortedSortTheory_subset_toOneSorted (T : Theory L) :
    L.oneSortedSortTheory ⊆ T.toOneSorted := Set.subset_union_left
@[simp] theorem Theory.toOneSorted_insert (φ : Sentence L) (T : Theory L) :
    (insert φ T).toOneSorted = insert φ.toOneSorted T.toOneSorted := by
  ext ψ; simp [Theory.toOneSorted, or_left_comm]
@[simp] theorem Theory.toOneSorted_union (T₁ T₂ : Theory L) :
    (T₁ ∪ T₂).toOneSorted = T₁.toOneSorted ∪ T₂.toOneSorted := by
  ext ψ; simp only [Theory.toOneSorted, Set.mem_union, Set.image_union]; tauto

end TheoryToOneSorted

@[simp] theorem Theory.toOneSorted_empty (L : FirstOrder.Language.{u, v}) :
    (∅ : Theory L).toOneSorted = L.oneSortedSortTheory := by
  simp [Theory.toOneSorted]

section RealizeAux

variable {L : FirstOrder.Language.{u, v}} {A : Type w₁} [L.oneSorted.Structure A] [L.Structure A]
  [(LHom.sumInl : L →ᴸ L.oneSorted).IsExpansionOn A] {N : Type w₂} [L.Structure N]

private theorem realize_onTerm_relabel_sumInl (emb : N ↪[L] A)
    {α : Type u'} {γ : Type u''} {n k : ℕ} {ρFreeN : α → γ} {ρN : Fin n → Fin k}
    {w : γ → A} {zs : Fin k → A} {v : α → N} {xs : Fin n → N}
    (hfreeN : w ∘ ρFreeN = emb ∘ v) (hbdN : zs ∘ ρN = emb ∘ xs) (t : L.Term (α ⊕ Fin n)) :
    ((LHom.sumInl : L →ᴸ L.oneSorted).onTerm (t.relabel (Sum.map ρFreeN ρN))).realize
      (Sum.elim w zs) = emb (t.realize (Sum.elim v xs)) := by
  have hsum : Sum.elim w zs ∘ Sum.map ρFreeN ρN = emb ∘ Sum.elim v xs := by
    rw [Sum.elim_comp_map, hfreeN, hbdN, Sum.comp_elim]
  rw [LHom.onTerm_relabel, Term.realize_relabel, hsum, LHom.realize_onTerm]
  exact HomClass.realize_term emb

/-- General satisfaction correspondence for `BoundedFormula.toOneSortedAux` with respect to an
arbitrary `L`-embedding into the number sort and a map into the set sort. -/
theorem BoundedFormula.realize_toOneSortedAux {M : Model N}
    (eN : N ↪[L] A) (eS : CodedSet M → A)
    (heN_range : ∀ a : A, L.OneSortedIsNum A a ↔ ∃ x : N, eN x = a)
    (heS_range : ∀ a : A, L.OneSortedIsSet A a ↔ ∃ X : CodedSet M, eS X = a)
    (he_mem : ∀ x X, L.OneSortedIsMem A (eN x) (eS X) ↔ x ∈ X)
    {α : Type u'} {β : Type v'} {γ : Type u''}
    (ρFreeN : α → γ) (ρFreeS : β → γ)
    {n s k : ℕ} (ρN : Fin n → Fin k) (ρS : Fin s → Fin k)
    (w : γ → A) (zs : Fin k → A) (v : α → N) (xs : Fin n → N)
    (V : β → CodedSet M) (Xs : Fin s → CodedSet M)
    (hfreeN : w ∘ ρFreeN = eN ∘ v) (hfreeS : w ∘ ρFreeS = eS ∘ V)
    (hbdN : zs ∘ ρN = eN ∘ xs) (hbdS : zs ∘ ρS = eS ∘ Xs)
    (φ : BoundedFormula L α β n s) :
    (φ.toOneSortedAux ρFreeN ρFreeS ρN ρS).Realize w zs ↔ φ.Realize M v xs V Xs := by
  induction φ generalizing k with
  | falsum => simp
  | equal t₁ t₂ =>
    simp only [BoundedFormula.toOneSortedAux_equal,
      FirstOrder.Language.BoundedFormula.realize_bdEqual, BoundedFormula.realize_equal,
      realize_onTerm_relabel_sumInl eN hfreeN hbdN, eN.injective.eq_iff]
  | rel R ts =>
    simp only [BoundedFormula.toOneSortedAux_rel, BoundedFormula.realize_rel,
      FirstOrder.Language.BoundedFormula.Realize,
      realize_onTerm_relabel_sumInl eN hfreeN hbdN]
    rw [← LHom.sumInl_onRelation (L := L) (L' := OneSorted.sortLanguage) _ R, LHom.map_onRelation]
    exact eN.map_rel R (fun i => (ts i).realize (Sum.elim v xs))
  | mem t X =>
    have hX : Sum.elim w zs (Sum.map ρFreeS ρS X) = eS (Sum.elim V Xs X) := by
      cases X with
      | inl b => exact congrFun hfreeS b
      | inr i => exact congrFun hbdS i
    simp only [BoundedFormula.toOneSortedAux_mem, Term.realize_oneSortedMemFormula,
      BoundedFormula.realize_mem, Term.realize_var,
      realize_onTerm_relabel_sumInl eN hfreeN hbdN, hX]
    exact he_mem (t.realize (Sum.elim v xs)) (Sum.elim V Xs X)
  | imp φ ψ ih₁ ih₂ =>
    simp [ih₁ ρN ρS zs xs Xs hbdN hbdS, ih₂ ρN ρS zs xs Xs hbdN hbdS]
  | allN φ ih =>
    simp only [BoundedFormula.toOneSortedAux_allN, BoundedFormula.realize_allN,
      FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_imp, Term.realize_oneSortedNumFormula,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
    have hih (x : N) := ih (Fin.snoc (Fin.castSucc ∘ ρN) (Fin.last k)) (Fin.castSucc ∘ ρS)
      (Fin.snoc zs (eN x)) (Fin.snoc xs x) Xs
      (by rw [Fin.snoc_comp_snoc_castSucc_comp, hbdN, Fin.comp_snoc])
      (by rw [← Function.comp_assoc, Fin.snoc_comp_castSucc, hbdS])
    exact ⟨fun h x => (hih x).mp (h (eN x) ((heN_range (eN x)).mpr ⟨x, rfl⟩)),
      fun h a ha => let ⟨x, hx⟩ := (heN_range a).mp ha; hx ▸ (hih x).mpr (h x)⟩
  | allS φ ih =>
    simp only [BoundedFormula.toOneSortedAux_allS, BoundedFormula.realize_allS,
      FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_imp, Term.realize_oneSortedSetFormula,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
    have hih (X : CodedSet M) := ih (Fin.castSucc ∘ ρN) (Fin.snoc (Fin.castSucc ∘ ρS) (Fin.last k))
      (Fin.snoc zs (eS X)) xs (Fin.snoc Xs X)
      (by rw [← Function.comp_assoc, Fin.snoc_comp_castSucc, hbdN])
      (by rw [Fin.snoc_comp_snoc_castSucc_comp, hbdS, Fin.comp_snoc])
    exact ⟨fun h X => (hih X).mp (h (eS X) ((heS_range (eS X)).mpr ⟨X, rfl⟩)),
      fun h a ha => let ⟨X, hX⟩ := (heS_range a).mp ha; hX ▸ (hih X).mpr (h X)⟩

/-- General sentence satisfaction correspondence for `Sentence.toOneSorted` with respect to an
arbitrary `L`-embedding into the number sort and a map into the set sort. -/
theorem Sentence.realize_toOneSorted {M : SecondOrder.Model N}
    (eN : N ↪[L] A) (eS : CodedSet M → A)
    (heN_range : ∀ a : A, L.OneSortedIsNum A a ↔ ∃ x : N, eN x = a)
    (heS_range : ∀ a : A, L.OneSortedIsSet A a ↔ ∃ X : CodedSet M, eS X = a)
    (he_mem : ∀ x X, L.OneSortedIsMem A (eN x) (eS X) ↔ x ∈ X)
    (φ : Sentence L) :
    FirstOrder.Language.Sentence.Realize A φ.toOneSorted ↔ Sentence.Realize M φ := by
  rw [Sentence.realize_def, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize,
    Subsingleton.elim (default : Fin 0 → A) Fin.elim0,
    Subsingleton.elim (default : Empty → A) Empty.elim]
  exact BoundedFormula.realize_toOneSortedAux eN eS heN_range heS_range he_mem
    id id Fin.elim0 Fin.elim0 Empty.elim Fin.elim0 Empty.elim Fin.elim0 Empty.elim Fin.elim0
    (funext fun a => a.elim) (funext fun a => a.elim)
    (funext fun i => i.elim0) (funext fun i => i.elim0) φ

/-- General theory satisfaction correspondence for `Theory.toOneSorted` when `A` models
`L.oneSortedSortTheory`. -/
theorem Theory.model_toOneSorted_iff [FirstOrder.Language.Theory.Model A L.oneSortedSortTheory]
    {M : SecondOrder.Model N} (eN : N ↪[L] A) (eS : CodedSet M → A)
    (heN_range : ∀ a : A, L.OneSortedIsNum A a ↔ ∃ x : N, eN x = a)
    (heS_range : ∀ a : A, L.OneSortedIsSet A a ↔ ∃ X : CodedSet M, eS X = a)
    (he_mem : ∀ x X, L.OneSortedIsMem A (eN x) (eS X) ↔ x ∈ X) (T : Theory L) :
    FirstOrder.Language.Theory.Model A T.toOneSorted ↔
      TauCeti.SecondOrder.Theory.Model M T := by
  rw [Theory.toOneSorted, FirstOrder.Language.Theory.model_union_iff]
  simp only [(inferInstance : FirstOrder.Language.Theory.Model A L.oneSortedSortTheory), true_and,
    FirstOrder.Language.Theory.model_iff, Set.forall_mem_image,
    Sentence.realize_toOneSorted eN eS heN_range heS_range he_mem,
    TauCeti.SecondOrder.Theory.model_iff]

end RealizeAux

end Translation

namespace OneSorted

section SumStructure

/-- Interpretation of the auxiliary sort/membership language `sortLanguage` on `N ⊕ CodedSet M`. -/
scoped instance sumSortStructure {N : Type w} (M : Model N) :
    sortLanguage.Structure (N ⊕ CodedSet M) where
  funMap f := Empty.elim f
  RelMap r xs :=
    match r with
    | .num => (xs 0).isLeft
    | .set => (xs 0).isRight
    | .mem =>
      match xs 0, xs 1 with
      | .inl x, .inr X => x ∈ X
      | _, _ => False

variable {L : FirstOrder.Language.{u, v}} {N : Type w} [L.Structure N]

/-- The `L`-structure on `N ⊕ CodedSet M` extending `N` on `Sum.inl`-tuples and returning a
fixed element of `N` outside the number sort (with relations false outside `Sum.inl`-tuples).
Combined with `sumSortStructure` via `FirstOrder.Language.sumStructure`, this equips
`N ⊕ CodedSet M` with its `L.oneSorted`-structure. -/
noncomputable scoped instance sumLStructure (M : Model N) : L.Structure (N ⊕ CodedSet M) where
  funMap f xs :=
    if h : ∀ i, (xs i).isLeft then
      Sum.inl (Structure.funMap (L := L) f fun i => (xs i).getLeft (h i))
    else
      Sum.inl (Classical.choice M.nonempty_carrier)
  RelMap {l} R ys :=
    ∃ xs : Fin l → N, ys = Sum.inl ∘ xs ∧ Structure.RelMap (L := L) R xs

@[simp] theorem oneSortedIsNum_sum_iff (M : Model N) (a : N ⊕ CodedSet M) :
    L.OneSortedIsNum (N ⊕ CodedSet M) a ↔ a.isLeft := (Iff.rfl)
@[simp] theorem oneSortedIsSet_sum_iff (M : Model N) (a : N ⊕ CodedSet M) :
    L.OneSortedIsSet (N ⊕ CodedSet M) a ↔ a.isRight := (Iff.rfl)
theorem oneSortedIsMem_sum_iff (M : Model N) (a b : N ⊕ CodedSet M) :
    L.OneSortedIsMem (N ⊕ CodedSet M) a b ↔
      ∃ (x : N) (X : CodedSet M), a = Sum.inl x ∧ b = Sum.inr X ∧ x ∈ X := by
  rw [oneSortedIsMem_def, oneSortedMemRel_def]
  have h := LHom.map_onRelation (ϕ := (LHom.sumInr : sortLanguage →ᴸ L.oneSorted))
    (R := (SortRel.mem : sortLanguage.Relations 2)) ![a, b]
  dsimp only [LHom.sumInr] at h
  rw [h]
  cases a <;> cases b <;> simp [Structure.RelMap]
@[simp] theorem oneSortedIsMem_sum_inl_inr_iff (M : Model N) (x : N) (X : CodedSet M) :
    L.OneSortedIsMem (N ⊕ CodedSet M) (Sum.inl x) (Sum.inr X) ↔ x ∈ X := by
  simp [oneSortedIsMem_sum_iff]
@[simp] theorem not_oneSortedIsMem_sum_inr_left (M : Model N) (X : CodedSet M)
    (b : N ⊕ CodedSet M) :
    ¬ L.OneSortedIsMem (N ⊕ CodedSet M) (Sum.inr X) b := by
  simp [oneSortedIsMem_sum_iff]
@[simp] theorem not_oneSortedIsMem_sum_inl_right (M : Model N) (a : N ⊕ CodedSet M) (x : N) :
    ¬ L.OneSortedIsMem (N ⊕ CodedSet M) a (Sum.inl x) := by
  simp [oneSortedIsMem_sum_iff]
@[simp] theorem funMap_sum_inl (M : Model N) {l : ℕ} (f : L.Functions l) (xs : Fin l → N) :
    Structure.funMap (L := L) (M := N ⊕ CodedSet M) f (Sum.inl ∘ xs) =
      Sum.inl (Structure.funMap (L := L) f xs) :=
  dite_eq_left (fun _ => rfl)
theorem relMap_sum_iff (M : Model N) {l : ℕ} (R : L.Relations l) (ys : Fin l → N ⊕ CodedSet M) :
    Structure.RelMap (L := L) (M := N ⊕ CodedSet M) R ys ↔
      ∃ xs : Fin l → N, ys = Sum.inl ∘ xs ∧ Structure.RelMap (L := L) R xs := (Iff.rfl)
@[simp] theorem relMap_sum_inl (M : Model N) {l : ℕ} (R : L.Relations l) (xs : Fin l → N) :
    Structure.RelMap (L := L) (M := N ⊕ CodedSet M) R (Sum.inl ∘ xs) ↔
      Structure.RelMap (L := L) R xs := by
  constructor
  · rintro ⟨xs', hxs', hR⟩
    exact (funext fun i => Sum.inl_injective (congrFun hxs' i).symm) ▸ hR
  · exact fun hR => ⟨xs, rfl, hR⟩

private noncomputable def sumInlEmb (M : Model N) :
    FirstOrder.Language.Embedding L N (N ⊕ CodedSet M) where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_fun' f xs := (funMap_sum_inl M f xs).symm
  map_rel' R xs := relMap_sum_inl M R xs
@[simp] private theorem sumInlEmb_apply (M : Model N) (x : N) :
    sumInlEmb (L := L) M x = Sum.inl x := rfl

/-- The one-sorted encoding `N ⊕ CodedSet M` of any extensional model `M` satisfies
`L.oneSortedSortTheory`. -/
theorem model_oneSortedSortTheory_sum (M : Model N) :
    FirstOrder.Language.Theory.Model (N ⊕ CodedSet M) L.oneSortedSortTheory := by
  rw [model_oneSortedSortTheory_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    cases a <;> simp
  · exact ⟨Sum.inl (Classical.choice M.nonempty_carrier), by simp⟩
  · exact ⟨Sum.inr (Classical.choice inferInstance), by simp⟩
  · intro a b ha hb hmem
    cases a with
    | inl x => simp at ha
    | inr X =>
      cases b with
      | inl y => simp at hb
      | inr Y =>
        congr 1
        exact CodedSet.ext fun x => by
          simpa using hmem (Sum.inl x) (by simp)
  · intro l f xs hxs
    have hxs' : ∀ i, (xs i).isLeft := fun i => (oneSortedIsNum_sum_iff M (xs i)).mp (hxs i)
    have heq : xs = Sum.inl ∘ fun i => (xs i).getLeft (hxs' i) :=
      funext fun i => (Sum.inl_getLeft (xs i) (hxs' i)).symm
    rw [LHom.funMap_sumInl, heq, funMap_sum_inl]
    simp

end SumStructure

end OneSorted

section ForwardSatisfaction

open scoped OneSorted

variable {L : FirstOrder.Language.{u, v}} {N : Type w} [L.Structure N] {M : SecondOrder.Model N}

private theorem oneSortedIsNum_sum_range (M : Model N) (a : N ⊕ CodedSet M) :
    L.OneSortedIsNum (N ⊕ CodedSet M) a ↔ ∃ x : N, OneSorted.sumInlEmb (L := L) M x = a := by
  simpa only [OneSorted.oneSortedIsNum_sum_iff, OneSorted.sumInlEmb_apply,
    Set.mem_ofPred_eq, Set.mem_range] using
    Set.ext_iff.mp (Set.range_inl (α := N) (β := CodedSet M)).symm a

private theorem oneSortedIsSet_sum_range (M : Model N) (a : N ⊕ CodedSet M) :
    L.OneSortedIsSet (N ⊕ CodedSet M) a ↔ ∃ X : CodedSet M, Sum.inr X = a :=
  Set.ext_iff.mp (Set.range_inr (α := N) (β := CodedSet M)).symm a

/-- Realization of a translated bounded formula in `N ⊕ CodedSet M` agrees with second-order
realization in `M`. -/
@[simp] theorem BoundedFormula.realize_toOneSorted_sum {α : Type u'} {β : Type v'} {n s : ℕ}
    {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (φ : BoundedFormula L α β n s) :
    φ.toOneSorted.Realize (Sum.elim (Sum.inl ∘ v) (Sum.inr ∘ V))
      (Fin.append (Sum.inl ∘ xs) (Sum.inr ∘ Xs)) ↔ φ.Realize M v xs V Xs :=
  BoundedFormula.realize_toOneSortedAux (OneSorted.sumInlEmb (L := L) M) Sum.inr
    (oneSortedIsNum_sum_range M) (oneSortedIsSet_sum_range M)
    (OneSorted.oneSortedIsMem_sum_inl_inr_iff M) Sum.inl Sum.inr (Fin.castAdd s) (Fin.natAdd n)
    _ _ v xs V Xs rfl rfl (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _)) φ

/-- Satisfaction of a translated sentence in `N ⊕ CodedSet M` agrees with satisfaction in `M`. -/
@[simp] theorem Sentence.realize_toOneSorted_sum (φ : Sentence L) :
    FirstOrder.Language.Sentence.Realize (N ⊕ CodedSet M) φ.toOneSorted ↔
      Sentence.Realize M φ :=
  Sentence.realize_toOneSorted (OneSorted.sumInlEmb (L := L) M) Sum.inr
    (oneSortedIsNum_sum_range M) (oneSortedIsSet_sum_range M)
    (OneSorted.oneSortedIsMem_sum_inl_inr_iff M) φ

/-- `N ⊕ CodedSet M` satisfies `T.toOneSorted` iff `M` satisfies `T`. -/
@[simp] theorem Theory.model_toOneSorted_sum_iff (T : Theory L) :
    FirstOrder.Language.Theory.Model (N ⊕ CodedSet M) T.toOneSorted ↔
      TauCeti.SecondOrder.Theory.Model M T :=
  letI : FirstOrder.Language.Theory.Model (N ⊕ CodedSet M) L.oneSortedSortTheory :=
    OneSorted.model_oneSortedSortTheory_sum M
  Theory.model_toOneSorted_iff (OneSorted.sumInlEmb (L := L) M) Sum.inr
    (oneSortedIsNum_sum_range M) (oneSortedIsSet_sum_range M)
    (OneSorted.oneSortedIsMem_sum_inl_inr_iff M) T

end ForwardSatisfaction

end TauCeti.SecondOrder

namespace FirstOrder.Language

open TauCeti.SecondOrder

section Extraction

variable (L : Language.{u, v}) (A : Type w) [L.oneSorted.Structure A]

/-- The subset of the number sort of `A` consisting of all elements related to `a` by
`L.OneSortedIsMem`. -/
def oneSortedSetOfElem (a : A) : Set {x : A // L.OneSortedIsNum A x} :=
  {x | L.OneSortedIsMem A x.val a}

@[simp] theorem mem_oneSortedSetOfElem_iff {a : A} {x : {x : A // L.OneSortedIsNum A x}} :
    x ∈ L.oneSortedSetOfElem A a ↔ L.OneSortedIsMem A x.val a := (Iff.rfl)

variable [Theory.Model A L.oneSortedSortTheory]

/-- The number sort of a model `A` of `L.oneSortedSortTheory`, viewed as an `L`-substructure of the
reduct `(LHom.sumInl : L →ᴸ L.oneSorted).reduct A`. -/
def oneSortedNumSubstructure :
    @Substructure L A ((LHom.sumInl : L →ᴸ L.oneSorted).reduct A) :=
  letI : L.Structure A := (LHom.sumInl : L →ᴸ L.oneSorted).reduct A
  { carrier := {a : A | L.OneSortedIsNum A a}
    fun_mem := fun f xs hxs => by
      rw [← LHom.funMap_sumInl (L := L) (L' := TauCeti.SecondOrder.OneSorted.sortLanguage)]
      exact (model_oneSortedSortTheory_iff.mp inferInstance).2.2.2.2 f xs hxs }

@[simp] theorem mem_oneSortedNumSubstructure_iff {a : A} :
    a ∈ L.oneSortedNumSubstructure A ↔ L.OneSortedIsNum A a := (Iff.rfl)

/-- The `L`-structure on the number sort `{a : A // L.OneSortedIsNum A a}` extracted from a model
`A` of `L.oneSortedSortTheory`, induced from `(LHom.sumInl : L →ᴸ L.oneSorted).reduct A`. -/
@[instance_reducible]
def oneSortedExtractStructure : L.Structure {a : A // L.OneSortedIsNum A a} :=
  letI : L.Structure A := (LHom.sumInl : L →ᴸ L.oneSorted).reduct A
  Substructure.inducedStructure (S := L.oneSortedNumSubstructure A)

scoped[TauCeti.SecondOrder.OneSorted] attribute [instance]
  FirstOrder.Language.oneSortedExtractStructure

open scoped TauCeti.SecondOrder.OneSorted

@[simp] theorem coe_funMap_oneSortedExtractStructure {l : ℕ} (f : L.Functions l)
    (xs : Fin l → {a : A // L.OneSortedIsNum A a}) :
    (Structure.funMap (L := L) f xs).val =
      Structure.funMap (L := L.oneSorted) (Sum.inl f) (Subtype.val ∘ xs) := by
  let : L.Structure A := (LHom.sumInl : L →ᴸ L.oneSorted).reduct A
  exact (L.oneSortedNumSubstructure A).subtype.map_fun f xs

@[simp] theorem relMap_oneSortedExtractStructure {l : ℕ} (R : L.Relations l)
    (xs : Fin l → {a : A // L.OneSortedIsNum A a}) :
    Structure.RelMap (L := L) R xs ↔
      Structure.RelMap (L := L.oneSorted) (Sum.inl R) (Subtype.val ∘ xs) := by
  let : L.Structure A := (LHom.sumInl : L →ᴸ L.oneSorted).reduct A
  exact ((L.oneSortedNumSubstructure A).subtype.map_rel R xs).symm

/-- The extensional second-order model extracted from a model `A` of `L.oneSortedSortTheory`. -/
def oneSortedExtractModel : TauCeti.SecondOrder.Model {a : A // L.OneSortedIsNum A a} where
  sets := L.oneSortedSetOfElem A '' {a : A | L.OneSortedIsSet A a}
  nonempty_carrier :=
    let ⟨a, ha⟩ := (model_oneSortedSortTheory_iff.mp inferInstance).2.1
    ⟨⟨a, ha⟩⟩
  nonempty_sets :=
    let ⟨a, ha⟩ := (model_oneSortedSortTheory_iff.mp inferInstance).2.2.1
    ⟨L.oneSortedSetOfElem A a, ⟨a, ha, rfl⟩⟩

@[simp] theorem mem_oneSortedExtractModel_sets_iff (s : Set {a : A // L.OneSortedIsNum A a}) :
    s ∈ (L.oneSortedExtractModel A).sets ↔
      ∃ a : A, L.OneSortedIsSet A a ∧ L.oneSortedSetOfElem A a = s := (Iff.rfl)

/-- Canonical equivalence between the coded sets of `L.oneSortedExtractModel A` and the set sort
of `A`. -/
noncomputable def oneSortedCodedSetEquivSetSort :
    CodedSet (L.oneSortedExtractModel A) ≃ {a : A // L.OneSortedIsSet A a} :=
  _root_.Equiv.symm <|
    _root_.Equiv.ofBijective
      (fun a : {a : A // L.OneSortedIsSet A a} =>
        (⟨L.oneSortedSetOfElem A a.val, ⟨a.val, a.property, rfl⟩⟩ :
          CodedSet (L.oneSortedExtractModel A)))
      ⟨by
        intro a b hab
        apply Subtype.ext
        refine (model_oneSortedSortTheory_iff.mp inferInstance).2.2.2.1
          a.val b.val a.property b.property ?_
        intro x hx
        have h := congrArg
          (fun X : CodedSet (L.oneSortedExtractModel A) =>
            (⟨x, hx⟩ : {y : A // L.OneSortedIsNum A y}) ∈ X)
          hab
        simpa only [← CodedSet.mem_carrier, mem_oneSortedSetOfElem_iff] using iff_of_eq h,
       by
        rintro ⟨_, ⟨a, ha, rfl⟩⟩
        exact ⟨⟨a, ha⟩, rfl⟩⟩

@[simp] theorem oneSortedCodedSetEquivSetSort_symm_apply (a : {a : A // L.OneSortedIsSet A a}) :
    ((L.oneSortedCodedSetEquivSetSort A).symm a : Set {x : A // L.OneSortedIsNum A x}) =
      L.oneSortedSetOfElem A a.val := (rfl)
@[simp] theorem oneSortedIsMem_oneSortedCodedSetEquivSetSort_iff
    (x : {a : A // L.OneSortedIsNum A a}) (X : CodedSet (L.oneSortedExtractModel A)) :
    L.OneSortedIsMem A x.val (L.oneSortedCodedSetEquivSetSort A X).val ↔ x ∈ X := by
  rw [← mem_oneSortedSetOfElem_iff, ← oneSortedCodedSetEquivSetSort_symm_apply, SetLike.mem_coe,
    (L.oneSortedCodedSetEquivSetSort A).symm_apply_apply]

/-- Canonical bijection between the disjoint union of the extracted number and set sorts and the
underlying domain `A`. -/
noncomputable def oneSortedSumEquiv :
    ({a : A // L.OneSortedIsNum A a} ⊕ CodedSet (L.oneSortedExtractModel A)) ≃ A := by
  classical
  have hpart := (model_oneSortedSortTheory_iff (L := L) (A := A).mp inferInstance).1
  exact (Equiv.sumCongr (.refl _)
    ((L.oneSortedCodedSetEquivSetSort A).trans
      (Equiv.subtypeEquivRight fun a => iff_not_comm.mp (hpart a)))).trans
    (Equiv.sumCompl (L.OneSortedIsNum A))
@[simp] theorem oneSortedSumEquiv_inl (x : {a : A // L.OneSortedIsNum A a}) :
    L.oneSortedSumEquiv A (Sum.inl x) = x.val := by classical simp [oneSortedSumEquiv]
@[simp] theorem oneSortedSumEquiv_inr (X : CodedSet (L.oneSortedExtractModel A)) :
    L.oneSortedSumEquiv A (Sum.inr X) = (L.oneSortedCodedSetEquivSetSort A X).val := by
  classical simp [oneSortedSumEquiv]

end Extraction

end FirstOrder.Language

namespace TauCeti.SecondOrder

open FirstOrder.Language

section BackwardSatisfaction

open scoped OneSorted

variable {L : FirstOrder.Language.{u, v}} {A : Type w}
  [L.oneSorted.Structure A] [FirstOrder.Language.Theory.Model A L.oneSortedSortTheory]

private theorem oneSortedIsNum_extract_range (a : A) :
    letI : L.Structure A := (LHom.sumInl : L →ᴸ L.oneSorted).reduct A
    L.OneSortedIsNum A a ↔ ∃ x : {a : A // L.OneSortedIsNum A a},
      (L.oneSortedNumSubstructure A).subtype x = a :=
  ⟨fun ha => ⟨⟨a, ha⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.property⟩

private theorem oneSortedIsSet_extract_range (a : A) :
    L.OneSortedIsSet A a ↔ ∃ X : CodedSet (L.oneSortedExtractModel A),
      (L.oneSortedCodedSetEquivSetSort A X).val = a :=
  Set.ext_iff.mp
    ((EquivLike.range_comp Subtype.val (L.oneSortedCodedSetEquivSetSort A)).trans
      (Subtype.range_val_subtype (p := L.OneSortedIsSet A))).symm a

/-- Realization of a translated bounded formula in `A ⊨ L.oneSortedSortTheory` agrees with
second-order realization in the extracted model `L.oneSortedExtractModel A`. -/
@[simp] theorem BoundedFormula.realize_toOneSorted_extract {α : Type u'} {β : Type v'} {n s : ℕ}
    {v : α → {a : A // L.OneSortedIsNum A a}} {xs : Fin n → {a : A // L.OneSortedIsNum A a}}
    {V : β → CodedSet (L.oneSortedExtractModel A)}
    {Xs : Fin s → CodedSet (L.oneSortedExtractModel A)}
    (φ : BoundedFormula L α β n s) :
    φ.toOneSorted.Realize
      (Sum.elim (Subtype.val ∘ v) (fun b => (L.oneSortedCodedSetEquivSetSort A (V b)).val))
      (Fin.append (Subtype.val ∘ xs) (fun i => (L.oneSortedCodedSetEquivSetSort A (Xs i)).val)) ↔
      φ.Realize (L.oneSortedExtractModel A) v xs V Xs :=
  letI : L.Structure A := (LHom.sumInl : L →ᴸ L.oneSorted).reduct A
  BoundedFormula.realize_toOneSortedAux (L.oneSortedNumSubstructure A).subtype
    (fun X => (L.oneSortedCodedSetEquivSetSort A X).val)
    oneSortedIsNum_extract_range oneSortedIsSet_extract_range
    (L.oneSortedIsMem_oneSortedCodedSetEquivSetSort_iff A)
    Sum.inl Sum.inr (Fin.castAdd s) (Fin.natAdd n)
    _ _ v xs V Xs rfl rfl (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _)) φ

/-- Satisfaction of a translated sentence in `A ⊨ L.oneSortedSortTheory` agrees with satisfaction
in the extracted model `L.oneSortedExtractModel A`. -/
@[simp] theorem Sentence.realize_toOneSorted_extract (φ : Sentence L) :
    FirstOrder.Language.Sentence.Realize A φ.toOneSorted ↔
      Sentence.Realize (L.oneSortedExtractModel A) φ :=
  letI : L.Structure A := (LHom.sumInl : L →ᴸ L.oneSorted).reduct A
  Sentence.realize_toOneSorted (L.oneSortedNumSubstructure A).subtype
    (fun X => (L.oneSortedCodedSetEquivSetSort A X).val)
    oneSortedIsNum_extract_range oneSortedIsSet_extract_range
    (L.oneSortedIsMem_oneSortedCodedSetEquivSetSort_iff A) φ

/-- A model `A` of `L.oneSortedSortTheory` satisfies `T.toOneSorted` iff the extracted model
`L.oneSortedExtractModel A` satisfies `T`. -/
@[simp] theorem Theory.model_toOneSorted_extract_iff (T : Theory L) :
    FirstOrder.Language.Theory.Model A T.toOneSorted ↔
      TauCeti.SecondOrder.Theory.Model (L.oneSortedExtractModel A) T :=
  letI : L.Structure A := (LHom.sumInl : L →ᴸ L.oneSorted).reduct A
  Theory.model_toOneSorted_iff (L.oneSortedNumSubstructure A).subtype
    (fun X => (L.oneSortedCodedSetEquivSetSort A X).val)
    oneSortedIsNum_extract_range oneSortedIsSet_extract_range
    (L.oneSortedIsMem_oneSortedCodedSetEquivSetSort_iff A) T

end BackwardSatisfaction

section ModelTheory

open scoped Cardinal FirstOrder TauCeti.SecondOrder

section ExtractHelper

open scoped OneSorted

private theorem extract_of_elementaryEmbedding {L : FirstOrder.Language.{u, v}}
    {N : Type w₁} [L.Structure N] (M : Model N)
    {A : Type w₂} [L.oneSorted.Structure A]
    (f : A ↪ₑ[L.oneSorted] (N ⊕ CodedSet M)) :
    letI : FirstOrder.Language.Theory.Model A L.oneSortedSortTheory :=
      (f.theory_model_iff L.oneSortedSortTheory).mpr (OneSorted.model_oneSortedSortTheory_sum M)
    ∃ _ : ElementaryEmbedding L (L.oneSortedExtractModel A) M,
      #({a : A // L.OneSortedIsNum A a} ⊕ CodedSet (L.oneSortedExtractModel A)) = #A := by
  let : FirstOrder.Language.Theory.Model A L.oneSortedSortTheory :=
    (f.theory_model_iff L.oneSortedSortTheory).mpr (OneSorted.model_oneSortedSortTheory_sum M)
  have hcomp (a : A) : f ∘ ![a] = ![f a] := funext fun i => by rw [Fin.eq_zero i]; rfl
  have hnum (a : A) : L.OneSortedIsNum A a ↔ (f a).isLeft := by
    rw [oneSortedIsNum_def, ← f.map_rel L.oneSortedNumRel ![a], hcomp]
    exact OneSorted.oneSortedIsNum_sum_iff M (f a)
  have hset (a : A) : L.OneSortedIsSet A a ↔ (f a).isRight := by
    rw [oneSortedIsSet_def, ← f.map_rel L.oneSortedSetRel ![a], hcomp]
    exact OneSorted.oneSortedIsSet_sum_iff M (f a)
  let toFunN : {a : A // L.OneSortedIsNum A a} → N := fun x =>
    (f x.val).getLeft ((hnum x.val).mp x.property)
  let toFunS : CodedSet (L.oneSortedExtractModel A) → CodedSet M := fun X =>
    let a := L.oneSortedCodedSetEquivSetSort A X
    (f a.val).getRight ((hset a.val).mp a.property)
  refine ⟨⟨toFunN, toFunS, fun {n s} φ xs Xs => ?_⟩,
    Cardinal.mk_congr (L.oneSortedSumEquiv A)⟩
  have h1 := BoundedFormula.realize_toOneSorted_sum (M := M)
    (v := Empty.elim) (V := Empty.elim) (xs := toFunN ∘ xs) (Xs := toFunS ∘ Xs) φ
  have h2 := BoundedFormula.realize_toOneSorted_extract (A := A)
    (v := Empty.elim) (V := Empty.elim) (xs := xs) (Xs := Xs) φ
  have hmap := f.map_boundedFormula φ.toOneSorted
    (Sum.elim ((Subtype.val : {a : A // L.OneSortedIsNum A a} → A) ∘ Empty.elim)
      (fun b => (L.oneSortedCodedSetEquivSetSort A (Empty.elim b)).val))
    (Fin.append (Subtype.val ∘ xs) (fun i => (L.oneSortedCodedSetEquivSetSort A (Xs i)).val))
  have hv : f ∘ Sum.elim (Subtype.val ∘ (Empty.elim : Empty → {a : A // L.OneSortedIsNum A a}))
      (fun b => (L.oneSortedCodedSetEquivSetSort A (Empty.elim b)).val) =
      Sum.elim (Sum.inl ∘ Empty.elim) (Sum.inr ∘ Empty.elim) :=
    funext fun x => x.elim Empty.elim Empty.elim
  have hxs : f ∘ Fin.append (Subtype.val ∘ xs)
      (fun i => (L.oneSortedCodedSetEquivSetSort A (Xs i)).val) =
      Fin.append (Sum.inl ∘ (toFunN ∘ xs)) (Sum.inr ∘ (toFunS ∘ Xs)) := by
    rw [Fin.comp_append]
    congr 1 <;> funext i
    · exact (Sum.inl_getLeft _ _).symm
    · exact (Sum.inr_getRight _ _).symm
  rw [hv, hxs] at hmap
  exact h1.symm.trans (hmap.trans h2)

end ExtractHelper

/-- Any extensional model `M ⊨ T` in an arbitrary universe `w` witnesses satisfiability of the
one-sorted translation `T.toOneSorted`. -/
theorem Theory.Model.isSatisfiable_toOneSorted {L : FirstOrder.Language.{u, v}} {N : Type w}
    [L.Structure N] {M : SecondOrder.Model N} {T : Theory L} (hM : M ⊨ T) :
    T.toOneSorted.IsSatisfiable := by
  open scoped OneSorted in
  have : Nonempty (N ⊕ CodedSet M) := ⟨Sum.inl (Classical.choice M.nonempty_carrier)⟩
  have : FirstOrder.Language.Theory.Model (N ⊕ CodedSet M) T.toOneSorted :=
    (Theory.model_toOneSorted_sum_iff T).mpr hM
  exact FirstOrder.Language.Theory.Model.isSatisfiable (N ⊕ CodedSet M)

/-- A second-order theory `T` is satisfiable iff its one-sorted translation `T.toOneSorted` is
satisfiable. -/
theorem Theory.isSatisfiable_toOneSorted_iff {L : FirstOrder.Language.{u, v}} (T : Theory L) :
    T.toOneSorted.IsSatisfiable ↔ T.IsSatisfiable := by
  open scoped OneSorted in
  rw [Theory.isSatisfiable_def]
  constructor
  · rintro ⟨A⟩
    have : FirstOrder.Language.Theory.Model A L.oneSortedSortTheory :=
      A.is_model.mono T.oneSortedSortTheory_subset_toOneSorted
    exact ⟨{a : A // L.OneSortedIsNum A a}, inferInstance, L.oneSortedExtractModel A,
      (Theory.model_toOneSorted_extract_iff T).mp A.is_model⟩
  · rintro ⟨N, inst, M, hM⟩
    exact hM.isSatisfiable_toOneSorted

/-- Any extensional model `M ⊨ T` in an arbitrary universe `w` witnesses `T.IsSatisfiable` in the
minimal universe `max u v`. -/
theorem Theory.Model.isSatisfiable {L : FirstOrder.Language.{u, v}} {N : Type w} [L.Structure N]
    {M : SecondOrder.Model N} {T : Theory L} (hM : M ⊨ T) : T.IsSatisfiable :=
  (Theory.isSatisfiable_toOneSorted_iff T).mp hM.isSatisfiable_toOneSorted

/-- Semantic entailment `T.Entails φ` transfers to any model `M ⊨ T` in an arbitrary universe
`w`. -/
theorem Theory.Entails.realize {L : FirstOrder.Language.{u, v}} {N : Type w} [L.Structure N]
    {M : SecondOrder.Model N} {T : Theory L} {φ : Sentence L} (h : T.Entails φ) (hM : M ⊨ T) :
    M ⊨ φ := by
  by_contra hneg
  have hsat : (insert (∼φ) T).IsSatisfiable :=
    ((Theory.model_insert_iff M (∼φ) T).mpr ⟨Sentence.realize_not.mpr hneg, hM⟩).isSatisfiable
  exact (Theory.entails_iff_not_isSatisfiable T φ).mp h hsat

/-- **Compactness theorem for monadic second-order logic with extensional semantics**: a theory
is satisfiable if and only if every finite subtheory is satisfiable. -/
theorem Theory.isSatisfiable_iff_isFinitelySatisfiable {L : FirstOrder.Language.{u, v}}
    (T : Theory L) : T.IsSatisfiable ↔ T.IsFinitelySatisfiable := by
  refine ⟨Theory.IsSatisfiable.isFinitelySatisfiable, fun hfin => ?_⟩
  rw [← Theory.isSatisfiable_toOneSorted_iff,
    FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro S₀ hS₀
  have hdiff : (S₀ : L.oneSorted.Theory) \ L.oneSortedSortTheory ⊆ Sentence.toOneSorted '' T :=
    Set.sdiff_subset_iff.mpr hS₀
  obtain ⟨t, ht_sub, ht_fin, ht_eq⟩ :=
    Set.Finite.exists_subset_finite_image_eq S₀.finite_toSet.sdiff hdiff
  obtain ⟨T₀, rfl⟩ := ht_fin.exists_finset_coe
  have hS₀_sub : (S₀ : L.oneSorted.Theory) ⊆ Theory.toOneSorted (T₀ : Theory L) :=
    Set.sdiff_subset_iff.mp (ht_eq ▸ Set.Subset.rfl)
  exact ((Theory.isSatisfiable_toOneSorted_iff (T₀ : Theory L)).mpr
    (Theory.isFinitelySatisfiable_def.mp hfin T₀ ht_sub)).mono hS₀_sub

/-- **Downward Löwenheim–Skolem theorem for extensional second-order models**: for any infinite
cardinal `κ` with `L.card ≤ κ ≤ #(N ⊕ CodedSet M)`, `M` admits an elementary embedding from a model
`M'` in universe `w₂` whose combined carrier `N' ⊕ CodedSet M'` has cardinality `κ`. -/
theorem Model.exists_elementaryEmbedding_card_eq_of_le {L : FirstOrder.Language.{u, v}}
    {N : Type w₁} [L.Structure N] (M : Model N)
    (κ : Cardinal.{w₂}) (hκ : Cardinal.aleph0 ≤ κ)
    (hL : Cardinal.lift.{w₂} L.card ≤ Cardinal.lift.{max u v} κ)
    (hM : Cardinal.lift.{w₁} κ ≤ Cardinal.lift.{w₂} #(N ⊕ CodedSet M)) :
    ∃ (N' : Type w₂) (_ : L.Structure N') (M' : Model N'),
      Nonempty (ElementaryEmbedding L M' M) ∧ #(N' ⊕ CodedSet M') = κ := by
  open scoped OneSorted in
  obtain ⟨A, ⟨f⟩, hA⟩ :=
    FirstOrder.Language.exists_elementaryEmbedding_card_eq_of_le L.oneSorted
      (N ⊕ CodedSet M) κ hκ (L.card_oneSorted_le_of_aleph0_le hκ hL) hM
  let : FirstOrder.Language.Theory.Model A L.oneSortedSortTheory :=
    (f.theory_model_iff L.oneSortedSortTheory).mpr (OneSorted.model_oneSortedSortTheory_sum M)
  obtain ⟨e, hcard⟩ := extract_of_elementaryEmbedding M f
  exact ⟨{a : A // L.OneSortedIsNum A a}, inferInstance, L.oneSortedExtractModel A,
    ⟨e⟩, hcard.trans hA⟩

/-- **Countable downward Löwenheim–Skolem theorem** for extensional second-order models over a
countable language (including `L2`): every model `M` admits an elementary embedding from a model
`M'` on a countable carrier `N' : Type` with countably many coded sets. -/
theorem Model.exists_countable_elementaryEmbedding {L : FirstOrder.Language.{u, v}}
    [Countable L.Symbols] {N : Type w} [L.Structure N] (M : Model N) :
    ∃ (N' : Type) (_ : L.Structure N') (M' : Model N'),
      Countable N' ∧ Countable (CodedSet M') ∧ Nonempty (ElementaryEmbedding L M' M) := by
  classical
  by_cases hfin : Finite (N ⊕ CodedSet M)
  · open scoped OneSorted in
    have : Countable (N ⊕ CodedSet M) := Finite.to_countable
    have : Small.{0} (N ⊕ CodedSet M) := Countable.toSmall _
    let e := equivShrink.{0} (N ⊕ CodedSet M)
    let A := e.bundledInduced L.oneSorted
    let f : A ↪ₑ[L.oneSorted] (N ⊕ CodedSet M) :=
      (e.bundledInducedEquiv L.oneSorted).symm.toElementaryEmbedding
    let : FirstOrder.Language.Theory.Model A L.oneSortedSortTheory :=
      (f.theory_model_iff L.oneSortedSortTheory).mpr (OneSorted.model_oneSortedSortTheory_sum M)
    obtain ⟨emb, hcard⟩ := extract_of_elementaryEmbedding M f
    have : Finite A := Finite.of_equiv (N ⊕ CodedSet M) e
    obtain ⟨hN', hS'⟩ : Countable {a : A // L.OneSortedIsNum A a} ∧
        Countable (CodedSet (L.oneSortedExtractModel A)) := by
      simpa only [Cardinal.mk_sum, Cardinal.add_le_aleph0, Cardinal.lift_le_aleph0,
        Cardinal.mk_le_aleph0_iff] using
        hcard.le.trans (Cardinal.mk_le_aleph0_iff.mpr Finite.to_countable)
    exact ⟨{a : A // L.OneSortedIsNum A a}, inferInstance, L.oneSortedExtractModel A,
      hN', hS', ⟨emb⟩⟩
  · have : Infinite (N ⊕ CodedSet M) := not_finite_iff_infinite.mp hfin
    have hL : Cardinal.lift.{0} L.card ≤
        Cardinal.lift.{max u v} (Cardinal.aleph0 : Cardinal.{0}) := by
      rw [FirstOrder.Language.card, Cardinal.lift_aleph0, Cardinal.lift_id'.{0, max u v}]
      exact Cardinal.mk_le_aleph0_iff.mpr inferInstance
    have hM : Cardinal.lift.{w} (ℵ₀ : Cardinal.{0}) ≤ Cardinal.lift.{0} #(N ⊕ CodedSet M) := by
      simpa using Cardinal.aleph0_le_mk (N ⊕ CodedSet M)
    obtain ⟨N', inst, M', ⟨e⟩, hcard⟩ :=
      M.exists_elementaryEmbedding_card_eq_of_le (ℵ₀ : Cardinal.{0}) le_rfl hL hM
    obtain ⟨hN', hS'⟩ : Countable N' ∧ Countable (CodedSet M') := by
      simpa only [Cardinal.mk_sum, Cardinal.add_le_aleph0, Cardinal.lift_le_aleph0,
        Cardinal.mk_le_aleph0_iff] using hcard.le
    exact ⟨N', inst, M', hN', hS', ⟨e⟩⟩

end ModelTheory

end TauCeti.SecondOrder
