/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Syntax.Semantics
public import Mathlib.ModelTheory.Satisfiability
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Basic
import TauCeti.Data.Fin.Tuple.Basic

/-!
# One-sorted translation of monadic second-order logic

This file translates monadic second-order syntax and extensional semantics over an arbitrary
first-order language `L` into Mathlib's one-sorted `FirstOrder.Language`, by adjoining two unary
sort predicates (`num` and `set`) and a binary membership relation (`mem`) to `L`.

The sort theory `OneSorted.sortTheory L` axiomatizes that `num` and `set` partition the domain,
that both sorts are nonempty, that every function symbol of `L` maps `num`-tuples to `num`, and
that `set`-elements are determined by their `num`-members. Every second-order model `M` over `N`
yields a one-sorted model on `N ⊕ CodedSet M` agreeing on all translated formulas, and conversely
every one-sorted model `A ⊨ sortTheory L` yields an extensional second-order model on
`{a : A // IsNum L A a}` whose coded sets are in bijection with `{a : A // IsSet L A a}`.

Transporting Mathlib's first-order compactness and downward Löwenheim–Skolem theorems along this
correspondence yields:

* `TauCeti.SecondOrder.Theory.Model.isSatisfiable` and
  `TauCeti.SecondOrder.Theory.Entails.realize`: universe transfer for satisfiability and semantic
  entailment;
* `TauCeti.SecondOrder.Theory.isSatisfiable_iff_isFinitelySatisfiable`: compactness for
  second-order theories with extensional semantics;
* `TauCeti.SecondOrder.Model.exists_elementary_card_eq_of_le` and
  `TauCeti.SecondOrder.Model.exists_countable_elementary`: downward Löwenheim–Skolem for
  extensional second-order models.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.2.1–I.2.3.
-/

public section

universe u v u' v' u'' w w₁ w₂

namespace TauCeti.SecondOrder

open FirstOrder.Language

namespace OneSorted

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
  complete := by
    rintro ⟨_, r⟩
    cases r <;> simp

instance : Fintype (Σ n, ULift.{v} (SortRel n)) where
  elems := {⟨1, ULift.up .num⟩, ⟨1, ULift.up .set⟩, ⟨2, ULift.up .mem⟩}
  complete := by
    rintro ⟨_, ⟨r⟩⟩
    cases r <;> simp

/-- The one-sorted first-order language extending `L` with unary sort predicates `num` and `set`
and binary membership `mem`. -/
@[expose] def language (L : FirstOrder.Language.{u, v}) : FirstOrder.Language.{u, v} where
  Functions := L.Functions
  Relations n := L.Relations n ⊕ ULift.{v} (SortRel n)

/-- Canonical language homomorphism embedding `L` into `OneSorted.language L`. -/
def toLanguageHom (L : FirstOrder.Language.{u, v}) : L →ᴸ language L where
  onFunction _ f := f
  onRelation _ R := Sum.inl R

/-- Unary relation symbol for the number sort in `OneSorted.language L`. -/
def numRel (L : FirstOrder.Language.{u, v}) : (language L).Relations 1 :=
  Sum.inr (ULift.up .num)

/-- Unary relation symbol for the set sort in `OneSorted.language L`. -/
def setRel (L : FirstOrder.Language.{u, v}) : (language L).Relations 1 :=
  Sum.inr (ULift.up .set)

/-- Binary relation symbol for membership in `OneSorted.language L`. -/
def memRel (L : FirstOrder.Language.{u, v}) : (language L).Relations 2 :=
  Sum.inr (ULift.up .mem)

/-- Interpretation of the number-sort predicate in a `OneSorted.language L`-structure `A`. -/
def IsNum (L : FirstOrder.Language.{u, v}) (A : Type w) [(language L).Structure A] (a : A) :
    Prop :=
  Structure.RelMap (L := language L) (numRel L) ![a]

/-- Interpretation of the set-sort predicate in a `OneSorted.language L`-structure `A`. -/
def IsSet (L : FirstOrder.Language.{u, v}) (A : Type w) [(language L).Structure A] (a : A) :
    Prop :=
  Structure.RelMap (L := language L) (setRel L) ![a]

/-- Interpretation of the membership predicate in a `OneSorted.language L`-structure `A`. -/
def IsMem (L : FirstOrder.Language.{u, v}) (A : Type w) [(language L).Structure A] (x X : A) :
    Prop :=
  Structure.RelMap (L := language L) (memRel L) ![x, X]

theorem isNum_def {L : FirstOrder.Language.{u, v}} {A : Type w} [(language L).Structure A] {a : A} :
    IsNum L A a ↔ Structure.RelMap (L := language L) (numRel L) ![a] :=
  (Iff.rfl)

theorem isSet_def {L : FirstOrder.Language.{u, v}} {A : Type w} [(language L).Structure A] {a : A} :
    IsSet L A a ↔ Structure.RelMap (L := language L) (setRel L) ![a] :=
  (Iff.rfl)

theorem isMem_def {L : FirstOrder.Language.{u, v}} {A : Type w} [(language L).Structure A]
    {x X : A} :
    IsMem L A x X ↔ Structure.RelMap (L := language L) (memRel L) ![x, X] :=
  (Iff.rfl)

/-- Decomposition of the symbols of `OneSorted.language L` into symbols of `L` and the three
auxiliary sort/membership relations. -/
def symbolsEquiv (L : FirstOrder.Language.{u, v}) :
    (language L).Symbols ≃ L.Symbols ⊕ (Σ n, ULift.{v} (SortRel n)) :=
  (Equiv.sumCongr (.refl _) (Equiv.sigmaSumDistrib _ _)).trans (Equiv.sumAssoc _ _ _).symm

instance [Fintype L.Symbols] : Fintype (language L).Symbols :=
  Fintype.ofEquiv _ (symbolsEquiv L).symm

instance [Countable L.Symbols] : Countable (language L).Symbols :=
  Countable.of_equiv _ (symbolsEquiv L).symm

/-- Adding the three sort/membership relation symbols increases the language cardinality by `3`. -/
theorem card_language (L : FirstOrder.Language.{u, v}) :
    (language L).card = L.card + 3 := by
  open scoped Cardinal in
  have hsort : #(Σ n, ULift.{v} (SortRel n)) = (3 : Cardinal.{v}) := by
    have hc : Fintype.card (Σ n, ULift.{v} (SortRel n)) = 3 := by decide
    simp [Cardinal.mk_fintype, hc]
  rw [FirstOrder.Language.card, FirstOrder.Language.card,
    Cardinal.mk_congr (symbolsEquiv L), Cardinal.mk_sum, hsort,
    Cardinal.lift_id'.{v, max u v}, Cardinal.lift_ofNat]

/-- For an infinite cardinal `κ`, `OneSorted.language L` has cardinality at most `κ` whenever `L`
does. -/
theorem card_language_le_of_aleph0_le {L : FirstOrder.Language.{u, v}} {κ : Cardinal.{w}}
    (hκ : Cardinal.aleph0 ≤ κ)
    (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ) :
    Cardinal.lift.{w} (language L).card ≤ Cardinal.lift.{max u v} κ := by
  open scoped Cardinal in
  rw [card_language, Cardinal.lift_add, Cardinal.lift_ofNat]
  have h3_lt : (3 : Cardinal.{max u v w}) < Cardinal.aleph0 := by
    simp
  have h3 : (3 : Cardinal.{max u v w}) ≤ Cardinal.lift.{max u v} κ :=
    h3_lt.le.trans (Cardinal.aleph0_le_lift.mpr hκ)
  exact (Cardinal.add_le_max _ _).trans (max_le (max_le hL h3)
    (Cardinal.aleph0_le_lift.mpr hκ))

section SortAxioms

open scoped FirstOrder

/-- Formula asserting that a term belongs to the number sort. -/
def numFormula {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ}
    (t : (language L).Term (α ⊕ Fin n)) : (language L).BoundedFormula α n :=
  (numRel L).boundedFormula₁ t

/-- Formula asserting that a term belongs to the set sort. -/
def setFormula {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ}
    (t : (language L).Term (α ⊕ Fin n)) : (language L).BoundedFormula α n :=
  (setRel L).boundedFormula₁ t

/-- Formula asserting membership `t₁ ∈ t₂` in `OneSorted.language L`. -/
def memFormula {L : FirstOrder.Language.{u, v}} {α : Type u'} {n : ℕ}
    (t₁ t₂ : (language L).Term (α ⊕ Fin n)) : (language L).BoundedFormula α n :=
  (memRel L).boundedFormula₂ t₁ t₂

/-- Universally quantify all `l` bound variables of `φ`, relativized to the number sort. -/
def allNumGuard {L : FirstOrder.Language.{u, v}} :
    {l : ℕ} → (language L).BoundedFormula Empty l → (language L).Sentence
  | 0, φ => φ
  | l + 1, φ => allNumGuard (∀' (numFormula (&(Fin.last l)) ⟹ φ))

@[simp]
theorem realize_allNumGuard {L : FirstOrder.Language.{u, v}} {A : Type w}
    [(language L).Structure A] {l : ℕ} (φ : (language L).BoundedFormula Empty l) :
    A ⊨ allNumGuard φ ↔
      ∀ xs : Fin l → A, (∀ i, IsNum L A (xs i)) → φ.Realize Empty.elim xs := by
  induction l with
  | zero =>
    simp only [allNumGuard, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.Realize]
    constructor
    · intro h xs _
      rwa [Subsingleton.elim xs default, Subsingleton.elim (Empty.elim : Empty → A) default]
    · intro h
      have h0 := h default (fun i => Fin.elim0 i)
      rwa [Subsingleton.elim (Empty.elim : Empty → A) default] at h0
  | succ l ih =>
    rw [allNumGuard, ih]
    constructor
    · intro h xs hxs
      have hl := h (Fin.init xs) (fun i => hxs i.castSucc)
      simp only [FirstOrder.Language.BoundedFormula.realize_all,
        FirstOrder.Language.BoundedFormula.realize_imp, numFormula,
        FirstOrder.Language.BoundedFormula.realize_rel₁, Function.comp_apply,
        FirstOrder.Language.Term.realize_var, Sum.elim_inr, Fin.snoc_last, ← isNum_def] at hl
      have := hl (xs (Fin.last l)) (hxs (Fin.last l))
      rwa [Fin.snoc_init_self] at this
    · intro h xs hxs
      simp only [FirstOrder.Language.BoundedFormula.realize_all,
        FirstOrder.Language.BoundedFormula.realize_imp, numFormula,
        FirstOrder.Language.BoundedFormula.realize_rel₁, Function.comp_apply,
        FirstOrder.Language.Term.realize_var, Sum.elim_inr, Fin.snoc_last, ← isNum_def]
      intro a ha
      refine h (Fin.snoc xs a) fun i => ?_
      refine Fin.lastCases ?_ ?_ i
      · simpa using ha
      · intro j; simpa using hxs j

/-- Axiom asserting that `num` and `set` partition the domain. -/
def sortPartitionSentence (L : FirstOrder.Language.{u, v}) : (language L).Sentence :=
  ∀' (numFormula (&0) ⇔ ∼(setFormula (&0)))

/-- Axiom asserting that the number sort is nonempty. -/
def nonemptyNumSentence (L : FirstOrder.Language.{u, v}) : (language L).Sentence :=
  ∃' (numFormula (&0))

/-- Axiom asserting that the set sort is nonempty. -/
def nonemptySetSentence (L : FirstOrder.Language.{u, v}) : (language L).Sentence :=
  ∃' (setFormula (&0))

/-- Axiom asserting that an `l`-ary function symbol `f` of `L` maps `num`-tuples to `num`. -/
def funClosedSentence {L : FirstOrder.Language.{u, v}} {l : ℕ} (f : L.Functions l) :
    (language L).Sentence :=
  allNumGuard (numFormula (.func f fun i => &i))

/-- Axiom asserting extensionality of elements of the set sort with respect to `num`-elements. -/
def setExtSentence (L : FirstOrder.Language.{u, v}) : (language L).Sentence :=
  ∀' (setFormula (&0) ⟹
    ∀' (setFormula (&1) ⟹
      (∀' (numFormula (&2) ⟹ (memFormula (&2) (&0) ⇔ memFormula (&2) (&1)))) ⟹
      (&0 =' &1)))

/-- The theory of valid one-sorted encodings of extensional monadic second-order `L`-structures. -/
def sortTheory (L : FirstOrder.Language.{u, v}) : (language L).Theory :=
  {sortPartitionSentence L, nonemptyNumSentence L, nonemptySetSentence L, setExtSentence L} ∪
    Set.range fun p : Σ l, L.Functions l => funClosedSentence p.2

@[simp]
theorem realize_sortPartitionSentence {L : FirstOrder.Language.{u, v}} {A : Type w}
    [(language L).Structure A] :
    A ⊨ sortPartitionSentence L ↔ ∀ a : A, IsNum L A a ↔ ¬ IsSet L A a := by
  simp [sortPartitionSentence, numFormula, setFormula, isNum_def, isSet_def,
    FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
    Subsingleton.elim (default : Fin 0 → A) ![], Matrix.Fin.snoc_vecEmpty]

@[simp]
theorem realize_nonemptyNumSentence {L : FirstOrder.Language.{u, v}} {A : Type w}
    [(language L).Structure A] :
    A ⊨ nonemptyNumSentence L ↔ ∃ a : A, IsNum L A a := by
  simp [nonemptyNumSentence, numFormula, isNum_def,
    FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
    Subsingleton.elim (default : Fin 0 → A) ![], Matrix.Fin.snoc_vecEmpty]

@[simp]
theorem realize_nonemptySetSentence {L : FirstOrder.Language.{u, v}} {A : Type w}
    [(language L).Structure A] :
    A ⊨ nonemptySetSentence L ↔ ∃ a : A, IsSet L A a := by
  simp [nonemptySetSentence, setFormula, isSet_def,
    FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
    Subsingleton.elim (default : Fin 0 → A) ![], Matrix.Fin.snoc_vecEmpty]

@[simp]
theorem realize_funClosedSentence {L : FirstOrder.Language.{u, v}} {A : Type w}
    [(language L).Structure A] {l : ℕ} (f : L.Functions l) :
    A ⊨ funClosedSentence f ↔
      ∀ xs : Fin l → A, (∀ i, IsNum L A (xs i)) →
        IsNum L A (Structure.funMap (L := language L) f xs) := by
  simp only [funClosedSentence, realize_allNumGuard, numFormula, isNum_def,
    FirstOrder.Language.BoundedFormula.realize_rel₁]
  rfl

@[simp]
theorem realize_setExtSentence {L : FirstOrder.Language.{u, v}} {A : Type w}
    [(language L).Structure A] :
    A ⊨ setExtSentence L ↔
      ∀ a b : A, IsSet L A a → IsSet L A b →
        (∀ x : A, IsNum L A x → (IsMem L A x a ↔ IsMem L A x b)) → a = b := by
  simp only [setExtSentence, numFormula, setFormula, memFormula, isNum_def, isSet_def, isMem_def,
    FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp,
    FirstOrder.Language.BoundedFormula.realize_iff,
    FirstOrder.Language.BoundedFormula.realize_rel₁,
    FirstOrder.Language.BoundedFormula.realize_rel₂,
    FirstOrder.Language.BoundedFormula.realize_bdEqual,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Subsingleton.elim (default : Fin 0 → A) ![], Matrix.Fin.snoc_vecEmpty,
    Matrix.Fin.snoc_vecCons, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  exact ⟨fun h a b ha hb hmem => h a ha b hb hmem, fun h a ha b hb hmem => h a b ha hb hmem⟩

/-- Semantic characterization of models of `OneSorted.sortTheory L`. -/
theorem model_sortTheory_iff {L : FirstOrder.Language.{u, v}} {A : Type w}
    [(language L).Structure A] :
    A ⊨ sortTheory L ↔
      (∀ a : A, IsNum L A a ↔ ¬ IsSet L A a) ∧
      (∃ a : A, IsNum L A a) ∧
      (∃ a : A, IsSet L A a) ∧
      (∀ a b : A, IsSet L A a → IsSet L A b →
        (∀ x : A, IsNum L A x → (IsMem L A x a ↔ IsMem L A x b)) → a = b) ∧
      (∀ {l : ℕ} (f : L.Functions l) (xs : Fin l → A),
        (∀ i, IsNum L A (xs i)) → IsNum L A (Structure.funMap (L := language L) f xs)) := by
  simp only [FirstOrder.Language.Theory.model_iff, sortTheory, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_range]
  constructor
  · intro h
    refine ⟨realize_sortPartitionSentence.mp (h _ (Or.inl (Or.inl rfl))),
      realize_nonemptyNumSentence.mp (h _ (Or.inl (Or.inr (Or.inl rfl)))),
      realize_nonemptySetSentence.mp (h _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))),
      realize_setExtSentence.mp (h _ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))),
      fun f xs hxs => (realize_funClosedSentence f).mp (h _ (Or.inr ⟨⟨_, f⟩, rfl⟩)) xs hxs⟩
  · rintro ⟨hpart, hnum, hset, hext, hfun⟩ φ (hφ | ⟨⟨l, f⟩, rfl⟩)
    · rcases hφ with rfl | rfl | rfl | rfl
      · exact realize_sortPartitionSentence.mpr hpart
      · exact realize_nonemptyNumSentence.mpr hnum
      · exact realize_nonemptySetSentence.mpr hset
      · exact realize_setExtSentence.mpr hext
    · exact (realize_funClosedSentence f).mpr (hfun f)

end SortAxioms

end OneSorted

section Translation

open scoped FirstOrder

/-- General index-tracking translation of a monadic second-order bounded formula into a one-sorted
bounded formula in `OneSorted.language L`. -/
def BoundedFormula.toOneSortedAux {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'}
    {γ : Type u''} (ρFreeN : α → γ) (ρFreeS : β → γ) :
    {n s k : ℕ} → (Fin n → Fin k) → (Fin s → Fin k) →
      BoundedFormula L α β n s → (OneSorted.language L).BoundedFormula γ k
  | _, _, _, _, _, .falsum => ⊥
  | _, _, _, ρN, _, .equal t₁ t₂ =>
    ((OneSorted.toLanguageHom L).onTerm (t₁.relabel (Sum.map ρFreeN ρN))).bdEqual
      ((OneSorted.toLanguageHom L).onTerm (t₂.relabel (Sum.map ρFreeN ρN)))
  | _, _, _, ρN, _, .rel R ts =>
    .rel (Sum.inl R) fun i =>
      (OneSorted.toLanguageHom L).onTerm ((ts i).relabel (Sum.map ρFreeN ρN))
  | _, _, _, ρN, ρS, .mem t X =>
    OneSorted.memFormula
      ((OneSorted.toLanguageHom L).onTerm (t.relabel (Sum.map ρFreeN ρN)))
      (.var (Sum.map ρFreeS ρS X))
  | _, _, _, ρN, ρS, .imp φ ψ =>
    φ.toOneSortedAux ρFreeN ρFreeS ρN ρS ⟹ ψ.toOneSortedAux ρFreeN ρFreeS ρN ρS
  | _, _, k, ρN, ρS, .allN φ =>
    ∀' (OneSorted.numFormula (&(Fin.last k)) ⟹
      φ.toOneSortedAux ρFreeN ρFreeS
        (Fin.snoc (Fin.castSucc ∘ ρN) (Fin.last k)) (Fin.castSucc ∘ ρS))
  | _, _, k, ρN, ρS, .allS φ =>
    ∀' (OneSorted.setFormula (&(Fin.last k)) ⟹
      φ.toOneSortedAux ρFreeN ρFreeS
        (Fin.castSucc ∘ ρN) (Fin.snoc (Fin.castSucc ∘ ρS) (Fin.last k)))

/-- Translate a second-order bounded formula into a one-sorted bounded formula over
`OneSorted.language L`, placing free number variables in the left summand of `α ⊕ β`, free set
variables in the right, bound number variables in `Fin.castAdd s`, and bound set variables in
`Fin.natAdd n`. -/
def BoundedFormula.toOneSorted {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'}
    {n s : ℕ} (φ : BoundedFormula L α β n s) :
    (OneSorted.language L).BoundedFormula (α ⊕ β) (n + s) :=
  φ.toOneSortedAux Sum.inl Sum.inr (Fin.castAdd s) (Fin.natAdd n)

/-- Translate a second-order sentence into a one-sorted sentence over `OneSorted.language L`. -/
def Sentence.toOneSorted {L : FirstOrder.Language.{u, v}} (φ : Sentence L) :
    (OneSorted.language L).Sentence :=
  φ.toOneSortedAux id id Fin.elim0 Fin.elim0

/-- Translate a second-order theory into the one-sorted theory consisting of `OneSorted.sortTheory`
together with the translations of all sentences in `T`. -/
def Theory.toOneSorted {L : FirstOrder.Language.{u, v}} (T : Theory L) :
    (OneSorted.language L).Theory :=
  OneSorted.sortTheory L ∪ Sentence.toOneSorted '' T

private theorem realize_onTerm_toLanguageHom {L : FirstOrder.Language.{u, v}}
    {A : Type w₁} [(OneSorted.language L).Structure A]
    {N : Type w₂} [L.Structure N] (eN : N → A)
    (heN_fun : ∀ {l : ℕ} (f : L.Functions l) (xs : Fin l → N),
      Structure.funMap (L := OneSorted.language L) f (eN ∘ xs) =
        eN (Structure.funMap (L := L) f xs))
    {δ : Type*} (t : L.Term δ) (u : δ → N) :
    ((OneSorted.toLanguageHom L).onTerm t).realize (eN ∘ u) = eN (t.realize u) := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    simp only [LHom.onTerm, Term.realize_func]
    have hcomp : (fun i => ((OneSorted.toLanguageHom L).onTerm (ts i)).realize (eN ∘ u)) =
        eN ∘ fun i => (ts i).realize u := funext ih
    rw [hcomp]
    exact heN_fun f (fun i => (ts i).realize u)

private theorem realize_onTerm_relabel_toLanguageHom {L : FirstOrder.Language.{u, v}}
    {A : Type w₁} [(OneSorted.language L).Structure A] {N : Type w₂} [L.Structure N]
    (eN : N → A)
    (heN_fun : ∀ {l : ℕ} (f : L.Functions l) (xs : Fin l → N),
      Structure.funMap (L := OneSorted.language L) f (eN ∘ xs) =
        eN (Structure.funMap (L := L) f xs))
    {α : Type u'} {γ : Type u''} {n k : ℕ} {ρFreeN : α → γ} {ρN : Fin n → Fin k}
    {w : γ → A} {zs : Fin k → A} {v : α → N} {xs : Fin n → N}
    (hfreeN : w ∘ ρFreeN = eN ∘ v) (hbdN : zs ∘ ρN = eN ∘ xs) (t : L.Term (α ⊕ Fin n)) :
    ((OneSorted.toLanguageHom L).onTerm (t.relabel (Sum.map ρFreeN ρN))).realize
      (Sum.elim w zs) = eN (t.realize (Sum.elim v xs)) := by
  have hsum : Sum.elim w zs ∘ Sum.map ρFreeN ρN = eN ∘ Sum.elim v xs := by
    rw [Sum.elim_comp_map, hfreeN, hbdN, Sum.comp_elim]
  rw [LHom.onTerm_relabel, Term.realize_relabel, hsum]
  exact realize_onTerm_toLanguageHom eN heN_fun t (Sum.elim v xs)

private theorem realize_toOneSortedAux {L : FirstOrder.Language.{u, v}}
    {A : Type w₁} [(OneSorted.language L).Structure A]
    {N : Type w₂} [L.Structure N] {M : Model N}
    (eN : N → A) (eS : CodedSet M → A)
    (heN_inj : Function.Injective eN)
    (heN_range : ∀ a : A, OneSorted.IsNum L A a ↔ ∃ x : N, eN x = a)
    (heS_range : ∀ a : A, OneSorted.IsSet L A a ↔ ∃ X : CodedSet M, eS X = a)
    (heN_fun : ∀ {l : ℕ} (f : L.Functions l) (xs : Fin l → N),
      Structure.funMap (L := OneSorted.language L) f (eN ∘ xs) =
        eN (Structure.funMap (L := L) f xs))
    (heN_rel : ∀ {l : ℕ} (R : L.Relations l) (xs : Fin l → N),
      Structure.RelMap (L := OneSorted.language L) (Sum.inl R) (eN ∘ xs) ↔
        Structure.RelMap (L := L) R xs)
    (he_mem : ∀ x X, OneSorted.IsMem L A (eN x) (eS X) ↔ x ∈ X)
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
  | falsum => simp [BoundedFormula.toOneSortedAux]
  | equal t₁ t₂ =>
    simp only [BoundedFormula.toOneSortedAux,
      FirstOrder.Language.BoundedFormula.realize_bdEqual, BoundedFormula.realize_equal,
      realize_onTerm_relabel_toLanguageHom eN heN_fun hfreeN hbdN, heN_inj.eq_iff]
  | rel R ts =>
    simp only [BoundedFormula.toOneSortedAux, BoundedFormula.realize_rel,
      FirstOrder.Language.BoundedFormula.Realize,
      realize_onTerm_relabel_toLanguageHom eN heN_fun hfreeN hbdN]
    exact heN_rel R (fun i => (ts i).realize (Sum.elim v xs))
  | mem t X =>
    have hX : Sum.elim w zs (Sum.map ρFreeS ρS X) = eS (Sum.elim V Xs X) := by
      cases X with
      | inl b => exact congrFun hfreeS b
      | inr i => exact congrFun hbdS i
    simp only [BoundedFormula.toOneSortedAux, OneSorted.memFormula,
      FirstOrder.Language.BoundedFormula.realize_rel₂, BoundedFormula.realize_mem,
      FirstOrder.Language.Term.realize_var,
      realize_onTerm_relabel_toLanguageHom eN heN_fun hfreeN hbdN, hX, ← OneSorted.isMem_def]
    exact he_mem (t.realize (Sum.elim v xs)) (Sum.elim V Xs X)
  | imp φ ψ ih₁ ih₂ =>
    simp [BoundedFormula.toOneSortedAux,
      ih₁ ρN ρS zs xs Xs hbdN hbdS, ih₂ ρN ρS zs xs Xs hbdN hbdS]
  | allN φ ih =>
    simp only [BoundedFormula.toOneSortedAux, BoundedFormula.realize_allN,
      FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_imp, OneSorted.numFormula,
      FirstOrder.Language.BoundedFormula.realize_rel₁, Function.comp_apply,
      FirstOrder.Language.Term.realize_var, Sum.elim_inr, Fin.snoc_last, ← OneSorted.isNum_def]
    have hih (x : N) := ih (Fin.snoc (Fin.castSucc ∘ ρN) (Fin.last k)) (Fin.castSucc ∘ ρS)
      (Fin.snoc zs (eN x)) (Fin.snoc xs x) Xs
      (by rw [Fin.snoc_comp_snoc_castSucc_comp, hbdN, Fin.comp_snoc])
      (by rw [← Function.comp_assoc, Fin.snoc_comp_castSucc, hbdS])
    exact ⟨fun h x => (hih x).mp (h (eN x) ((heN_range (eN x)).mpr ⟨x, rfl⟩)),
      fun h a ha => let ⟨x, hx⟩ := (heN_range a).mp ha; hx ▸ (hih x).mpr (h x)⟩
  | allS φ ih =>
    simp only [BoundedFormula.toOneSortedAux, BoundedFormula.realize_allS,
      FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_imp, OneSorted.setFormula,
      FirstOrder.Language.BoundedFormula.realize_rel₁, Function.comp_apply,
      FirstOrder.Language.Term.realize_var, Sum.elim_inr, Fin.snoc_last, ← OneSorted.isSet_def]
    have hih (X : CodedSet M) := ih (Fin.castSucc ∘ ρN) (Fin.snoc (Fin.castSucc ∘ ρS) (Fin.last k))
      (Fin.snoc zs (eS X)) xs (Fin.snoc Xs X)
      (by rw [← Function.comp_assoc, Fin.snoc_comp_castSucc, hbdN])
      (by rw [Fin.snoc_comp_snoc_castSucc_comp, hbdS, Fin.comp_snoc])
    exact ⟨fun h X => (hih X).mp (h (eS X) ((heS_range (eS X)).mpr ⟨X, rfl⟩)),
      fun h a ha => let ⟨X, hX⟩ := (heS_range a).mp ha; hX ▸ (hih X).mpr (h X)⟩

end Translation

namespace OneSorted

section SumStructure

variable {L : FirstOrder.Language.{u, v}} {N : Type w} [L.Structure N]

/-- The one-sorted `OneSorted.language L`-structure on `N ⊕ CodedSet M` induced by an extensional
second-order model `M` over `N`. Function symbols act as in `N` on `Sum.inl`-tuples and return a
fixed element of `N` outside the number sort. -/
noncomputable scoped instance sumStructure (M : Model N) : (language L).Structure (N ⊕ CodedSet M)
    where
  funMap {l} f xs := by
    classical
    exact if h : ∀ i, (xs i).isLeft then
      Sum.inl (Structure.funMap (L := L) f fun i => (xs i).getLeft (h i))
    else
      Sum.inl (Classical.choice M.nonempty_carrier)
  RelMap {l} r xs :=
    match r with
    | .inl R =>
      if h : ∀ i, (xs i).isLeft then
        Structure.RelMap (L := L) R fun i => (xs i).getLeft (h i)
      else
        False
    | .inr ⟨.num⟩ => (xs 0).isLeft
    | .inr ⟨.set⟩ => (xs 0).isRight
    | .inr ⟨.mem⟩ =>
      match xs 0, xs 1 with
      | .inl x, .inr X => x ∈ X
      | _, _ => False

@[simp]
theorem isNum_sum_iff (M : Model N) (a : N ⊕ CodedSet M) :
    IsNum L (N ⊕ CodedSet M) a ↔ a.isLeft :=
  (Iff.rfl)

@[simp]
theorem isSet_sum_iff (M : Model N) (a : N ⊕ CodedSet M) :
    IsSet L (N ⊕ CodedSet M) a ↔ a.isRight :=
  (Iff.rfl)

@[simp]
theorem isMem_sum_inl_inr_iff (M : Model N) (x : N) (X : CodedSet M) :
    IsMem L (N ⊕ CodedSet M) (Sum.inl x) (Sum.inr X) ↔ x ∈ X :=
  (Iff.rfl)

@[simp]
theorem funMap_sum_inl (M : Model N) {l : ℕ} (f : L.Functions l) (xs : Fin l → N) :
    Structure.funMap (L := language L) (M := N ⊕ CodedSet M) f (Sum.inl ∘ xs) =
      Sum.inl (Structure.funMap (L := L) f xs) := by
  classical
  simp [Structure.funMap]

@[simp]
theorem relMap_sum_inl (M : Model N) {l : ℕ} (R : L.Relations l) (xs : Fin l → N) :
    Structure.RelMap (L := language L) (M := N ⊕ CodedSet M) (Sum.inl R) (Sum.inl ∘ xs) ↔
      Structure.RelMap (L := L) R xs := by
  simp [Structure.RelMap]

/-- The one-sorted encoding `N ⊕ CodedSet M` of any extensional model `M` satisfies
`OneSorted.sortTheory L`. -/
theorem model_sortTheory_sum (M : Model N) :
    FirstOrder.Language.Theory.Model (N ⊕ CodedSet M) (sortTheory L) := by
  rw [model_sortTheory_iff]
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
  · intro l f xs _
    classical
    simp only [isNum_sum_iff, Structure.funMap]
    split_ifs <;> rfl

end SumStructure

end OneSorted

section ForwardSatisfaction

open scoped OneSorted

variable {L : FirstOrder.Language.{u, v}} {N : Type w} [L.Structure N] {M : SecondOrder.Model N}

/-- Realization of a translated bounded formula in `N ⊕ CodedSet M` agrees with second-order
realization in `M`. -/
@[simp]
theorem BoundedFormula.realize_toOneSorted_sum {α : Type u'} {β : Type v'} {n s : ℕ}
    {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (φ : BoundedFormula L α β n s) :
    φ.toOneSorted.Realize (Sum.elim (Sum.inl ∘ v) (Sum.inr ∘ V))
      (Fin.append (Sum.inl ∘ xs) (Sum.inr ∘ Xs)) ↔ φ.Realize M v xs V Xs := by
  refine realize_toOneSortedAux Sum.inl Sum.inr Sum.inl_injective ?_ ?_
    (OneSorted.funMap_sum_inl M) (OneSorted.relMap_sum_inl M)
    (OneSorted.isMem_sum_inl_inr_iff M) Sum.inl Sum.inr (Fin.castAdd s) (Fin.natAdd n)
    _ _ v xs V Xs ?_ ?_ ?_ ?_ φ
  · intro a; cases a <;> simp
  · intro a; cases a <;> simp
  · funext a; rfl
  · funext b; rfl
  · funext i; simp [Fin.append_left]
  · funext i; simp [Fin.append_right]

/-- Satisfaction of a translated sentence in `N ⊕ CodedSet M` agrees with satisfaction in `M`. -/
@[simp]
theorem Sentence.realize_toOneSorted_sum (φ : Sentence L) :
    FirstOrder.Language.Sentence.Realize (N ⊕ CodedSet M) φ.toOneSorted ↔
      Sentence.Realize M φ := by
  rw [Sentence.realize_def, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize,
    Subsingleton.elim (default : Fin 0 → N ⊕ CodedSet M) Fin.elim0,
    Subsingleton.elim (default : Empty → N ⊕ CodedSet M) Empty.elim]
  refine realize_toOneSortedAux Sum.inl Sum.inr Sum.inl_injective ?_ ?_
    (OneSorted.funMap_sum_inl M) (OneSorted.relMap_sum_inl M)
    (OneSorted.isMem_sum_inl_inr_iff M) id id Fin.elim0 Fin.elim0
    Empty.elim Fin.elim0 Empty.elim Fin.elim0 Empty.elim Fin.elim0
    ?_ ?_ ?_ ?_ φ
  · intro a; cases a <;> simp
  · intro a; cases a <;> simp
  · funext a; exact Empty.elim a
  · funext b; exact Empty.elim b
  · funext i; exact Fin.elim0 i
  · funext i; exact Fin.elim0 i

/-- `N ⊕ CodedSet M` satisfies `T.toOneSorted` iff `M` satisfies `T`. -/
@[simp]
theorem Theory.model_toOneSorted_sum_iff (T : Theory L) :
    FirstOrder.Language.Theory.Model (N ⊕ CodedSet M) T.toOneSorted ↔
      TauCeti.SecondOrder.Theory.Model M T := by
  rw [Theory.toOneSorted, FirstOrder.Language.Theory.model_union_iff,
    TauCeti.SecondOrder.Theory.model_iff]
  constructor
  · rintro ⟨_, hT⟩ φ hφ
    exact (Sentence.realize_toOneSorted_sum φ).mp
      (hT.realize_of_mem φ.toOneSorted ⟨φ, hφ, rfl⟩)
  · intro hT
    refine ⟨OneSorted.model_sortTheory_sum M, ⟨?_⟩⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact (Sentence.realize_toOneSorted_sum φ).mpr (hT φ hφ)

end ForwardSatisfaction

namespace OneSorted

section Extraction

variable (L : FirstOrder.Language.{u, v}) (A : Type w) [(language L).Structure A]

/-- The subset of the number sort of `A` consisting of all elements related to `a` by `IsMem`. -/
def setOfElem (a : A) : Set {x : A // IsNum L A x} :=
  {x | IsMem L A x.val a}

@[simp]
theorem mem_setOfElem_iff {a : A} {x : {x : A // IsNum L A x}} :
    x ∈ setOfElem L A a ↔ IsMem L A x.val a :=
  (Iff.rfl)

variable [FirstOrder.Language.Theory.Model A (sortTheory L)]

/-- The `L`-structure on the number sort `{a : A // IsNum L A a}` extracted from a model `A` of
`OneSorted.sortTheory L`. -/
scoped instance extractStructure : L.Structure {a : A // IsNum L A a} where
  funMap f xs :=
    ⟨Structure.funMap (L := language L) f (Subtype.val ∘ xs),
      (model_sortTheory_iff.mp inferInstance).2.2.2.2 f (Subtype.val ∘ xs)
        (fun i => (xs i).property)⟩
  RelMap R xs := Structure.RelMap (L := language L) (Sum.inl R) (Subtype.val ∘ xs)

@[simp]
theorem coe_funMap_extract {l : ℕ} (f : L.Functions l)
    (xs : Fin l → {a : A // IsNum L A a}) :
    (Structure.funMap (L := L) f xs).val =
      Structure.funMap (L := language L) f (Subtype.val ∘ xs) :=
  (rfl)

@[simp]
theorem relMap_extract {l : ℕ} (R : L.Relations l)
    (xs : Fin l → {a : A // IsNum L A a}) :
    Structure.RelMap (L := L) R xs ↔
      Structure.RelMap (L := language L) (Sum.inl R) (Subtype.val ∘ xs) :=
  (Iff.rfl)

/-- The extensional second-order model extracted from a model `A` of `OneSorted.sortTheory L`. -/
def extractModel : Model {a : A // IsNum L A a} where
  sets := setOfElem L A '' {a : A | IsSet L A a}
  nonempty_carrier :=
    let ⟨a, ha⟩ := (model_sortTheory_iff.mp inferInstance).2.1
    ⟨⟨a, ha⟩⟩
  nonempty_sets :=
    let ⟨a, ha⟩ := (model_sortTheory_iff.mp inferInstance).2.2.1
    ⟨setOfElem L A a, ⟨a, ha, rfl⟩⟩

/-- Canonical equivalence between the coded sets of `extractModel L A` and the set sort of `A`. -/
noncomputable def codedSetEquivSetSort :
    CodedSet (extractModel L A) ≃ {a : A // IsSet L A a} :=
  Equiv.symm <|
    Equiv.ofBijective
      (fun a : {a : A // IsSet L A a} => (⟨setOfElem L A a.val, ⟨a.val, a.property, rfl⟩⟩ :
        CodedSet (extractModel L A)))
      ⟨by
        intro a b hab
        apply Subtype.ext
        refine (model_sortTheory_iff.mp inferInstance).2.2.2.1 a.val b.val a.property b.property ?_
        intro x hx
        have h := congrArg
          (fun X : CodedSet (extractModel L A) => (⟨x, hx⟩ : {y : A // IsNum L A y}) ∈ X) hab
        simpa only [← CodedSet.mem_carrier, mem_setOfElem_iff] using iff_of_eq h,
       by
        rintro ⟨_, ⟨a, ha, rfl⟩⟩
        exact ⟨⟨a, ha⟩, rfl⟩⟩

@[simp]
theorem codedSetEquivSetSort_symm_apply (a : {a : A // IsSet L A a}) :
    ((codedSetEquivSetSort L A).symm a : Set {x : A // IsNum L A x}) = setOfElem L A a.val :=
  (rfl)

@[simp]
theorem isMem_codedSetEquivSetSort_iff (x : {a : A // IsNum L A a})
    (X : CodedSet (extractModel L A)) :
    IsMem L A x.val (codedSetEquivSetSort L A X).val ↔ x ∈ X := by
  rw [← mem_setOfElem_iff, ← codedSetEquivSetSort_symm_apply, SetLike.mem_coe,
    (codedSetEquivSetSort L A).symm_apply_apply]

/-- Canonical bijection between the disjoint union of the extracted number and set sorts and the
underlying domain `A`. -/
noncomputable def sumEquiv :
    ({a : A // IsNum L A a} ⊕ CodedSet (extractModel L A)) ≃ A := by
  classical
  let e : ({a : A // IsNum L A a} ⊕ {a : A // IsSet L A a}) ≃ A :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun a =>
        if ha : IsNum L A a then
          Sum.inl ⟨a, ha⟩
        else
          Sum.inr ⟨a, by
            have hpart := (model_sortTheory_iff (L := L).mp inferInstance).1 a
            tauto⟩
      left_inv := by
        rintro (⟨a, ha⟩ | ⟨a, ha⟩)
        · simp [ha]
        · have hna : ¬ IsNum L A a := by
            have hpart := (model_sortTheory_iff (L := L).mp inferInstance).1 a
            tauto
          simp [hna]
      right_inv := fun a => by
        by_cases ha : IsNum L A a <;> simp [ha] }
  exact (Equiv.sumCongr (.refl _) (codedSetEquivSetSort L A)).trans e

end Extraction

end OneSorted

section BackwardSatisfaction

open scoped OneSorted

variable {L : FirstOrder.Language.{u, v}} {A : Type w}
  [(OneSorted.language L).Structure A] [FirstOrder.Language.Theory.Model A (OneSorted.sortTheory L)]

omit [FirstOrder.Language.Theory.Model A (OneSorted.sortTheory L)] in
private theorem isNum_range_subtype :
    ∀ a : A, OneSorted.IsNum L A a ↔ ∃ x : {b : A // OneSorted.IsNum L A b}, x.val = a :=
  fun a => ⟨fun ha => ⟨⟨a, ha⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.property⟩

private theorem isSet_range_codedSetEquiv :
    ∀ a : A, OneSorted.IsSet L A a ↔
      ∃ X : CodedSet (OneSorted.extractModel L A),
        (OneSorted.codedSetEquivSetSort L A X).val = a := by
  intro a
  constructor
  · intro ha
    refine ⟨(OneSorted.codedSetEquivSetSort L A).symm ⟨a, ha⟩, ?_⟩
    simp
  · rintro ⟨X, rfl⟩
    exact (OneSorted.codedSetEquivSetSort L A X).property

/-- Realization of a translated bounded formula in `A ⊨ OneSorted.sortTheory L` agrees with
second-order realization in the extracted model `OneSorted.extractModel L A`. -/
@[simp]
theorem BoundedFormula.realize_toOneSorted_extract {α : Type u'} {β : Type v'} {n s : ℕ}
    {v : α → {a : A // OneSorted.IsNum L A a}} {xs : Fin n → {a : A // OneSorted.IsNum L A a}}
    {V : β → CodedSet (OneSorted.extractModel L A)}
    {Xs : Fin s → CodedSet (OneSorted.extractModel L A)}
    (φ : BoundedFormula L α β n s) :
    φ.toOneSorted.Realize
      (Sum.elim (Subtype.val ∘ v) (fun b => (OneSorted.codedSetEquivSetSort L A (V b)).val))
      (Fin.append (Subtype.val ∘ xs) (fun i => (OneSorted.codedSetEquivSetSort L A (Xs i)).val)) ↔
      φ.Realize (OneSorted.extractModel L A) v xs V Xs := by
  refine realize_toOneSortedAux Subtype.val
    (fun X => (OneSorted.codedSetEquivSetSort L A X).val) Subtype.val_injective
    isNum_range_subtype isSet_range_codedSetEquiv
    (fun f xs => (OneSorted.coe_funMap_extract L A f xs).symm)
    (fun R xs => (OneSorted.relMap_extract L A R xs).symm)
    (OneSorted.isMem_codedSetEquivSetSort_iff L A)
    Sum.inl Sum.inr (Fin.castAdd s) (Fin.natAdd n) _ _ v xs V Xs ?_ ?_ ?_ ?_ φ
  · funext a; rfl
  · funext b; rfl
  · funext i; simp [Fin.append_left]
  · funext i; simp [Fin.append_right]

/-- Satisfaction of a translated sentence in `A ⊨ OneSorted.sortTheory L` agrees with satisfaction
in the extracted model `OneSorted.extractModel L A`. -/
@[simp]
theorem Sentence.realize_toOneSorted_extract (φ : Sentence L) :
    FirstOrder.Language.Sentence.Realize A φ.toOneSorted ↔
      Sentence.Realize (OneSorted.extractModel L A) φ := by
  rw [Sentence.realize_def, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize, Subsingleton.elim (default : Fin 0 → A) Fin.elim0,
    Subsingleton.elim (default : Empty → A) Empty.elim]
  refine realize_toOneSortedAux Subtype.val
    (fun X => (OneSorted.codedSetEquivSetSort L A X).val) Subtype.val_injective
    isNum_range_subtype isSet_range_codedSetEquiv
    (fun f xs => (OneSorted.coe_funMap_extract L A f xs).symm)
    (fun R xs => (OneSorted.relMap_extract L A R xs).symm)
    (OneSorted.isMem_codedSetEquivSetSort_iff L A)
    id id Fin.elim0 Fin.elim0 Empty.elim Fin.elim0 Empty.elim Fin.elim0 Empty.elim Fin.elim0
    ?_ ?_ ?_ ?_ φ
  · funext a; exact Empty.elim a
  · funext b; exact Empty.elim b
  · funext i; exact Fin.elim0 i
  · funext i; exact Fin.elim0 i

/-- A model `A` of `OneSorted.sortTheory L` satisfies `T.toOneSorted` iff the extracted model
`OneSorted.extractModel L A` satisfies `T`. -/
@[simp]
theorem Theory.model_toOneSorted_extract_iff (T : Theory L) :
    FirstOrder.Language.Theory.Model A T.toOneSorted ↔
      TauCeti.SecondOrder.Theory.Model (OneSorted.extractModel L A) T := by
  rw [Theory.toOneSorted, FirstOrder.Language.Theory.model_union_iff,
    TauCeti.SecondOrder.Theory.model_iff]
  constructor
  · rintro ⟨_, hT⟩ φ hφ
    exact (Sentence.realize_toOneSorted_extract φ).mp
      (hT.realize_of_mem φ.toOneSorted ⟨φ, hφ, rfl⟩)
  · intro hT
    refine ⟨inferInstance, ⟨?_⟩⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact (Sentence.realize_toOneSorted_extract φ).mpr (hT φ hφ)

end BackwardSatisfaction

section ModelTheory

open scoped Cardinal FirstOrder TauCeti.SecondOrder

/-- An elementary embedding between extensional second-order `L`-models consists of maps on
number and set elements preserving and reflecting all bare second-order bounded formulas. -/
@[ext]
structure ElementaryEmbedding (L : FirstOrder.Language.{u, v})
    {N₁ : Type w₁} {N₂ : Type w₂} [L.Structure N₁] [L.Structure N₂]
    (M₁ : Model N₁) (M₂ : Model N₂) where
  /-- The map on first-order (number) elements. -/
  toFunN : N₁ → N₂
  /-- The map on second-order (coded set) elements. -/
  toFunS : CodedSet M₁ → CodedSet M₂
  /-- Preservation and reflection of all bare second-order bounded formulas. -/
  map_bareFormula' : ∀ {n s : ℕ} (φ : BareFormula L n s) (xs : Fin n → N₁)
      (Xs : Fin s → CodedSet M₁),
    φ.Realize M₂ (toFunN ∘ xs) (toFunS ∘ Xs) ↔ φ.Realize M₁ xs Xs

namespace ElementaryEmbedding

variable {L : FirstOrder.Language.{u, v}}
  {N₁ : Type w₁} {N₂ : Type w₂} [L.Structure N₁] [L.Structure N₂]
  {M₁ : Model N₁} {M₂ : Model N₂}

/-- An elementary embedding preserves and reflects every bare bounded formula. -/
theorem map_bareFormula (e : ElementaryEmbedding L M₁ M₂) {n s : ℕ} (φ : BareFormula L n s)
    (xs : Fin n → N₁) (Xs : Fin s → CodedSet M₁) :
    φ.Realize M₂ (e.toFunN ∘ xs) (e.toFunS ∘ Xs) ↔ φ.Realize M₁ xs Xs :=
  e.map_bareFormula' φ xs Xs

/-- An elementary embedding preserves and reflects every sentence. -/
theorem map_sentence (e : ElementaryEmbedding L M₁ M₂) (φ : Sentence L) :
    M₂ ⊨ φ ↔ M₁ ⊨ φ := by
  simpa only [Sentence.realize_def, BareFormula.Realize,
    Subsingleton.elim (e.toFunN ∘ Fin.elim0) Fin.elim0,
    Subsingleton.elim (e.toFunS ∘ Fin.elim0) Fin.elim0] using
    e.map_bareFormula φ Fin.elim0 Fin.elim0

/-- An elementary embedding preserves and reflects satisfaction of every second-order theory. -/
theorem theory_model_iff (e : ElementaryEmbedding L M₁ M₂) (T : Theory L) :
    M₂ ⊨ T ↔ M₁ ⊨ T := by
  simp [Theory.model_iff, e.map_sentence]

/-- An elementary embedding preserves and reflects membership in coded sets. -/
theorem map_mem (e : ElementaryEmbedding L M₁ M₂) (x : N₁) (X : CodedSet M₁) :
    e.toFunN x ∈ e.toFunS X ↔ x ∈ X := by
  simpa [BareFormula.Realize] using
    e.map_bareFormula (BoundedFormula.mem (&0) (.inr 0) : BareFormula L 1 1) ![x] ![X]

/-- The first-order component of an elementary embedding is injective. -/
theorem toFunN_injective (e : ElementaryEmbedding L M₁ M₂) : Function.Injective e.toFunN := by
  intro x y hxy
  have h := e.map_bareFormula ((&0 =' &1 : BareFormula L 2 0)) ![x, y] Fin.elim0
  have h' : e.toFunN x = e.toFunN y ↔ x = y := by
    simpa [BareFormula.Realize] using h
  exact h'.mp hxy

/-- The second-order component of an elementary embedding is injective. -/
theorem toFunS_injective (e : ElementaryEmbedding L M₁ M₂) : Function.Injective e.toFunS := by
  intro X Y hXY
  refine CodedSet.ext fun x => ?_
  rw [← e.map_mem x X, ← e.map_mem x Y, hXY]

/-- The identity elementary embedding on a second-order model. -/
def refl (M : Model N₁) : ElementaryEmbedding L M M where
  toFunN := id
  toFunS := id
  map_bareFormula' _ _ _ := Iff.rfl

/-- Composition of elementary embeddings between second-order models. -/
def comp {N₃ : Type*} [L.Structure N₃] {M₃ : Model N₃}
    (e₂ : ElementaryEmbedding L M₂ M₃) (e₁ : ElementaryEmbedding L M₁ M₂) :
    ElementaryEmbedding L M₁ M₃ where
  toFunN := e₂.toFunN ∘ e₁.toFunN
  toFunS := e₂.toFunS ∘ e₁.toFunS
  map_bareFormula' φ xs Xs := by
    simpa only [Function.comp_assoc] using
      (e₂.map_bareFormula φ (e₁.toFunN ∘ xs) (e₁.toFunS ∘ Xs)).trans
        (e₁.map_bareFormula φ xs Xs)

end ElementaryEmbedding

section ExtractHelper

open scoped OneSorted

private theorem extract_of_elementaryEmbedding {L : FirstOrder.Language.{u, v}}
    {N : Type w₁} [L.Structure N] (M : Model N)
    {A : Type w₂} [(OneSorted.language L).Structure A]
    (f : A ↪ₑ[OneSorted.language L] (N ⊕ CodedSet M)) :
    letI : FirstOrder.Language.Theory.Model A (OneSorted.sortTheory L) :=
      (f.theory_model_iff (OneSorted.sortTheory L)).mpr (OneSorted.model_sortTheory_sum M)
    ∃ _ : ElementaryEmbedding L (OneSorted.extractModel L A) M,
      #({a : A // OneSorted.IsNum L A a} ⊕ CodedSet (OneSorted.extractModel L A)) = #A := by
  let : FirstOrder.Language.Theory.Model A (OneSorted.sortTheory L) :=
    (f.theory_model_iff (OneSorted.sortTheory L)).mpr (OneSorted.model_sortTheory_sum M)
  have hcomp (a : A) : f ∘ ![a] = ![f a] := funext fun i => by rw [Fin.eq_zero i]; rfl
  have hnum (a : A) : OneSorted.IsNum L A a ↔ (f a).isLeft := by
    rw [OneSorted.isNum_def, ← f.map_rel (OneSorted.numRel L) ![a], hcomp]
    exact OneSorted.isNum_sum_iff M (f a)
  have hset (a : A) : OneSorted.IsSet L A a ↔ (f a).isRight := by
    rw [OneSorted.isSet_def, ← f.map_rel (OneSorted.setRel L) ![a], hcomp]
    exact OneSorted.isSet_sum_iff M (f a)
  let toFunN : {a : A // OneSorted.IsNum L A a} → N := fun x =>
    (f x.val).getLeft ((hnum x.val).mp x.property)
  let toFunS : CodedSet (OneSorted.extractModel L A) → CodedSet M := fun X =>
    let a := OneSorted.codedSetEquivSetSort L A X
    (f a.val).getRight ((hset a.val).mp a.property)
  refine ⟨⟨toFunN, toFunS, fun {n s} φ xs Xs => ?_⟩,
    Cardinal.mk_congr (OneSorted.sumEquiv L A)⟩
  have h1 := BoundedFormula.realize_toOneSorted_sum (M := M)
    (v := Empty.elim) (V := Empty.elim) (xs := toFunN ∘ xs) (Xs := toFunS ∘ Xs) φ
  have h2 := BoundedFormula.realize_toOneSorted_extract (A := A)
    (v := Empty.elim) (V := Empty.elim) (xs := xs) (Xs := Xs) φ
  have hmap := f.map_boundedFormula φ.toOneSorted
    (Sum.elim ((Subtype.val : {a : A // OneSorted.IsNum L A a} → A) ∘ Empty.elim)
      (fun b => (OneSorted.codedSetEquivSetSort L A (Empty.elim b)).val))
    (Fin.append (Subtype.val ∘ xs) (fun i => (OneSorted.codedSetEquivSetSort L A (Xs i)).val))
  have hv : f ∘ Sum.elim (Subtype.val ∘ (Empty.elim : Empty → {a : A // OneSorted.IsNum L A a}))
      (fun b => (OneSorted.codedSetEquivSetSort L A (Empty.elim b)).val) =
      Sum.elim (Sum.inl ∘ Empty.elim) (Sum.inr ∘ Empty.elim) :=
    funext fun x => x.elim Empty.elim Empty.elim
  have hxs : f ∘ Fin.append (Subtype.val ∘ xs)
      (fun i => (OneSorted.codedSetEquivSetSort L A (Xs i)).val) =
      Fin.append (Sum.inl ∘ (toFunN ∘ xs)) (Sum.inr ∘ (toFunS ∘ Xs)) := by
    rw [Fin.comp_append]
    congr 1 <;> funext i
    · exact (Sum.inl_getLeft _ _).symm
    · exact (Sum.inr_getRight _ _).symm
  rw [hv, hxs] at hmap
  exact h1.symm.trans (hmap.trans h2)

end ExtractHelper

/-- A second-order theory `T` is satisfiable iff its one-sorted translation `T.toOneSorted` is
satisfiable. -/
theorem Theory.isSatisfiable_toOneSorted_iff {L : FirstOrder.Language.{u, v}} (T : Theory L) :
    T.toOneSorted.IsSatisfiable ↔ T.IsSatisfiable := by
  open scoped OneSorted in
  rw [Theory.isSatisfiable_def]
  constructor
  · rintro ⟨A⟩
    have : FirstOrder.Language.Theory.Model A (OneSorted.sortTheory L) :=
      A.is_model.mono Set.subset_union_left
    exact ⟨{a : A // OneSorted.IsNum L A a}, inferInstance, OneSorted.extractModel L A,
      (Theory.model_toOneSorted_extract_iff T).mp A.is_model⟩
  · rintro ⟨N, inst, M, hM⟩
    have : Nonempty (N ⊕ CodedSet M) := ⟨Sum.inl (Classical.choice M.nonempty_carrier)⟩
    have : FirstOrder.Language.Theory.Model (N ⊕ CodedSet M) T.toOneSorted :=
      (Theory.model_toOneSorted_sum_iff T).mpr hM
    exact FirstOrder.Language.Theory.Model.isSatisfiable (N ⊕ CodedSet M)

/-- Any extensional model `M ⊨ T` in an arbitrary universe `w` witnesses `T.IsSatisfiable` in the
minimal universe `max u v` (via downward Löwenheim–Skolem on the one-sorted translation). -/
theorem Theory.Model.isSatisfiable {L : FirstOrder.Language.{u, v}} {N : Type w} [L.Structure N]
    {M : SecondOrder.Model N} {T : Theory L} (hM : M ⊨ T) : T.IsSatisfiable := by
  open scoped OneSorted in
  have : Nonempty (N ⊕ CodedSet M) := ⟨Sum.inl (Classical.choice M.nonempty_carrier)⟩
  have : FirstOrder.Language.Theory.Model (N ⊕ CodedSet M) T.toOneSorted :=
    (Theory.model_toOneSorted_sum_iff T).mpr hM
  exact (Theory.isSatisfiable_toOneSorted_iff T).mp
    (FirstOrder.Language.Theory.Model.isSatisfiable (N ⊕ CodedSet M))

/-- Semantic entailment `T.Entails φ` transfers to any model `M ⊨ T` in an arbitrary universe
`w`. -/
theorem Theory.Entails.realize {L : FirstOrder.Language.{u, v}} {N : Type w} [L.Structure N]
    {M : SecondOrder.Model N} {T : Theory L} {φ : Sentence L} (h : T.Entails φ) (hM : M ⊨ T) :
    M ⊨ φ := by
  by_contra hneg
  have hsat : (insert (∼φ) T).IsSatisfiable :=
    ((Theory.model_insert_iff M (∼φ) T).mpr ⟨Sentence.realize_not.mpr hneg, hM⟩).isSatisfiable
  exact (Theory.entails_iff_not_isSatisfiable T φ).mp h hsat

/-- A second-order theory `T` is finitely satisfiable if every finite subset of `T` has an
extensional model. -/
def Theory.IsFinitelySatisfiable {L : FirstOrder.Language.{u, v}} (T : Theory L) : Prop :=
  ∀ T₀ : Finset (Sentence L), (T₀ : Theory L) ⊆ T → Theory.IsSatisfiable (T₀ : Theory L)

theorem Theory.isFinitelySatisfiable_def {L : FirstOrder.Language.{u, v}} {T : Theory L} :
    T.IsFinitelySatisfiable ↔
      ∀ T₀ : Finset (Sentence L), (T₀ : Theory L) ⊆ T → Theory.IsSatisfiable (T₀ : Theory L) :=
  (Iff.rfl)

/-- **Compactness theorem for monadic second-order logic with extensional semantics**: a theory
is satisfiable if and only if every finite subtheory is satisfiable. -/
theorem Theory.isSatisfiable_iff_isFinitelySatisfiable {L : FirstOrder.Language.{u, v}}
    (T : Theory L) : T.IsSatisfiable ↔ T.IsFinitelySatisfiable := by
  classical
  constructor
  · intro h T₀ hT₀
    exact h.mono hT₀
  · intro hfin
    rw [← Theory.isSatisfiable_toOneSorted_iff,
      FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro S₀ hS₀
    -- Collect the finitely many second-order sentences whose translations lie in `S₀`.
    let T₀ : Finset (Sentence L) :=
      S₀.biUnion fun ψ =>
        if h : ∃ φ ∈ T, φ.toOneSorted = ψ then {Classical.choose h} else ∅
    have hT₀_sub : (T₀ : Theory L) ⊆ T := by
      intro φ hφ
      simp only [T₀, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at hφ
      obtain ⟨ψ, _, hψ⟩ := hφ
      split_ifs at hψ with hex
      · rw [Finset.mem_singleton.mp hψ]
        exact (Classical.choose_spec hex).1
      · simp at hψ
    have hS₀_sub : (S₀ : (OneSorted.language L).Theory) ⊆ Theory.toOneSorted (T₀ : Theory L) := by
      intro ψ hψ
      rcases hS₀ hψ with hsort | ⟨φ, hφ, rfl⟩
      · exact Or.inl hsort
      · refine Or.inr ?_
        have hex : ∃ φ' ∈ T, φ'.toOneSorted = φ.toOneSorted := ⟨φ, hφ, rfl⟩
        refine ⟨Classical.choose hex, ?_, (Classical.choose_spec hex).2⟩
        simp only [T₀, Finset.mem_coe, Finset.mem_biUnion]
        exact ⟨φ.toOneSorted, hψ, by simp [hex]⟩
    exact ((Theory.isSatisfiable_toOneSorted_iff (T₀ : Theory L)).mpr
      (hfin T₀ hT₀_sub)).mono hS₀_sub

/-- **Downward Löwenheim–Skolem theorem for extensional second-order models**: for any infinite
cardinal `κ` with `L.card ≤ κ ≤ #(N ⊕ CodedSet M)`, `M` admits an elementary embedding from a model
`M'` in universe `w₂` whose combined carrier `N' ⊕ CodedSet M'` has cardinality `κ`. -/
theorem Model.exists_elementary_card_eq_of_le {L : FirstOrder.Language.{u, v}}
    {N : Type w₁} [L.Structure N] (M : Model N)
    (κ : Cardinal.{w₂}) (hκ : Cardinal.aleph0 ≤ κ)
    (hL : Cardinal.lift.{w₂} L.card ≤ Cardinal.lift.{max u v} κ)
    (hM : Cardinal.lift.{w₁} κ ≤ Cardinal.lift.{w₂} #(N ⊕ CodedSet M)) :
    ∃ (N' : Type w₂) (_ : L.Structure N') (M' : Model N'),
      Nonempty (ElementaryEmbedding L M' M) ∧ #(N' ⊕ CodedSet M') = κ := by
  open scoped OneSorted in
  obtain ⟨A, ⟨f⟩, hA⟩ :=
    FirstOrder.Language.exists_elementaryEmbedding_card_eq_of_le (OneSorted.language L)
      (N ⊕ CodedSet M) κ hκ (OneSorted.card_language_le_of_aleph0_le hκ hL) hM
  let : FirstOrder.Language.Theory.Model A (OneSorted.sortTheory L) :=
    (f.theory_model_iff (OneSorted.sortTheory L)).mpr (OneSorted.model_sortTheory_sum M)
  obtain ⟨e, hcard⟩ := extract_of_elementaryEmbedding M f
  exact ⟨{a : A // OneSorted.IsNum L A a}, inferInstance, OneSorted.extractModel L A,
    ⟨e⟩, hcard.trans hA⟩

/-- **Countable downward Löwenheim–Skolem theorem** for extensional second-order models over a
countable language (including `L2`): every model `M` admits an elementary embedding from a model
`M'` on a countable carrier `N' : Type` with countably many coded sets. -/
theorem Model.exists_countable_elementary {L : FirstOrder.Language.{u, v}} [Countable L.Symbols]
    {N : Type w} [L.Structure N] (M : Model N) :
    ∃ (N' : Type) (_ : L.Structure N') (M' : Model N'),
      Countable N' ∧ Countable (CodedSet M') ∧ Nonempty (ElementaryEmbedding L M' M) := by
  classical
  by_cases hfin : Finite (N ⊕ CodedSet M)
  · open scoped OneSorted in
    have : Countable (N ⊕ CodedSet M) := Finite.to_countable
    have : Small.{0} (N ⊕ CodedSet M) := Countable.toSmall _
    let e := equivShrink.{0} (N ⊕ CodedSet M)
    let A := e.bundledInduced (OneSorted.language L)
    let f : A ↪ₑ[OneSorted.language L] (N ⊕ CodedSet M) :=
      (e.bundledInducedEquiv (OneSorted.language L)).symm.toElementaryEmbedding
    let : FirstOrder.Language.Theory.Model A (OneSorted.sortTheory L) :=
      (f.theory_model_iff (OneSorted.sortTheory L)).mpr (OneSorted.model_sortTheory_sum M)
    obtain ⟨emb, hcard⟩ := extract_of_elementaryEmbedding M f
    have : Finite A := Finite.of_equiv (N ⊕ CodedSet M) e
    let S := {a : A // OneSorted.IsNum L A a} ⊕ CodedSet (OneSorted.extractModel L A)
    have : Countable S := Cardinal.mk_le_aleph0_iff.mp
      (hcard.le.trans (Cardinal.mk_le_aleph0_iff.mpr Finite.to_countable))
    exact ⟨{a : A // OneSorted.IsNum L A a}, inferInstance, OneSorted.extractModel L A,
      (Sum.inl_injective : Function.Injective
        (Sum.inl : {a : A // OneSorted.IsNum L A a} → S)).countable,
      (Sum.inr_injective : Function.Injective
        (Sum.inr : CodedSet (OneSorted.extractModel L A) → S)).countable,
      ⟨emb⟩⟩
  · have : Infinite (N ⊕ CodedSet M) := not_finite_iff_infinite.mp hfin
    have hL : Cardinal.lift.{0} L.card ≤
        Cardinal.lift.{max u v} (Cardinal.aleph0 : Cardinal.{0}) := by
      rw [FirstOrder.Language.card, Cardinal.lift_aleph0, Cardinal.lift_id'.{0, max u v}]
      exact Cardinal.mk_le_aleph0_iff.mpr inferInstance
    have hM : Cardinal.lift.{w} (ℵ₀ : Cardinal.{0}) ≤ Cardinal.lift.{0} #(N ⊕ CodedSet M) := by
      simpa using Cardinal.aleph0_le_mk (N ⊕ CodedSet M)
    obtain ⟨N', inst, M', ⟨e⟩, hcard⟩ :=
      M.exists_elementary_card_eq_of_le (ℵ₀ : Cardinal.{0}) le_rfl hL hM
    have : Countable (N' ⊕ CodedSet M') := Cardinal.mk_le_aleph0_iff.mp hcard.le
    exact ⟨N', inst, M',
      (Sum.inl_injective : Function.Injective (Sum.inl : N' → N' ⊕ CodedSet M')).countable,
      (Sum.inr_injective : Function.Injective (Sum.inr : CodedSet M' → N' ⊕ CodedSet M')).countable,
      ⟨e⟩⟩

end ModelTheory

end TauCeti.SecondOrder
