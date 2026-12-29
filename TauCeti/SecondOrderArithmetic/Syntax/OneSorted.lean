/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Syntax.Semantics
public import TauCeti.ModelTheory.Satisfiability
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Set.Finite.Range
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.ModelTheory.Semantics

/-!
# A one-sorted presentation of monadic second-order logic

A Henkin model has two domains, numbers and coded sets of numbers. In a single first-order
domain we mark the two sorts by unary predicates and interpret membership by a binary relation.
The original functions need only preserve the number sort. Their values on mixed tuples do
not enter the interpretation of a second-order formula.

* `BoundedFormula.toFirstOrder` interleaves the two stacks of bound variables. The realization
  theorem for `Presentation` works with arbitrary assignments respecting both sorts.
* `Theory.toFirstOrder` adds sort, closure and extensionality axioms to translated sentences.
  The disjoint sum gives a presentation of every Henkin model. Conversely, a model of the
  axioms presents a Henkin model on the number sort, with sets given by membership fibers.
* This transfers Mathlib's first-order compactness and downward Löwenheim–Skolem theorems to
  Henkin semantics. In particular semantic entailment applies to models in every universe.

The countable-model theorem applies to any countable signature, including the finite language
of arithmetic. Use `open scoped TauCeti.SecondOrder.Model` for the disjoint sum instance.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., §§I.2.2–I.2.3
  (structures and satisfaction for second-order arithmetic).
* `Mathlib.ModelTheory.Satisfiability`, for the first-order theorems.
-/

public section

universe u v w w' a b c

namespace FirstOrder.Language

variable (L : FirstOrder.Language.{u, v})

/-- Relation symbols for the one-sorted presentation of monadic second-order logic over `L`. -/
inductive OneSortedRel : ℕ → Type v
  /-- A relation of the original language, used on numbers. -/
  | base {n : ℕ} (r : L.Relations n) : OneSortedRel n
  /-- The number sort. -/
  | num : OneSortedRel 1
  /-- The set sort. -/
  | set : OneSortedRel 1
  /-- Membership of a number in a set. -/
  | mem : OneSortedRel 2

/-- The original functions and relations together with two sorts and membership. -/
abbrev oneSorted : FirstOrder.Language.{u, v} where
  Functions := L.Functions
  Relations := L.OneSortedRel

/-- Inclusion of the original signature into the one-sorted language. -/
def toOneSorted : L →ᴸ L.oneSorted where
  onFunction _ f := f
  onRelation _ r := .base r

@[simp] theorem toOneSorted_onFunction (f : L.Functions n) :
    L.toOneSorted.onFunction f = f := (rfl)

@[simp] theorem toOneSorted_onRelation (r : L.Relations n) :
    L.toOneSorted.onRelation r = .base r := (rfl)

instance [Countable L.Symbols] : Countable L.oneSorted.Symbols := by
  let f : L.Symbols ⊕ Fin 3 → L.oneSorted.Symbols
    | .inl (.inl s) => .inl s
    | .inl (.inr ⟨n, r⟩) => .inr ⟨n, .base r⟩
    | .inr i => ![.inr ⟨1, .num⟩, .inr ⟨1, .set⟩, .inr ⟨2, .mem⟩] i
  apply Function.Surjective.countable (f := f)
  rintro (s | ⟨n, r⟩)
  · exact ⟨.inl (.inl s), rfl⟩
  cases r with
  | base r => exact ⟨.inl (.inr ⟨_, r⟩), rfl⟩
  | num => exact ⟨.inr 0, rfl⟩
  | set => exact ⟨.inr 1, rfl⟩
  | mem => exact ⟨.inr 2, rfl⟩

end FirstOrder.Language

open FirstOrder.Language Structure
open scoped FirstOrder

variable {L : FirstOrder.Language.{u, v}} {α : Type a} {β : Type b} {γ : Type c}
  {n s k : ℕ} {N : Type w} [L.Structure N] {M : TauCeti.SecondOrder.Model N}
  {A : Type w'} [L.oneSorted.Structure A]

namespace TauCeti.SecondOrder

/-- Translate a bounded formula into a first-order context. The maps `f`, `g` place free
number and set variables in `γ`, while `i`, `j` locate the two kinds of bound variables among
the `k` binders. Each quantifier appends a variable of the corresponding sort. -/
def BoundedFormula.toFirstOrder (f : α → γ) (g : β → γ) :
    {n s k : ℕ} → (Fin n → Fin k) → (Fin s → Fin k) → BoundedFormula L α β n s →
      L.oneSorted.BoundedFormula γ k
  | _, _, _, _, _, .falsum => ⊥
  | _, _, _, i, _, .equal t u =>
    (L.toOneSorted.onTerm (t.relabel (Sum.map f i))).bdEqual
      (L.toOneSorted.onTerm (u.relabel (Sum.map f i)))
  | _, _, _, i, _, .rel r ts =>
    (L.toOneSorted.onRelation r).boundedFormula fun l =>
      L.toOneSorted.onTerm ((ts l).relabel (Sum.map f i))
  | _, _, _, i, j, .mem t X =>
    Relations.boundedFormula₂ (L := L.oneSorted) .mem
      (L.toOneSorted.onTerm (t.relabel (Sum.map f i))) (.var (Sum.map g j X))
  | _, _, _, i, j, .imp φ ψ => .imp (φ.toFirstOrder f g i j) (ψ.toFirstOrder f g i j)
  | _, _, k, i, j, .allN φ =>
    .all (.imp (Relations.boundedFormula₁ (L := L.oneSorted) .num &(Fin.last k))
      (φ.toFirstOrder f g (Fin.snoc (Fin.castSucc ∘ i) (Fin.last k)) (Fin.castSucc ∘ j)))
  | _, _, k, i, j, .allS φ =>
    .all (.imp (Relations.boundedFormula₁ (L := L.oneSorted) .set &(Fin.last k))
      (φ.toFirstOrder f g (Fin.castSucc ∘ i) (Fin.snoc (Fin.castSucc ∘ j) (Fin.last k))))

namespace BoundedFormula

variable (f : α → γ) (g : β → γ) (i : Fin n → Fin k) (j : Fin s → Fin k)

@[simp] theorem toFirstOrder_falsum :
    toFirstOrder f g i j (.falsum : BoundedFormula L α β n s) = ⊥ := (rfl)

@[simp] theorem toFirstOrder_equal (t u : L.Term (α ⊕ Fin n)) :
    toFirstOrder f g i j (.equal t u) =
      (L.toOneSorted.onTerm (t.relabel (Sum.map f i))).bdEqual
        (L.toOneSorted.onTerm (u.relabel (Sum.map f i))) := (rfl)

@[simp] theorem toFirstOrder_rel {l : ℕ} (r : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    toFirstOrder f g i j (.rel r ts) =
      Relations.boundedFormula (L := L.oneSorted) (.base r) fun l =>
        L.toOneSorted.onTerm ((ts l).relabel (Sum.map f i)) := by
  rw [toFirstOrder, toOneSorted_onRelation]

@[simp] theorem toFirstOrder_mem (t : L.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) :
    toFirstOrder f g i j (.mem t X) =
      Relations.boundedFormula₂ (L := L.oneSorted) .mem
        (L.toOneSorted.onTerm (t.relabel (Sum.map f i))) (.var (Sum.map g j X)) := (rfl)

@[simp] theorem toFirstOrder_imp (φ ψ : BoundedFormula L α β n s) :
    toFirstOrder f g i j (.imp φ ψ) =
      .imp (φ.toFirstOrder f g i j) (ψ.toFirstOrder f g i j) := (rfl)

@[simp] theorem toFirstOrder_allN (φ : BoundedFormula L α β (n + 1) s) :
    toFirstOrder f g i j (.allN φ) =
      .all (.imp (Relations.boundedFormula₁ (L := L.oneSorted) .num &(Fin.last k))
        (φ.toFirstOrder f g (Fin.snoc (Fin.castSucc ∘ i) (Fin.last k)) (Fin.castSucc ∘ j))) := (rfl)

@[simp] theorem toFirstOrder_allS (φ : BoundedFormula L α β n (s + 1)) :
    toFirstOrder f g i j (.allS φ) =
      .all (.imp (Relations.boundedFormula₁ (L := L.oneSorted) .set &(Fin.last k))
        (φ.toFirstOrder f g (Fin.castSucc ∘ i) (Fin.snoc (Fin.castSucc ∘ j) (Fin.last k)))) := (rfl)

@[simp] theorem toFirstOrder_bot :
    toFirstOrder f g i j (⊥ : BoundedFormula L α β n s) = ⊥ := by
  rw [bot_def, toFirstOrder_falsum]

@[simp] theorem toFirstOrder_top :
    toFirstOrder f g i j (⊤ : BoundedFormula L α β n s) = ⊤ := by
  rw [top_def, not_def, toFirstOrder_imp, toFirstOrder_bot]
  rfl

@[simp] theorem toFirstOrder_not (φ : BoundedFormula L α β n s) :
    φ.not.toFirstOrder f g i j = (φ.toFirstOrder f g i j).not := (rfl)

@[simp] theorem toFirstOrder_inf (φ ψ : BoundedFormula L α β n s) :
    (φ ⊓ ψ).toFirstOrder f g i j = φ.toFirstOrder f g i j ⊓ ψ.toFirstOrder f g i j := by
  rw [inf_def, toFirstOrder_not, toFirstOrder_imp, toFirstOrder_not]
  rfl

@[simp] theorem toFirstOrder_sup (φ ψ : BoundedFormula L α β n s) :
    (φ ⊔ ψ).toFirstOrder f g i j = φ.toFirstOrder f g i j ⊔ ψ.toFirstOrder f g i j := by
  rw [sup_def, toFirstOrder_imp, toFirstOrder_not]
  rfl

@[simp] theorem toFirstOrder_iff (φ ψ : BoundedFormula L α β n s) :
    (φ.iff ψ).toFirstOrder f g i j = (φ.toFirstOrder f g i j).iff (ψ.toFirstOrder f g i j) := by
  rw [iff_def, toFirstOrder_inf, toFirstOrder_imp, toFirstOrder_imp]
  rfl

@[simp] theorem toFirstOrder_bdMem (t : L.Term (α ⊕ Fin n)) (X : Fin s) :
    toFirstOrder f g i j (bdMem t X) =
      Relations.boundedFormula₂ (L := L.oneSorted) .mem
        (L.toOneSorted.onTerm (t.relabel (Sum.map f i))) &(j X) := by
  rw [bdMem_def, toFirstOrder_mem]
  rfl

@[simp] theorem toFirstOrder_exN (φ : BoundedFormula L α β (n + 1) s) :
    φ.exN.toFirstOrder f g i j =
      .not (.all (.imp (Relations.boundedFormula₁ (L := L.oneSorted) .num &(Fin.last k))
        (.not (φ.toFirstOrder f g (Fin.snoc (Fin.castSucc ∘ i) (Fin.last k))
          (Fin.castSucc ∘ j))))) := (rfl)

@[simp] theorem toFirstOrder_exS (φ : BoundedFormula L α β n (s + 1)) :
    φ.exS.toFirstOrder f g i j =
      .not (.all (.imp (Relations.boundedFormula₁ (L := L.oneSorted) .set &(Fin.last k))
        (.not (φ.toFirstOrder f g (Fin.castSucc ∘ i)
          (Fin.snoc (Fin.castSucc ∘ j) (Fin.last k)))))) := (rfl)

end BoundedFormula

/-- Relativize each quantifier of a sentence to its sort. -/
def Sentence.toFirstOrder (φ : Sentence L) : L.oneSorted.Sentence :=
  BoundedFormula.toFirstOrder id id id id φ

theorem Sentence.toFirstOrder_def (φ : Sentence L) :
    φ.toFirstOrder = BoundedFormula.toFirstOrder id id id id φ := (rfl)

/-- A presentation identifies the two domains of `M` with the two sorts of `A`, preserving the
original language on numbers and membership between the sorts. -/
@[ext]
structure Presentation (L : FirstOrder.Language.{u, v}) {N : Type w} [L.Structure N]
    (M : Model N) (A : Type w') [L.oneSorted.Structure A] where
  /-- Numbers embed in the reduct to the original language. -/
  num : @Embedding L N A _ (L.toOneSorted.reduct A)
  /-- Set elements represent coded sets faithfully. -/
  sets : CodedSet M ↪ A
  /-- The numbers exhaust the number sort. -/
  isNum_iff (x : A) : RelMap (L := L.oneSorted) .num ![x] ↔ x ∈ Set.range num
  /-- The coded sets exhaust the set sort. -/
  isSet_iff (x : A) : RelMap (L := L.oneSorted) .set ![x] ↔ x ∈ Set.range sets
  /-- Membership is read on the two embeddings. -/
  mem_iff (x : N) (X : CodedSet M) :
    RelMap (L := L.oneSorted) .mem ![num x, sets X] ↔ x ∈ X

namespace Presentation

variable (P : Presentation L M A)

private theorem realize_term (f : α → γ) (i : Fin n → Fin k)
    {v : α → N} {xs : Fin n → N} {u : γ → A} {ys : Fin k → A}
    (hv : u ∘ f = P.num ∘ v) (hx : ys ∘ i = P.num ∘ xs) (t : L.Term (α ⊕ Fin n)) :
    (L.toOneSorted.onTerm (t.relabel (Sum.map f i))).realize (Sum.elim u ys) =
      P.num (t.realize (Sum.elim v xs)) := by
  let := L.toOneSorted.reduct A
  rw [LHom.realize_onTerm, Term.realize_relabel, Sum.elim_comp_map, hv, hx]
  rw [← Sum.comp_elim, HomClass.realize_term]

/-- Truth in a presentation agrees with second-order truth whenever both valuations match
under the free and bound variable maps. No injectivity of the variable maps is required. -/
theorem realize_toFirstOrder (φ : BoundedFormula L α β n s) (f : α → γ) (g : β → γ)
    (i : Fin n → Fin k) (j : Fin s → Fin k) {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} {u : γ → A} {ys : Fin k → A}
    (hv : u ∘ f = P.num ∘ v) (hV : u ∘ g = P.sets ∘ V)
    (hx : ys ∘ i = P.num ∘ xs) (hX : ys ∘ j = P.sets ∘ Xs) :
    (φ.toFirstOrder f g i j).Realize u ys ↔ φ.Realize M v xs V Xs := by
  let := L.toOneSorted.reduct A
  induction φ generalizing k with
  | falsum => simp
  | equal =>
    simp only [BoundedFormula.toFirstOrder, FirstOrder.Language.BoundedFormula.realize_bdEqual,
      P.realize_term f i hv hx, P.num.injective.eq_iff, BoundedFormula.realize_equal]
  | rel r ts =>
    simp only [BoundedFormula.toFirstOrder, FirstOrder.Language.BoundedFormula.realize_rel,
      P.realize_term f i hv hx, BoundedFormula.realize_rel]
    exact P.num.map_rel' r _
  | mem t X =>
    have h : Sum.elim u ys ∘ Sum.map g j = P.sets ∘ Sum.elim V Xs := by
      rw [Sum.elim_comp_map, hV, hX, Sum.comp_elim]
    simp only [BoundedFormula.toFirstOrder, FirstOrder.Language.BoundedFormula.realize_rel₂,
      P.realize_term f i hv hx, Term.realize_var, BoundedFormula.realize_mem]
    have hX' := congrFun h X
    simp only [Function.comp_apply] at hX'
    rw [hX', P.mem_iff]
  | imp _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.toFirstOrder, FirstOrder.Language.BoundedFormula.realize_imp,
      BoundedFormula.realize_imp, ih₁ i j hx hX, ih₂ i j hx hX]
  | allN _ ih =>
    simp only [BoundedFormula.toFirstOrder, FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_imp,
      FirstOrder.Language.BoundedFormula.realize_rel₁,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, P.isNum_iff,
      Set.forall_mem_range, BoundedFormula.realize_allN]
    refine forall_congr' fun x => ih _ _ ?_ ?_
    · rw [Fin.snoc_comp_snoc_castSucc_comp, hx, Fin.comp_snoc]
    · rw [← Function.comp_assoc, Fin.snoc_comp_castSucc, hX]
  | allS _ ih =>
    simp only [BoundedFormula.toFirstOrder, FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_imp,
      FirstOrder.Language.BoundedFormula.realize_rel₁,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, P.isSet_iff,
      Set.forall_mem_range, BoundedFormula.realize_allS]
    refine forall_congr' fun X => ih _ _ ?_ ?_
    · rw [← Function.comp_assoc, Fin.snoc_comp_castSucc, hx]
    · rw [Fin.snoc_comp_snoc_castSucc_comp, hX, Fin.comp_snoc]

include P in
/-- A presentation preserves and reflects satisfaction of sentences. -/
theorem realize_sentence (φ : Sentence L) :
    (Sentence.toFirstOrder φ).Realize A ↔ M ⊨ φ := by
  rw [Sentence.toFirstOrder, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize, Sentence.realize_def]
  exact P.realize_toFirstOrder φ id id id id (Subsingleton.elim ..) (Subsingleton.elim ..)
    (Subsingleton.elim ..) (Subsingleton.elim ..)

end Presentation

end TauCeti.SecondOrder

namespace FirstOrder.Language

variable (L)

/-- The number predicate of the one-sorted language, interpreted in `A`. -/
abbrev IsOneSortedNum (x : A) : Prop := RelMap (L := L.oneSorted) .num ![x]

/-- The set predicate of the one-sorted language, interpreted in `A`. -/
abbrev IsOneSortedSet (x : A) : Prop := RelMap (L := L.oneSorted) .set ![x]

/-- Membership in the one-sorted language, meaningful on number-set pairs. -/
abbrev OneSortedMem (x X : A) : Prop := RelMap (L := L.oneSorted) .mem ![x, X]

/-- The closure axiom for one function symbol, including the nullary case. -/
noncomputable def oneSortedClosureSentence (f : Σ n, L.Functions n) : L.oneSorted.Sentence :=
  ((FirstOrder.Language.BoundedFormula.iInf fun i : Fin f.1 =>
    Relations.boundedFormula₁ (L := L.oneSorted) .num &i).imp
      (Relations.boundedFormula₁ (L := L.oneSorted) .num (.func f.2 fun i => &i))).alls

@[simp] theorem realize_oneSortedClosureSentence (f : Σ n, L.Functions n) :
    (L.oneSortedClosureSentence f).Realize A ↔ ∀ xs : Fin f.1 → A, (∀ i, L.IsOneSortedNum (xs i)) →
      L.IsOneSortedNum (funMap (L := L.oneSorted) f.2 xs) := by
  simp [oneSortedClosureSentence, IsOneSortedNum]

/-- Sets agreeing on every number are equal. -/
def oneSortedExtSentence : L.oneSorted.Sentence :=
  let num := Relations.boundedFormula₁ (L := L.oneSorted) (α := Empty) (n := 3) .num
  let st := Relations.boundedFormula₁ (L := L.oneSorted) (α := Empty) (n := 2) .set
  let mem := Relations.boundedFormula₂ (L := L.oneSorted) (α := Empty) (n := 3) .mem
  .all (.all (.imp (st &0) (.imp (st &1)
    (.imp (.all (.imp (num &2) (.iff (mem &2 &0) (mem &2 &1)))) ((&0).bdEqual &1)))))

@[simp] theorem realize_oneSortedExtSentence :
    L.oneSortedExtSentence.Realize A ↔ ∀ X Y : A, L.IsOneSortedSet X → L.IsOneSortedSet Y →
      (∀ x, L.IsOneSortedNum x → (L.OneSortedMem x X ↔ L.OneSortedMem x Y)) → X = Y := by
  simp [oneSortedExtSentence, Sentence.Realize, Formula.Realize,
    Fin.snoc, IsOneSortedNum, IsOneSortedSet, OneSortedMem]

/-- The two nonempty sorts partition the domain, sets are extensional on numbers, and every
original function (including each constant) sends number tuples to numbers. -/
noncomputable def sortTheory : L.oneSorted.Theory :=
  let num := Relations.boundedFormula₁ (L := L.oneSorted) (α := Empty) (n := 1) .num &0
  let st := Relations.boundedFormula₁ (L := L.oneSorted) (α := Empty) (n := 1) .set &0
  insert (num.iff st.not).all (insert num.ex (insert st.ex
    (insert L.oneSortedExtSentence (Set.range L.oneSortedClosureSentence))))

/-- The sort axioms consist of partition, two nonemptiness axioms, extensionality and
one closure axiom per function symbol. -/
theorem mem_sortTheory_iff (σ : L.oneSorted.Sentence) :
    σ ∈ L.sortTheory ↔
      let num := Relations.boundedFormula₁ (L := L.oneSorted) (α := Empty) (n := 1) .num &0
      let st := Relations.boundedFormula₁ (L := L.oneSorted) (α := Empty) (n := 1) .set &0
      σ = (num.iff st.not).all ∨ σ = num.ex ∨ σ = st.ex ∨
        σ = L.oneSortedExtSentence ∨ ∃ f, L.oneSortedClosureSentence f = σ := by
  simp only [sortTheory, Set.mem_insert_iff, Set.mem_range]

/-- The semantic content of the sort axioms. In particular, no condition is imposed on the
values of functions at tuples containing a set. -/
theorem model_sortTheory_iff :
    A ⊨ L.sortTheory ↔
      (∀ x : A, L.IsOneSortedNum x ↔ ¬ L.IsOneSortedSet x) ∧
      (∃ x : A, L.IsOneSortedNum x) ∧ (∃ X : A, L.IsOneSortedSet X) ∧
      (∀ X Y : A, L.IsOneSortedSet X → L.IsOneSortedSet Y →
        (∀ x, L.IsOneSortedNum x → (L.OneSortedMem x X ↔ L.OneSortedMem x Y)) → X = Y) ∧
      ∀ {n} (f : L.Functions n) (xs : Fin n → A), (∀ i, L.IsOneSortedNum (xs i)) →
        L.IsOneSortedNum (funMap (L := L.oneSorted) f xs) := by
  simp only [sortTheory, FirstOrder.Language.Theory.model_iff, Set.forall_mem_insert,
    Set.forall_mem_range, realize_oneSortedExtSentence, realize_oneSortedClosureSentence,
    Sigma.forall]
  simp [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize, Fin.snoc,
    IsOneSortedNum, IsOneSortedSet]

end FirstOrder.Language

namespace TauCeti.SecondOrder.Model

variable (L) (M)

/-- The disjoint sum of both domains as a first-order structure. A fixed number supplies
irrelevant arguments for original symbols applied to elements of the wrong sort. -/
noncomputable scoped instance oneSortedStructure : L.oneSorted.Structure (N ⊕ CodedSet M) where
  funMap f xs := .inl (funMap (L := L) f (Sum.elim id (fun _ => Classical.choice M.nonempty_carrier)
    ∘ xs))
  RelMap := fun {n} r xs => match n, r, xs with
    | _, .base r, xs => RelMap r (Sum.elim id (fun _ => Classical.choice M.nonempty_carrier) ∘ xs)
    | _, .num, xs => xs 0 ∈ Set.range Sum.inl
    | _, .set, xs => xs 0 ∈ Set.range Sum.inr
    | _, .mem, xs => match xs 0, xs 1 with
      | .inl x, .inr X => x ∈ X
      | _, _ => False

/-- The two inclusions present `M` in its disjoint sum structure. -/
noncomputable def presentation :
    Presentation L M (N ⊕ CodedSet M) :=
  letI := L.toOneSorted.reduct (N ⊕ CodedSet M)
  { num := {
      toEmbedding := Function.Embedding.inl
      map_fun' := by intros; rfl
      map_rel' := by intros; rfl }
    sets := Function.Embedding.inr
    isNum_iff := fun _ => Iff.rfl
    isSet_iff := fun _ => Iff.rfl
    mem_iff := fun _ _ => Iff.rfl }

@[simp] theorem presentation_num (x : N) :
    (M.presentation L).num x = Sum.inl x := (rfl)

@[simp] theorem presentation_sets (X : CodedSet M) :
    (M.presentation L).sets X = Sum.inr X := (rfl)

/-- The canonical presentation satisfies all the sort axioms. -/
theorem model_sortTheory :
    (N ⊕ CodedSet M) ⊨ L.sortTheory := by
  have hN := M.nonempty_carrier
  rw [model_sortTheory_iff]
  refine ⟨?_, ⟨.inl (Classical.choice hN), ?_⟩, ⟨.inr (Classical.arbitrary _), ?_⟩, ?_, ?_⟩
  · rintro (x | X) <;>
      simp [IsOneSortedNum, IsOneSortedSet, (M.presentation L).isNum_iff,
        (M.presentation L).isSet_iff, Set.mem_range]
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩ h
    exact congrArg Sum.inr (CodedSet.ext fun x => h (.inl x) ⟨x, rfl⟩)
  · exact fun _ _ _ => ⟨_, rfl⟩

end TauCeti.SecondOrder.Model

namespace FirstOrder.Language

open TauCeti.SecondOrder

variable (L) (A) [h : A ⊨ L.sortTheory]

/-- The numbers form a substructure of the reduct to `L`. -/
def oneSortedNumbers : @Substructure L A (L.toOneSorted.reduct A) :=
  letI := L.toOneSorted.reduct A
  { carrier := {x | L.IsOneSortedNum x}
    fun_mem := fun f => (L.model_sortTheory_iff.mp h).2.2.2.2 f }

@[simp] theorem mem_oneSortedNumbers (x : A) :
    x ∈ L.oneSortedNumbers A ↔ L.IsOneSortedNum x := (Iff.rfl)

/-- Extract the second-order model whose sets are the membership fibers of the set sort. -/
def oneSortedModel : Model (L.oneSortedNumbers A) where
  sets := Set.range fun X : {X : A // L.IsOneSortedSet X} =>
    {x : L.oneSortedNumbers A | L.OneSortedMem x.val X.val}
  nonempty_carrier := by
    obtain ⟨x, hx⟩ := (L.model_sortTheory_iff.mp h).2.1
    exact ⟨⟨x, hx⟩⟩
  nonempty_sets := by
    obtain ⟨X, hX⟩ := (L.model_sortTheory_iff.mp h).2.2.1
    exact ⟨_, ⟨X, hX⟩, rfl⟩

/-- The internal sets of the extracted model are exactly those cut out by set elements. -/
theorem mem_oneSortedModel_sets_iff (S : Set (L.oneSortedNumbers A)) :
    S ∈ (L.oneSortedModel A).sets ↔
      ∃ X : A, L.IsOneSortedSet X ∧ ∀ x : L.oneSortedNumbers A, x ∈ S ↔ L.OneSortedMem x.val X := by
  simp [oneSortedModel, Set.mem_range, Set.ext_iff, iff_comm]

/-- Extensionality identifies the set sort bijectively with the internal sets. -/
noncomputable def oneSortedSetEquiv :
    {X : A // L.IsOneSortedSet X} ≃ CodedSet (L.oneSortedModel A) :=
  Equiv.ofBijective (fun X => ⟨{x | L.OneSortedMem x.val X.val}, ⟨X, rfl⟩⟩) <| by
    constructor
    · intro X Y e
      refine Subtype.ext ((L.model_sortTheory_iff.mp h).2.2.2.1 _ _ X.property Y.property ?_)
      intro x hx
      exact SetLike.ext_iff.mp e (⟨x, hx⟩ : L.oneSortedNumbers A)
    · rintro ⟨S, X, rfl⟩
      exact ⟨X, rfl⟩

@[simp] theorem mem_oneSortedSetEquiv (X : {X : A // L.IsOneSortedSet X})
    (x : L.oneSortedNumbers A) :
    x ∈ L.oneSortedSetEquiv A X ↔ L.OneSortedMem x.val X.val := (Iff.rfl)

/-- The original structure presents the extracted model, with number embedding given by
subtype inclusion and set embedding inverse to taking membership fibers. -/
noncomputable def oneSortedPresentation : Presentation L (L.oneSortedModel A) A := by
  let := L.toOneSorted.reduct A
  refine {
    num := (L.oneSortedNumbers A).subtype
    sets := (L.oneSortedSetEquiv A).symm.asEmbedding
    isNum_iff := ?_
    isSet_iff := ?_
    mem_iff := ?_ }
  · intro x
    simp
  · intro X
    simp
  · intro x X
    obtain ⟨Y, rfl⟩ := (L.oneSortedSetEquiv A).surjective X
    simp

@[simp] theorem oneSortedPresentation_num (x : L.oneSortedNumbers A) :
    (L.oneSortedPresentation A).num x = x.val := (rfl)

@[simp] theorem oneSortedPresentation_sets (X : CodedSet (L.oneSortedModel A)) :
    (L.oneSortedPresentation A).sets X = ((L.oneSortedSetEquiv A).symm X).val := (rfl)

end FirstOrder.Language

namespace TauCeti.SecondOrder

open scoped Model

namespace Theory

variable {T : Theory L} {φ : Sentence L}

/-- The first-order theory of presentations of models of `T`. -/
noncomputable def toFirstOrder (T : Theory L) : L.oneSorted.Theory :=
  L.sortTheory ∪ Sentence.toFirstOrder '' T

@[simp] theorem toFirstOrder_empty : toFirstOrder (∅ : Theory L) = L.sortTheory := by
  rw [toFirstOrder, Set.image_empty, Set.union_empty]

@[simp] theorem toFirstOrder_singleton (φ : Sentence L) :
    toFirstOrder {φ} = insert φ.toFirstOrder L.sortTheory := by
  rw [toFirstOrder, Set.image_singleton, Set.union_singleton]

@[simp] theorem toFirstOrder_insert (φ : Sentence L) (T : Theory L) :
    toFirstOrder (insert φ T) = insert φ.toFirstOrder T.toFirstOrder := by
  rw [toFirstOrder, Set.image_insert_eq, Set.union_insert, toFirstOrder]

@[simp] theorem toFirstOrder_union (T U : Theory L) :
    toFirstOrder (T ∪ U) = T.toFirstOrder ∪ U.toFirstOrder := by
  rw [toFirstOrder, Set.image_union, Set.union_union_distrib_left, toFirstOrder, toFirstOrder]

@[simp] theorem mem_toFirstOrder {σ : L.oneSorted.Sentence} :
    σ ∈ T.toFirstOrder ↔ σ ∈ L.sortTheory ∨ ∃ φ ∈ T, Sentence.toFirstOrder φ = σ :=
  (Iff.rfl)

/-- The sort axioms are present even when the input theory is empty. -/
theorem sortTheory_subset_toFirstOrder : L.sortTheory ⊆ T.toFirstOrder :=
  fun _ h => mem_toFirstOrder.mpr (.inl h)

/-- Satisfaction of the translation requires the sort axioms and exactly the original
sentences in the presented model. -/
theorem model_toFirstOrder_iff (P : Presentation L M A) :
    A ⊨ T.toFirstOrder ↔ A ⊨ L.sortTheory ∧ M ⊨ T := by
  rw [toFirstOrder, FirstOrder.Language.Theory.model_union_iff, model_iff]
  simp only [FirstOrder.Language.Theory.model_iff, Set.forall_mem_image, P.realize_sentence]

/-- The canonical presentation is a model of the translation exactly when `M` models `T`. -/
@[simp] theorem sum_model_toFirstOrder_iff :
    (N ⊕ CodedSet M) ⊨ T.toFirstOrder ↔ M ⊨ T := by
  rw [model_toFirstOrder_iff (M.presentation L), and_iff_right (M.model_sortTheory L)]

/-- A model of the translated theory yields an extensional model on its number sort. -/
theorem model_of_model_toFirstOrder (h : A ⊨ T.toFirstOrder) :
    letI : A ⊨ L.sortTheory := h.mono sortTheory_subset_toFirstOrder
    L.oneSortedModel A ⊨ T := by
  let : A ⊨ L.sortTheory := h.mono sortTheory_subset_toFirstOrder
  exact ((model_toFirstOrder_iff (L.oneSortedPresentation A)).mp h).2

/-- A second-order model of any size gives a satisfiable first-order theory. -/
theorem Model.isSatisfiable_toFirstOrder (h : M ⊨ T) :
    T.toFirstOrder.IsSatisfiable := by
  have := sum_model_toFirstOrder_iff.mpr h
  exact FirstOrder.Language.Theory.Model.isSatisfiable (N ⊕ CodedSet M)

/-- Satisfiability is preserved and reflected by the one-sorted translation. -/
@[simp] theorem isSatisfiable_toFirstOrder_iff :
    T.toFirstOrder.IsSatisfiable ↔ T.IsSatisfiable := by
  constructor
  · rintro ⟨A⟩
    have h := A.is_model
    let : A ⊨ L.sortTheory := h.mono sortTheory_subset_toFirstOrder
    exact isSatisfiable_def.mpr
      ⟨L.oneSortedNumbers A, inferInstance, L.oneSortedModel A, model_of_model_toFirstOrder h⟩
  · rw [isSatisfiable_def]
    rintro ⟨N, _, M, h⟩
    exact h.isSatisfiable_toFirstOrder

/-- Any Henkin model witnesses satisfiability in the universe of the language. -/
theorem Model.isSatisfiable (h : M ⊨ T) : T.IsSatisfiable :=
  isSatisfiable_toFirstOrder_iff.mp h.isSatisfiable_toFirstOrder

/-- Semantic entailment holds in models in arbitrary universes. -/
theorem Entails.realize (h : T.Entails φ) [hM : M ⊨ T] : M ⊨ φ := by
  by_contra hn
  exact (entails_iff_not_isSatisfiable T φ).mp h
    ((model_insert_iff M _ T).mpr ⟨Sentence.realize_not.mpr hn, hM⟩).isSatisfiable

/-- **Compactness** for monadic second-order logic under Henkin semantics. -/
theorem isSatisfiable_iff_isFinitelySatisfiable :
    T.IsSatisfiable ↔ T.IsFinitelySatisfiable := by
  rw [isFinitelySatisfiable_def]
  refine ⟨fun h _ hs => h.mono hs, fun h => isSatisfiable_toFirstOrder_iff.mp ?_⟩
  refine FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr fun S hS => ?_
  -- Pull back only the finitely many translated sentences outside the fixed sort axioms.
  have hsub : (S : L.oneSorted.Theory) \ L.sortTheory ⊆ Sentence.toFirstOrder '' T :=
    Set.sdiff_subset_iff.mpr (by rwa [toFirstOrder] at hS)
  obtain ⟨U, hU, hfin, heq⟩ :=
    Set.Finite.exists_subset_finite_image_eq S.finite_toSet.sdiff hsub
  have hu := h hfin.toFinset (by simpa using hU)
  rw [Set.Finite.coe_toFinset] at hu
  apply (isSatisfiable_toFirstOrder_iff.mpr hu).mono
  rw [toFirstOrder, heq]
  exact Set.sdiff_subset_iff.mp subset_rfl

end Theory

/-- An elementary embedding of presentations induces injections on both domains that preserve
and reflect all second-order formulas, with arbitrary number and set parameters. -/
theorem Presentation.exists_elementaryEmbedding {N' B : Type*} [L.Structure N']
    {M' : Model N'} [L.oneSorted.Structure B] (P : Presentation L M A)
    (Q : Presentation L M' B) (e : A ↪ₑ[L.oneSorted] B) :
    ∃ (i : N ↪ N') (j : CodedSet M ↪ CodedSet M'),
      (∀ x, Q.num (i x) = e (P.num x)) ∧ (∀ X, Q.sets (j X) = e (P.sets X)) ∧
      ∀ {α : Type a} {β : Type b} {n s} (φ : BoundedFormula L α β n s)
        (v : α → N) (xs : Fin n → N) (V : β → CodedSet M) (Xs : Fin s → CodedSet M),
        φ.Realize M' (i ∘ v) (i ∘ xs) (j ∘ V) (j ∘ Xs) ↔ φ.Realize M v xs V Xs := by
  let := L.toOneSorted.reduct A
  let := L.toOneSorted.reduct B
  have hv (x : A) : e ∘ ![x] = ![e x] := (FinVec.map_eq e ![x]).symm
  have hn (x : N) : e (P.num x) ∈ Set.range Q.num := by
    rw [← Q.isNum_iff, ← hv]
    exact (e.map_rel .num ![P.num x]).mpr ((P.isNum_iff _).mpr (Set.mem_range_self x))
  have hs (X : CodedSet M) : e (P.sets X) ∈ Set.range Q.sets := by
    rw [← Q.isSet_iff, ← hv]
    exact (e.map_rel .set ![P.sets X]).mpr ((P.isSet_iff _).mpr (Set.mem_range_self X))
  choose i hi using hn
  choose j hj using hs
  refine ⟨⟨i, fun x y h => P.num.injective (e.injective (by rw [← hi, ← hi, h]))⟩,
    ⟨j, fun X Y h => P.sets.injective (e.injective (by rw [← hj, ← hj, h]))⟩, hi, hj, ?_⟩
  intro α β n s φ v xs V Xs
  let u := Sum.elim (P.num ∘ v) (P.sets ∘ V)
  let ys := Fin.append (P.num ∘ xs) (P.sets ∘ Xs)
  have h := e.map_boundedFormula
    (φ.toFirstOrder Sum.inl Sum.inr (Fin.castAdd s) (Fin.natAdd n)) u ys
  refine Iff.trans ?_ (h.trans ?_)
  · symm
    apply Q.realize_toFirstOrder <;> funext x <;> simp [u, ys, ← hi, ← hj] <;> rfl
  · apply P.realize_toFirstOrder <;> funext x <;> simp [u, ys]

/-- **Downward Löwenheim–Skolem** for Henkin models in countable signatures, in particular
the finite language of arithmetic. Both domains of the smaller model are countable, and the
two inclusions together are elementary. The smaller model can be taken in any universe. -/
theorem Model.exists_countable_elementaryEmbedding (L : FirstOrder.Language.{u, v})
    [Countable L.Symbols] [L.Structure N] (M : Model N) :
    ∃ (N' : Type w') (_ : L.Structure N') (M' : Model N')
      (i : N' ↪ N) (j : CodedSet M' ↪ CodedSet M),
      Countable N' ∧ Countable (CodedSet M') ∧
      ∀ {α : Type a} {β : Type b} {n s} (φ : BoundedFormula L α β n s)
        (v : α → N') (xs : Fin n → N') (V : β → CodedSet M') (Xs : Fin s → CodedSet M'),
        φ.Realize M (i ∘ v) (i ∘ xs) (j ∘ V) (j ∘ Xs) ↔ φ.Realize M' v xs V Xs := by
  obtain ⟨A, _, _, ⟨e⟩⟩ :=
    L.oneSorted.exists_countable_elementaryEmbedding.{u, v, w, w'} (N ⊕ CodedSet M)
  have : A ⊨ L.sortTheory := (e.theory_model_iff _).mpr (M.model_sortTheory L)
  let P := L.oneSortedPresentation A
  obtain ⟨i, j, -, -, hij⟩ := P.exists_elementaryEmbedding (M.presentation L) e
  exact ⟨L.oneSortedNumbers A, inferInstance, L.oneSortedModel A, i, j, inferInstance,
    P.sets.injective.countable, hij⟩

/-- A satisfiable theory over a countable signature has a model with both sorts countable. -/
theorem Theory.IsSatisfiable.exists_countable_model [Countable L.Symbols] {T : Theory L}
    (h : T.IsSatisfiable) :
    ∃ (N : Type w) (_ : L.Structure N) (M : SecondOrder.Model N),
      Countable N ∧ Countable (CodedSet M) ∧ M ⊨ T := by
  obtain ⟨N, _, M, hM⟩ := Theory.isSatisfiable_def.mp h
  obtain ⟨K, _, M', i, j, hc, hc', he⟩ :=
    SecondOrder.Model.exists_countable_elementaryEmbedding.{u, v, max u v, w, 0, 0} L M
  refine ⟨K, inferInstance, M', hc, hc', (Theory.model_iff _ _).mpr fun φ hφ => ?_⟩
  rw [Sentence.realize_def, ← he φ Empty.elim Fin.elim0 Empty.elim Fin.elim0]
  rw [Subsingleton.elim (i ∘ Empty.elim) Empty.elim, Subsingleton.elim (i ∘ Fin.elim0) Fin.elim0,
    Subsingleton.elim (j ∘ Empty.elim) Empty.elim, Subsingleton.elim (j ∘ Fin.elim0) Fin.elim0]
  exact (Sentence.realize_def M φ).mp (hM.realize_of_mem _ hφ)

end TauCeti.SecondOrder
