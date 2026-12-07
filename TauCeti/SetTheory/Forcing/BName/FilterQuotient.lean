/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Quotients
public import TauCeti.Order.PrimeIdeal
public import TauCeti.SetTheory.Forcing.BName.Mixing
public import TauCeti.SetTheory.Forcing.BName.Truth

/-!
# Quotients of the Boolean-valued universe by a filter, and Łoś's theorem

Let `D` be a set of Boolean-weighted names over a frame `B` and `F` a filter of `B`. Two names of
`D` are identified when their Boolean equality lies in `F`; this is an equivalence relation by the
equality laws of `TauCeti.Forcing.BName.eqVal`. The quotient `TauCeti.Forcing.BName.FilterQuotient`
is an ordinary structure for the language of set theory, in which one class is a member of another
when the Boolean membership of representatives lies in `F`. It is well defined because Boolean
membership respects Boolean equality.

For an atomic formula, a tuple of classes satisfies the formula exactly when the Boolean value of
the formula at representatives lies in `F`; this holds for every filter. For arbitrary formulas
this is **Łoś's theorem**, which needs two further hypotheses:

* `B` is a complete Boolean algebra and `F` is a prime filter, that is an ultrafilter, so that the
  propositional connectives are interpreted classically (`Order.PFilter.IsPrime.himp_mem_iff`);
* the domain `D` is *full* (`TauCeti.Forcing.BName.IsFull`): the Boolean value of every
  existential formula with parameters from `D` is attained by a witness in `D`.

Fullness is what makes the quantifier step work: an ultrafilter that contains a supremum
`⨆ d, b d` need not contain any of the `b d`, because nothing forces it to select a witness from an
infinite join, but if the supremum equals one of its terms `b d₀` then `b d₀` is in the filter.

Fullness is supplied by the maximum principle (`TauCeti.Forcing.BName.exists_mem_eq_biSup`): when
`B` is no larger than the child-index universe, every domain of names closed under mixtures along
disjoint coefficients is full, the witness of an existential formula being constructed as a
mixture. In particular the universe of all names is full.

For an ultrafilter and a full domain, the filter quotient turns a Boolean-valued model of set
theory into an ordinary structure satisfying exactly the sentences whose Boolean values lie in the
ultrafilter. For a filter that is not prime, only the quotient structure and the atomic case
(`TauCeti.Forcing.BName.FilterQuotient.realize_mk_iff_truth_mem_of_isAtomic`) are proved here.

## Main declarations

* `TauCeti.Forcing.BName.FilterQuotient D F`: the quotient of `D` by Boolean equality in `F`, with
  its projection `TauCeti.Forcing.BName.FilterQuotient.mk` and
  `TauCeti.Forcing.BName.FilterQuotient.mk_eq_mk`, and the descent of functions
  `TauCeti.Forcing.BName.FilterQuotient.lift`.
* The structure `TauCeti.Forcing.BName.FilterQuotient.instStructure` for the language of set
  theory, characterized by `TauCeti.Forcing.BName.FilterQuotient.relMap_mk`.
* `TauCeti.Forcing.BName.FilterQuotient.realize_mk_iff_truth_mem_of_isAtomic`: Łoś's theorem for
  atomic formulas and an arbitrary filter.
* `TauCeti.Forcing.BName.IsFull D`: fullness of a domain of names, with
  `TauCeti.Forcing.BName.IsFull.exists_truth_eq_iSup` and
  `TauCeti.Forcing.BName.IsFull.exists_truth_eq_iInf` for formulas with arbitrary free variables,
  and `TauCeti.Forcing.BName.isFull_of_nonempty`: over `Prop` every nonempty domain is full.
* `TauCeti.Forcing.BName.isFull_of_forall_mix_mem`: over a small complete Boolean algebra, a
  domain closed under mixtures along disjoint coefficients is full, by the maximum principle; in
  particular the universe of all names is full (`TauCeti.Forcing.BName.isFull_univ`).
* `TauCeti.Forcing.BName.FilterQuotient.realize_mk_iff_truth_mem`: **Łoś's theorem**, for a full
  domain and a prime filter of a complete Boolean algebra, formula by formula; its forms for
  formulas and sentences are `TauCeti.Forcing.BName.FilterQuotient.realize_formula_mk_iff` and
  `TauCeti.Forcing.BName.FilterQuotient.realize_sentence_iff`.

## Implementation notes

The structure is built with Mathlib's `FirstOrder.Language.Prestructure` and
`FirstOrder.Language.quotientStructure`, as Mathlib's ultraproducts
(`FirstOrder.Language.Ultraproduct`) are; the proof of Łoś's theorem follows the induction of
`FirstOrder.Language.Ultraproduct.boundedFormula_realize_cast`, with fullness replacing the choice
of witnesses coordinatewise.

## References

* John L. Bell, *Set Theory: Boolean-Valued Models and Independence Proofs*, third edition,
  Oxford Logic Guides 47, Oxford University Press (2005), Chapter 1 (fullness and quotients of
  Boolean-valued models by ultrafilters).
* Joel David Hamkins and Daniel E. Seabold, *Well-founded Boolean ultrapowers as large cardinal
  embeddings*, arXiv:1206.6075 (2012), §§1–2 (fullness and Łoś's theorem for the quotient of a
  Boolean-valued model by an ultrafilter).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14.
-/

public section

universe v w

namespace TauCeti.Forcing

namespace BName

open FirstOrder Language BoundedFormula Structure

variable {B : Type v} {α : Type*} {n : ℕ}

section Frame

variable [Order.Frame B] (D : Set (BName.{v, w} B)) (F : Order.PFilter B)

/-- Names of `D` are equivalent modulo the filter `F` when their Boolean equality lies in `F`. -/
private def filterSetoid : Setoid D where
  r x y := eqVal x.val y.val ∈ F
  iseqv :=
    { refl x := by simp only [eqVal_self, Order.PFilter.top_mem]
      symm {x y} h := by rwa [eqVal_comm]
      trans h₁ h₂ := F.mem_of_le (eqVal_trans _ _ _) (F.inf_mem h₁ h₂) }

/-- The quotient of a set `D` of names by the filter `F` of truth values: two names are identified
when their Boolean equality lies in `F`. With the membership of
`TauCeti.Forcing.BName.FilterQuotient.instStructure` it is an ordinary structure for the language
of set theory. -/
def FilterQuotient : Type (max v (w + 1)) :=
  Quotient (filterSetoid D F)

namespace FilterQuotient

variable {D} {F}

/-- The class of a name modulo the filter `F`. -/
def mk (F : Order.PFilter B) (x : D) : FilterQuotient D F :=
  Quotient.mk (filterSetoid D F) x

/-- Two names have the same class exactly when their Boolean equality lies in the filter. -/
@[simp]
theorem mk_eq_mk {x y : D} : mk F x = mk F y ↔ eqVal x.val y.val ∈ F :=
  Quotient.eq (r := filterSetoid D F)

theorem mk_surjective : Function.Surjective (mk F : D → FilterQuotient D F) :=
  Quotient.mk_surjective (s := filterSetoid D F)

/-- Induction on the filter quotient: a property of classes holds for all classes once it holds
for the class of every name. -/
@[elab_as_elim]
theorem ind {motive : FilterQuotient D F → Prop} (h : ∀ x, motive (mk F x))
    (q : FilterQuotient D F) : motive q :=
  Quotient.ind (s := filterSetoid D F) h q

theorem forall_mk {p : FilterQuotient D F → Prop} : (∀ q, p q) ↔ ∀ x, p (mk F x) :=
  ⟨fun h x ↦ h (mk F x), fun h q ↦ ind h q⟩

/-- A function on `D` taking the same value on names whose Boolean equality lies in `F` descends
to the filter quotient. -/
def lift {γ : Sort*} (f : D → γ) (hf : ∀ x y : D, eqVal x.val y.val ∈ F → f x = f y) :
    FilterQuotient D F → γ :=
  Quotient.lift (s := filterSetoid D F) f hf

@[simp]
theorem lift_mk {γ : Sort*} (f : D → γ) (hf : ∀ x y : D, eqVal x.val y.val ∈ F → f x = f y)
    (x : D) : lift f hf (mk F x) = f x :=
  (rfl)

variable (D F) in
/-- The structure for the language of set theory on `D` whose membership is Boolean membership
in `F`; it descends to the filter quotient because Boolean membership respects Boolean
equality. -/
@[instance_reducible]
private def prestructure : Language.set.Prestructure (filterSetoid D F) where
  toStructure :=
    { funMap := fun f _ ↦ isEmptyElim f
      RelMap := fun {n} R xs ↦ match n, R, xs with
        | _, .mem, xs => memVal (xs 0).val (xs 1).val ∈ F }
  fun_equiv := fun {_} f ↦ isEmptyElim f
  rel_equiv := fun {_} R x y h ↦ by
    cases R
    refine propext ⟨fun hx ↦ F.mem_of_le (memVal_congr _ _ _ _)
      (F.inf_mem (F.inf_mem (h 0) (h 1)) hx), fun hy ↦ F.mem_of_le (memVal_congr _ _ _ _)
      (F.inf_mem (F.inf_mem ?_ ?_) hy)⟩
    · rw [eqVal_comm]
      exact h 0
    · rw [eqVal_comm]
      exact h 1

variable (D F) in
/-- The filter quotient is a structure for the language of set theory: a class is a member of
another when the Boolean membership of representatives lies in the filter
(`TauCeti.Forcing.BName.FilterQuotient.relMap_mk`). -/
@[instance_reducible]
def instStructure : Language.set.Structure (FilterQuotient D F) :=
  quotientStructure (ps := prestructure D F)

attribute [instance] instStructure

/-- Membership in the filter quotient is Boolean membership in the filter. -/
@[simp]
theorem relMap_mk (R : Language.set.Relations 2) (xs : Fin 2 → D) :
    RelMap R (fun i ↦ mk F (xs i)) ↔ memVal (xs 0).val (xs 1).val ∈ F := by
  cases R
  exact relMap_quotient_mk' (ps := prestructure D F) (filterSetoid D F) Language.mem xs

/-- A term, which in the language of set theory is a variable, is realized in the filter quotient
at classes of names by the class of the name assigned to that variable. -/
@[simp]
theorem realize_mk {β : Type*} (t : Language.set.Term β) (e : β → D) :
    t.realize (fun b ↦ mk F (e b)) = mk F (e t.toVar) := by
  rw [← Term.var_toVar t, Term.realize_var, Term.toVar_var]

/-- **Łoś's theorem for atomic formulas**: for an arbitrary filter `F`, classes of names satisfy
an atomic formula in the filter quotient exactly when its Boolean value at the names lies
in `F`. -/
theorem realize_mk_iff_truth_mem_of_isAtomic {φ : Language.set.BoundedFormula α n}
    (hφ : φ.IsAtomic) (v : α → D) (xs : Fin n → D) :
    φ.Realize (mk F ∘ v) (mk F ∘ xs) ↔ truth D φ v xs ∈ F := by
  have he : Sum.elim (mk F ∘ v) (mk F ∘ xs) = fun x ↦ mk F (Sum.elim v xs x) :=
    (Sum.comp_elim (mk F) v xs).symm
  cases hφ with
  | equal t₁ t₂ => simp only [realize_bdEqual, truth_bdEqual, he, realize_mk, mk_eq_mk]
  | @rel l R ts =>
    obtain rfl : l = 2 := by cases R; rfl
    rw [realize_rel, Relations.boundedFormula, truth_rel]
    simp only [he, realize_mk, relMap_mk]

end FilterQuotient

/-! ### Fullness -/

/-- A set `D` of names is *full* if it attains the Boolean value of each existential formula with
parameters from `D`: for every formula `φ` whose free variables are names of `D` (assigned to
themselves) and whose last bound variable is the quantified one, and every assignment `xs` of the
other bound variables, some `d ∈ D` has `⟦φ(xs, d)⟧ = ⨆ d' ∈ D, ⟦φ(xs, d')⟧`. Over a complete
Boolean algebra this supremum is the Boolean value of `∃ x, φ(xs, x)`
(`TauCeti.Forcing.BName.truth_ex`).
`TauCeti.Forcing.BName.IsFull.exists_truth_eq_iSup` extends the attainment to formulas with
arbitrary free variables. -/
def IsFull (D : Set (BName.{v, w} B)) : Prop :=
  ∀ ⦃n : ℕ⦄ (φ : Language.set.BoundedFormula D (n + 1)) (xs : Fin n → D),
    ∃ d : D, truth D φ id (Fin.snoc xs d) = ⨆ d' : D, truth D φ id (Fin.snoc xs d')

variable {D}

/-- A formula with free variables assigned names of `D` has the same Boolean values as a formula
with parameters from `D`: its relabelling along the assignment. -/
private theorem exists_truth_id_eq (φ : Language.set.BoundedFormula α n) (v : α → D) :
    ∃ ψ : Language.set.BoundedFormula D n, ∀ xs, truth D ψ id xs = truth D φ v xs := by
  refine ⟨(φ.relabel (Sum.inl ∘ v : α → D ⊕ Fin 0)).castLE (zero_add n).le, fun xs ↦ ?_⟩
  rw [truth_castLE_of_eq (zero_add n), truth_relabel]
  exact congrArg₂ (truth D φ) (funext fun a ↦ by simp) (funext fun i ↦ by simp)

/-- In a full domain, the Boolean value of an existential formula with arbitrary free variables
is attained: some `d ∈ D` has `⟦φ(v, xs, d)⟧ = ⨆ d' ∈ D, ⟦φ(v, xs, d')⟧`. -/
theorem IsFull.exists_truth_eq_iSup (hD : IsFull D) (φ : Language.set.BoundedFormula α (n + 1))
    (v : α → D) (xs : Fin n → D) :
    ∃ d : D, truth D φ v (Fin.snoc xs d) = ⨆ d' : D, truth D φ v (Fin.snoc xs d') := by
  obtain ⟨ψ, hψ⟩ := exists_truth_id_eq φ v
  simpa only [hψ] using hD ψ xs

end Frame

section CompleteBooleanAlgebra

variable [CompleteBooleanAlgebra B] {D : Set (BName.{v, w} B)}

/-- In a full domain over a complete Boolean algebra, the Boolean value of a universal formula
is attained: some `d ∈ D` has `⟦φ(v, xs, d)⟧ = ⨅ d' ∈ D, ⟦φ(v, xs, d')⟧`. -/
theorem IsFull.exists_truth_eq_iInf (hD : IsFull D) (φ : Language.set.BoundedFormula α (n + 1))
    (v : α → D) (xs : Fin n → D) :
    ∃ d : D, truth D φ v (Fin.snoc xs d) = ⨅ d' : D, truth D φ v (Fin.snoc xs d') := by
  obtain ⟨d, hd⟩ := hD.exists_truth_eq_iSup φ.not v xs
  refine ⟨d, compl_injective ?_⟩
  simpa only [truth_not, compl_iInf] using hd

/-- Over the two-element algebra, every nonempty domain of names is full: a supremum of
propositions is attained, at a witness if there is one and at any name otherwise. -/
theorem isFull_of_nonempty {D : Set (BName.{0, w} Prop)} (hD : D.Nonempty) : IsFull D := by
  intro n φ xs
  rw [iSup_Prop_eq]
  by_cases h : ∃ d : D, truth D φ id (Fin.snoc xs d)
  · obtain ⟨d, hd⟩ := h
    exact ⟨d, eq_iff_iff.2 (iff_of_true hd ⟨d, hd⟩)⟩
  · exact ⟨⟨_, hD.some_mem⟩, eq_iff_iff.2 (iff_of_false (fun hd ↦ h ⟨_, hd⟩) h)⟩

open Function in
/-- **Fullness from the maximum principle.** Over a `w`-small complete Boolean algebra, a set `D`
of names that contains the mixtures of its members along pairwise disjoint coefficients is full:
it attains the Boolean value of each existential formula with parameters from `D`. -/
theorem isFull_of_forall_mix_mem [Small.{w} B]
    (hD : ∀ (ι : Type w) (b : ι → B) (x : ι → BName.{v, w} B),
      Pairwise (Disjoint on b) → (∀ i, x i ∈ D) → mix b x ∈ D) : IsFull D := by
  intro n φ xs
  -- The Boolean value of `φ(xs, x)` for `x ∈ D`, extended by `⊥` off `D`.
  let ψ : BName.{v, w} B → B := fun x ↦ ⨆ hx : x ∈ D, truth D φ id (Fin.snoc xs ⟨x, hx⟩)
  have hψ (x : D) : ψ x = truth D φ id (Fin.snoc xs x) := iSup_pos x.property
  obtain ⟨x, hx, hmax⟩ := exists_mem_eq_biSup hD (φ := ψ) fun x hx y hy ↦ by
    rw [hψ ⟨x, hx⟩, hψ ⟨y, hy⟩]
    exact inf_truth_le_truth φ (fun _ ↦ by simp) fun i ↦ by cases i using Fin.lastCases <;> simp
  refine ⟨⟨x, hx⟩, ?_⟩
  rw [← hψ, hmax, iSup_subtype']
  exact iSup_congr hψ

/-- Over a `w`-small complete Boolean algebra, the universe of all names is full. -/
theorem isFull_univ [Small.{w} B] : IsFull (Set.univ : Set (BName.{v, w} B)) :=
  isFull_of_forall_mix_mem fun _ _ _ _ _ ↦ Set.mem_univ _

namespace FilterQuotient

variable {F : Order.PFilter B}

/-- **Łoś's theorem**, formula by formula: for a full domain `D` of names over a complete Boolean
algebra and a prime filter `F`, that is an ultrafilter, classes of names satisfy a formula of set
theory in the filter quotient exactly when the Boolean value of the formula at the names lies
in `F`. -/
theorem realize_mk_iff_truth_mem (hD : IsFull D) (hF : F.IsPrime)
    (φ : Language.set.BoundedFormula α n) (v : α → D) (xs : Fin n → D) :
    φ.Realize (mk F ∘ v) (mk F ∘ xs) ↔ truth D φ v xs ∈ F := by
  induction φ with
  | falsum =>
    rw [truth_falsum]
    exact realize_bot.trans (iff_of_false not_false hF.bot_notMem)
  | equal t₁ t₂ => exact realize_mk_iff_truth_mem_of_isAtomic (.equal t₁ t₂) v xs
  | rel R ts => exact realize_mk_iff_truth_mem_of_isAtomic (.rel R ts) v xs
  | imp φ ψ ih₁ ih₂ => simp only [realize_imp, truth_imp, ih₁, ih₂, hF.himp_mem_iff]
  | all φ ih =>
    -- Both sides reduce to: the Boolean value lies in `F` at every name `d ∈ D`. On the right,
    -- this uses a name at which the infimum over `D` is attained.
    rw [realize_all, forall_mk, truth_all]
    simp only [← Fin.comp_snoc, ih]
    obtain ⟨d, hd⟩ := hD.exists_truth_eq_iInf φ v xs
    exact ⟨fun h ↦ hd ▸ h d, fun h d' ↦ F.mem_of_le (iInf_le _ d') h⟩

/-- **Łoś's theorem** for formulas: for a full domain and a prime filter, classes of names
satisfy a formula in the filter quotient exactly when its Boolean value lies in the filter. -/
theorem realize_formula_mk_iff (hD : IsFull D) (hF : F.IsPrime) (φ : Language.set.Formula α)
    (v : α → D) : φ.Realize (mk F ∘ v) ↔ truth D φ v finZeroElim ∈ F := by
  rw [Formula.Realize, ← realize_mk_iff_truth_mem hD hF φ v finZeroElim]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

/-- **Łoś's theorem** for sentences: for a full domain and a prime filter, a sentence of set
theory holds in the filter quotient exactly when its Boolean value lies in the filter. -/
theorem realize_sentence_iff (hD : IsFull D) (hF : F.IsPrime) (φ : Language.set.Sentence) :
    FilterQuotient D F ⊨ φ ↔ truth D φ isEmptyElim finZeroElim ∈ F := by
  rw [Sentence.Realize, ← realize_formula_mk_iff hD hF φ isEmptyElim]
  exact iff_of_eq (congrArg (Formula.Realize φ) (Subsingleton.elim _ _))

end FilterQuotient

end CompleteBooleanAlgebra

end BName

end TauCeti.Forcing
