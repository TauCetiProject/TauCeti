/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Syntax.Basic
public import Mathlib.ModelTheory.Semantics
import TauCeti.ModelTheory.Semantics
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Extensional semantics for monadic second-order logic

This file defines extensional (Henkin) second-order models `TauCeti.SecondOrder.Model N` pairing a
nonempty first-order carrier `N` with a nonempty collection `sets : Set (Set N)`, the `SetLike`
internal-set wrapper `TauCeti.SecondOrder.CodedSet M`, satisfaction `Realize` for bounded formulas,
bare formulas, sentences, and theories, semantic satisfiability (including finite satisfiability
`Theory.IsFinitelySatisfiable`) and entailment, and elementary embeddings
`TauCeti.SecondOrder.ElementaryEmbedding`.

It also proves structural realization laws for all variable-management combinators and quantifier
closures, together with compatibility with the first-order embedding `toSecondOrder` and
first-order language homomorphisms `LHom.onSecondOrderBoundedFormula`.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.2.2–I.2.3.
-/

public section

universe u v u' v' u'' v'' w w₁ w₂

namespace TauCeti.SecondOrder

open FirstOrder.Language
open scoped FirstOrder

/-- Extensional second-order domain pairing a nonempty carrier `N : Type w` with a nonempty
collection `sets : Set (Set N)`. -/
@[ext]
structure Model (N : Type w) where
  /-- The collection of coded subsets of `N` in this model. -/
  sets : Set (Set N)
  /-- The carrier `N` is nonempty (inferred from a `Nonempty N` instance by default). -/
  nonempty_carrier : Nonempty N := by infer_instance
  /-- The collection `sets` of coded subsets is nonempty. -/
  nonempty_sets : sets.Nonempty

/-- Wrapper for an internal set `X ∈ M.sets` of a second-order model `M`, providing `SetLike`
membership (`x ∈ X`) and extensionality without ambient-subset leakage. -/
structure CodedSet {N : Type w} (M : Model N) where
  /-- The underlying subset of `N` represented by this internal set. -/
  carrier : Set N
  /-- Proof that `carrier` belongs to `M.sets`. -/
  mem_sets : carrier ∈ M.sets

namespace CodedSet

variable {N : Type w} {M : Model N}

instance : Nonempty (CodedSet M) :=
  let ⟨s, hs⟩ := M.nonempty_sets
  ⟨⟨s, hs⟩⟩

instance : SetLike (CodedSet M) N where
  coe X := X.carrier
  coe_injective X Y h := by
    cases X
    cases Y
    simp only [CodedSet.mk.injEq]
    exact h

/-- Structural set extensionality for internal sets of a model `M`. -/
@[ext]
theorem ext {X Y : CodedSet M} (h : ∀ x : N, x ∈ X ↔ x ∈ Y) : X = Y :=
  SetLike.ext h

@[simp]
theorem mem_mk {s : Set N} (hs : s ∈ M.sets) (x : N) :
    x ∈ (⟨s, hs⟩ : CodedSet M) ↔ x ∈ s :=
  (Iff.rfl)

@[simp]
theorem coe_mk {s : Set N} (hs : s ∈ M.sets) :
    ((⟨s, hs⟩ : CodedSet M) : Set N) = s :=
  (rfl)

/-- Membership in the underlying `carrier` coincides with `SetLike` membership. -/
@[simp]
theorem mem_carrier {X : CodedSet M} {x : N} : x ∈ X.carrier ↔ x ∈ X :=
  (Iff.rfl)

/-- Coercing an internal set `X : CodedSet M` to `Set N` yields a member of `M.sets`. -/
@[simp]
theorem coe_mem_sets (X : CodedSet M) : (X : Set N) ∈ M.sets :=
  X.mem_sets

end CodedSet

namespace BoundedFormula

variable {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'}
  {α' : Type u''} {β' : Type v''}

/-- Satisfaction of a monadic second-order bounded `L`-formula in an extensional model `M` over
`[L.Structure N]`, taking `CodedSet M` valuations directly. -/
def Realize {N : Type w} [L.Structure N] :
    ∀ {n s : ℕ}, BoundedFormula L α β n s → (M : Model N) →
      (α → N) → (Fin n → N) → (β → CodedSet M) → (Fin s → CodedSet M) → Prop
  | _, _, .falsum, _, _, _, _, _ => False
  | _, _, .equal t₁ t₂, _, v, xs, _, _ => t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
  | _, _, .rel R ts, _, v, xs, _, _ =>
    FirstOrder.Language.Structure.RelMap R fun i => (ts i).realize (Sum.elim v xs)
  | _, _, .mem t X, _, v, xs, V, Xs => t.realize (Sum.elim v xs) ∈ Sum.elim V Xs X
  | _, _, .imp φ ψ, M, v, xs, V, Xs => φ.Realize M v xs V Xs → ψ.Realize M v xs V Xs
  | _, _, .allN φ, M, v, xs, V, Xs => ∀ x : N, φ.Realize M v (Fin.snoc xs x) V Xs
  | _, _, .allS φ, M, v, xs, V, Xs => ∀ X : CodedSet M, φ.Realize M v xs V (Fin.snoc Xs X)

section RealizeSimp

variable {N : Type w} [L.Structure N] {M : Model N}

@[simp] theorem realize_falsum {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} :
    (.falsum : BoundedFormula L α β n s).Realize M v xs V Xs ↔ False :=
  (Iff.rfl)

@[simp] theorem realize_bot {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} :
    (⊥ : BoundedFormula L α β n s).Realize M v xs V Xs ↔ False :=
  (Iff.rfl)

@[simp] theorem realize_equal {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (t₁ =' t₂ : BoundedFormula L α β n s).Realize M v xs V Xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) :=
  (Iff.rfl)

@[simp] theorem realize_rel {n s l : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts : BoundedFormula L α β n s).Realize M v xs V Xs ↔
      FirstOrder.Language.Structure.RelMap R fun i => (ts i).realize (Sum.elim v xs) :=
  (Iff.rfl)

@[simp] theorem realize_mem {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (t : L.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) :
    (.mem t X : BoundedFormula L α β n s).Realize M v xs V Xs ↔
      t.realize (Sum.elim v xs) ∈ Sum.elim V Xs X :=
  (Iff.rfl)

@[simp] theorem realize_bdMem {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (t : L.Term (α ⊕ Fin n)) (X : Fin s) :
    (bdMem t X : BoundedFormula L α β n s).Realize M v xs V Xs ↔
      t.realize (Sum.elim v xs) ∈ Xs X := by
  simp only [bdMem_def, realize_mem, Sum.elim_inr]

@[simp] theorem realize_imp {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} {φ ψ : BoundedFormula L α β n s} :
    (φ ⟹ ψ).Realize M v xs V Xs ↔ (φ.Realize M v xs V Xs → ψ.Realize M v xs V Xs) :=
  (Iff.rfl)

@[simp] theorem realize_allN {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} {φ : BoundedFormula L α β (n + 1) s} :
    (∀ⁿ φ).Realize M v xs V Xs ↔ ∀ x : N, φ.Realize M v (Fin.snoc xs x) V Xs :=
  (Iff.rfl)

@[simp] theorem realize_allS {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} {φ : BoundedFormula L α β n (s + 1)} :
    (∀ˢ φ).Realize M v xs V Xs ↔ ∀ X : CodedSet M, φ.Realize M v xs V (Fin.snoc Xs X) :=
  (Iff.rfl)

@[simp] theorem realize_not {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} {φ : BoundedFormula L α β n s} :
    (∼φ).Realize M v xs V Xs ↔ ¬ φ.Realize M v xs V Xs :=
  (Iff.rfl)

@[simp] theorem realize_top {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} :
    (⊤ : BoundedFormula L α β n s).Realize M v xs V Xs ↔ True := by
  rw [top_def, realize_not, realize_bot]
  simp

@[simp] theorem realize_sup {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} {φ ψ : BoundedFormula L α β n s} :
    (φ ⊔ ψ).Realize M v xs V Xs ↔ φ.Realize M v xs V Xs ∨ ψ.Realize M v xs V Xs := by
  rw [sup_def, realize_imp, realize_not]
  tauto

@[simp] theorem realize_inf {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} {φ ψ : BoundedFormula L α β n s} :
    (φ ⊓ ψ).Realize M v xs V Xs ↔ φ.Realize M v xs V Xs ∧ ψ.Realize M v xs V Xs := by
  rw [inf_def, realize_not, realize_imp, realize_not]
  tauto

@[simp] theorem realize_iff {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} {φ ψ : BoundedFormula L α β n s} :
    (φ ⇔ ψ).Realize M v xs V Xs ↔ (φ.Realize M v xs V Xs ↔ ψ.Realize M v xs V Xs) := by
  rw [iff_def, realize_inf, realize_imp, realize_imp]
  tauto

@[simp] theorem realize_exN {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} {φ : BoundedFormula L α β (n + 1) s} :
    (∃ⁿ φ).Realize M v xs V Xs ↔ ∃ x : N, φ.Realize M v (Fin.snoc xs x) V Xs := by
  rw [exN_def, realize_not, realize_allN]
  simp

@[simp] theorem realize_exS {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} {φ : BoundedFormula L α β n (s + 1)} :
    (∃ˢ φ).Realize M v xs V Xs ↔ ∃ X : CodedSet M, φ.Realize M v xs V (Fin.snoc Xs X) := by
  rw [exS_def, realize_not, realize_allS]
  simp

/-- Realizing a relabelled formula under `v` and `V` agrees with realizing the original formula
under `v ∘ f` and `V ∘ g`. -/
@[simp] theorem realize_relabel {n s : ℕ} (f : α → α') (g : β → β')
    {v : α' → N} {xs : Fin n → N} {V : β' → CodedSet M} {Xs : Fin s → CodedSet M}
    (φ : BoundedFormula L α β n s) :
    (φ.relabel f g).Realize M v xs V Xs ↔ φ.Realize M (v ∘ f) xs (V ∘ g) Xs := by
  induction φ with
  | falsum => simp
  | equal => simp [Sum.elim_comp_map]
  | rel => simp [Sum.elim_comp_map]
  | mem t X => cases X <;> simp [Sum.elim_comp_map]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | allN _ ih => simp [ih]
  | allS _ ih => simp [ih]

/-- Realizing a formula after free number-variable substitution `σ` evaluates each substituted
term under `v` in place of the free-variable valuation. -/
@[simp] theorem realize_subst {n s : ℕ} (σ : α → L.Term α')
    {v : α' → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (φ : BoundedFormula L α β n s) :
    (φ.subst σ).Realize M v xs V Xs ↔
      φ.Realize M (fun a => (σ a).realize v) xs V Xs := by
  induction φ with
  | falsum => simp
  | equal => simp [Term.realize_sumElim_relabel_inl]
  | rel => simp [Term.realize_sumElim_relabel_inl]
  | mem => simp [Term.realize_sumElim_relabel_inl]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | allN _ ih => simp [ih]
  | allS _ ih => simp [ih]

/-- Realizing a formula after bound number-variable substitution `σ` evaluates each substituted
term under `Sum.elim v xs` in place of the bound-variable valuation. -/
@[simp] theorem realize_substBoundN {m n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (σ : Fin m → L.Term (α ⊕ Fin n))
    (φ : BoundedFormula L α β m s) :
    (φ.substBoundN σ).Realize M v xs V Xs ↔
      φ.Realize M v (fun i => (σ i).realize (Sum.elim v xs)) V Xs := by
  induction φ generalizing n with
  | falsum => simp
  | equal => simp [Term.realize_sumElim_var_inl]
  | rel => simp [Term.realize_sumElim_var_inl]
  | mem => simp [Term.realize_sumElim_var_inl]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | @allN m s φ ih =>
    simp only [substBoundN_allN, realize_allN]
    refine forall_congr' fun x => ?_
    rw [ih, Term.realize_liftSubst]
  | allS _ ih => simp [ih σ]

/-- Realizing `φ.substBoundN (Fin.snoc σ t)` evaluates `φ` with `t.realize (Sum.elim v xs)`
appended to the realized prefix substitution `σ`. -/
theorem realize_substBoundN_snoc {m n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (σ : Fin m → L.Term (α ⊕ Fin n)) (t : L.Term (α ⊕ Fin n))
    (φ : BoundedFormula L α β (m + 1) s) :
    (φ.substBoundN (Fin.snoc σ t)).Realize M v xs V Xs ↔
      φ.Realize M v
        (Fin.snoc (fun i => (σ i).realize (Sum.elim v xs)) (t.realize (Sum.elim v xs)))
        V Xs := by
  rw [realize_substBoundN]
  exact iff_of_eq (congrArg (fun ys => φ.Realize M v ys V Xs)
    (Fin.comp_snoc (Term.realize (Sum.elim v xs)) σ t))

/-- Realizing `φ.substLast t` evaluates `φ` with `t.realize (Sum.elim v xs)` appended at the
last bound number position. -/
@[simp] theorem realize_substLast {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (t : L.Term (α ⊕ Fin n))
    (φ : BoundedFormula L α β (n + 1) s) :
    (φ.substLast t).Realize M v xs V Xs ↔
      φ.Realize M v (Fin.snoc xs (t.realize (Sum.elim v xs))) V Xs := by
  simp only [substLast_def, realize_substBoundN_snoc, Function.comp_apply,
    Term.realize_var, Sum.elim_inr]

/-- Realizing `φ.substLastShift t` evaluates `φ` with `fun i => xs i.castSucc` and
`t.realize (Sum.elim v xs)` appended at the last bound number position. -/
@[simp] theorem realize_substLastShift {n s : ℕ} {v : α → N} {xs : Fin (n + 1) → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (t : L.Term (α ⊕ Fin (n + 1)))
    (φ : BoundedFormula L α β (n + 1) s) :
    (φ.substLastShift t).Realize M v xs V Xs ↔
      φ.Realize M v (Fin.snoc (fun i => xs i.castSucc) (t.realize (Sum.elim v xs))) V Xs := by
  simp only [substLastShift_def, realize_substBoundN_snoc, Function.comp_apply,
    Term.realize_var, Sum.elim_inr]

/-- Realizing a number-weakened formula `φ.liftN` drops the last bound number coordinate,
evaluating `φ` at `fun i => xs i.castSucc`. -/
@[simp] theorem realize_liftN {n s : ℕ} {v : α → N} {xs : Fin (n + 1) → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (φ : BoundedFormula L α β n s) :
    φ.liftN.Realize M v xs V Xs ↔ φ.Realize M v (fun i => xs i.castSucc) V Xs := by
  simp only [liftN_def, realize_substBoundN, Function.comp_apply, Term.realize_var,
    Sum.elim_inr]

/-- Realizing a formula after bound set-variable renaming `τ` evaluates `φ` at the reindexed
set valuation `fun i => Xs (τ i)`. -/
@[simp] theorem realize_renameS {n s s' : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s' → CodedSet M} (τ : Fin s → Fin s')
    (φ : BoundedFormula L α β n s) :
    (φ.renameS τ).Realize M v xs V Xs ↔ φ.Realize M v xs V (fun i => Xs (τ i)) := by
  induction φ generalizing s' with
  | falsum => simp
  | equal => simp
  | rel => simp
  | mem t X => cases X <;> simp
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | allN _ ih => simp [ih]
  | allS _ ih =>
    simp only [renameS_allS, realize_allS]
    refine forall_congr' fun X => ?_
    rw [ih]
    exact iff_of_eq (congrArg (Realize _ M v xs V) (Fin.snoc_comp_snoc_castSucc_comp Xs X τ))

/-- Realizing a set-weakened formula `φ.liftS` drops the last bound set coordinate, evaluating
`φ` at `fun i => Xs i.castSucc`. -/
@[simp] theorem realize_liftS {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin (s + 1) → CodedSet M} (φ : BoundedFormula L α β n s) :
    φ.liftS.Realize M v xs V Xs ↔ φ.Realize M v xs V (fun i => Xs i.castSucc) := by
  rw [liftS_def, realize_renameS]

/-- Realizing the universal number closure `φ.allsN` holds iff `φ` is realized at every tuple
`xs : Fin n → N`. -/
@[simp] theorem realize_allsN {n s : ℕ} {v : α → N} {xs₀ : Fin 0 → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (φ : BoundedFormula L α β n s) :
    (allsN φ).Realize M v xs₀ V Xs ↔ ∀ xs : Fin n → N, φ.Realize M v xs V Xs := by
  rw [Subsingleton.elim xs₀ finZeroElim]
  induction n with
  | zero => simp only [allsN_zero, Fin.forall_fin_zero_pi]
  | succ n ih =>
    rw [allsN_succ, ih, ← (Fin.snocEquiv fun _ => N).forall_congr_right, Prod.forall]
    simp only [realize_allN, Fin.snocEquiv_apply]
    exact forall_comm

/-- Realizing the universal set closure `φ.allsS` holds iff `φ` is realized at every tuple
`Xs : Fin s → CodedSet M`. -/
@[simp] theorem realize_allsS {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs₀ : Fin 0 → CodedSet M} (φ : BoundedFormula L α β n s) :
    (allsS φ).Realize M v xs V Xs₀ ↔
      ∀ Xs : Fin s → CodedSet M, φ.Realize M v xs V Xs := by
  rw [Subsingleton.elim Xs₀ finZeroElim]
  induction s with
  | zero => simp only [allsS_zero, Fin.forall_fin_zero_pi]
  | succ s ih =>
    rw [allsS_succ, ih, ← (Fin.snocEquiv fun _ => CodedSet M).forall_congr_right, Prod.forall]
    simp only [realize_allS, Fin.snocEquiv_apply]
    exact forall_comm

/-- Realizing the full universal closure `φ.alls` holds iff `φ` is realized at all bound number
and set tuples `xs` and `Xs`. -/
@[simp] theorem realize_alls {n s : ℕ} {v : α → N} {xs₀ : Fin 0 → N}
    {V : β → CodedSet M} {Xs₀ : Fin 0 → CodedSet M} (φ : BoundedFormula L α β n s) :
    φ.alls.Realize M v xs₀ V Xs₀ ↔
      ∀ (xs : Fin n → N) (Xs : Fin s → CodedSet M), φ.Realize M v xs V Xs := by
  rw [alls_def, realize_allsS]
  simp only [realize_allsN]
  exact forall_comm

/-- Realizing the existential number closure `φ.exsN` holds iff `φ` is realized at some tuple
`xs : Fin n → N`. -/
@[simp] theorem realize_exsN {n s : ℕ} {v : α → N} {xs₀ : Fin 0 → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (φ : BoundedFormula L α β n s) :
    (exsN φ).Realize M v xs₀ V Xs ↔ ∃ xs : Fin n → N, φ.Realize M v xs V Xs := by
  rw [Subsingleton.elim xs₀ finZeroElim]
  induction n with
  | zero => simp only [exsN_zero, Fin.exists_fin_zero_pi]
  | succ n ih =>
    rw [exsN_succ, ih, ← (Fin.snocEquiv fun _ => N).exists_congr_right, Prod.exists]
    simp only [realize_exN, Fin.snocEquiv_apply]
    exact exists_comm

/-- Realizing the existential set closure `φ.exsS` holds iff `φ` is realized at some tuple
`Xs : Fin s → CodedSet M`. -/
@[simp] theorem realize_exsS {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs₀ : Fin 0 → CodedSet M} (φ : BoundedFormula L α β n s) :
    (exsS φ).Realize M v xs V Xs₀ ↔
      ∃ Xs : Fin s → CodedSet M, φ.Realize M v xs V Xs := by
  rw [Subsingleton.elim Xs₀ finZeroElim]
  induction s with
  | zero => simp only [exsS_zero, Fin.exists_fin_zero_pi]
  | succ s ih =>
    rw [exsS_succ, ih, ← (Fin.snocEquiv fun _ => CodedSet M).exists_congr_right, Prod.exists]
    simp only [realize_exS, Fin.snocEquiv_apply]
    exact exists_comm

/-- Realizing the full existential closure `φ.exs` holds iff `φ` is realized at some bound number
and set tuples `xs` and `Xs`. -/
@[simp] theorem realize_exs {n s : ℕ} {v : α → N} {xs₀ : Fin 0 → N}
    {V : β → CodedSet M} {Xs₀ : Fin 0 → CodedSet M} (φ : BoundedFormula L α β n s) :
    φ.exs.Realize M v xs₀ V Xs₀ ↔
      ∃ (xs : Fin n → N) (Xs : Fin s → CodedSet M), φ.Realize M v xs V Xs := by
  rw [exs_def, realize_exsS]
  simp only [realize_exsN]
  exact exists_comm

end RealizeSimp

end BoundedFormula

/-- Satisfaction of a bare bounded formula (no free variables) in `M`. -/
abbrev BareFormula.Realize {L : FirstOrder.Language.{u, v}} {N : Type w} [L.Structure N]
    {n s : ℕ} (φ : BareFormula L n s) (M : Model N) (xs : Fin n → N)
    (Xs : Fin s → CodedSet M) : Prop :=
  BoundedFormula.Realize φ M Empty.elim xs Empty.elim Xs

/-- Sentence satisfaction `M ⊨ φ`. -/
def Sentence.Realize {L : FirstOrder.Language.{u, v}} {N : Type w} [L.Structure N]
    (M : Model N) (φ : Sentence L) : Prop :=
  BoundedFormula.Realize φ M Empty.elim Fin.elim0 Empty.elim Fin.elim0

@[inherit_doc Sentence.Realize]
scoped infixl:51 " ⊨ " => TauCeti.SecondOrder.Sentence.Realize

namespace Sentence

variable {L : FirstOrder.Language.{u, v}} {N : Type w} [L.Structure N] {M : Model N}

theorem realize_def (M : Model N) (φ : Sentence L) :
    (M ⊨ φ) ↔ BoundedFormula.Realize φ M Empty.elim Fin.elim0 Empty.elim Fin.elim0 :=
  (Iff.rfl)

@[simp] theorem realize_falsum : (M ⊨ (.falsum : Sentence L)) ↔ False :=
  BoundedFormula.realize_falsum

@[simp] theorem realize_bot : (M ⊨ (⊥ : Sentence L)) ↔ False :=
  BoundedFormula.realize_bot

@[simp] theorem realize_top : (M ⊨ (⊤ : Sentence L)) ↔ True :=
  BoundedFormula.realize_top

@[simp] theorem realize_not {φ : Sentence L} : (M ⊨ (∼φ)) ↔ ¬ (M ⊨ φ) :=
  BoundedFormula.realize_not

@[simp] theorem realize_imp {φ ψ : Sentence L} : (M ⊨ (φ ⟹ ψ)) ↔ ((M ⊨ φ) → (M ⊨ ψ)) :=
  BoundedFormula.realize_imp

@[simp] theorem realize_inf {φ ψ : Sentence L} : (M ⊨ (φ ⊓ ψ)) ↔ (M ⊨ φ) ∧ (M ⊨ ψ) :=
  BoundedFormula.realize_inf

@[simp] theorem realize_sup {φ ψ : Sentence L} : (M ⊨ (φ ⊔ ψ)) ↔ (M ⊨ φ) ∨ (M ⊨ ψ) :=
  BoundedFormula.realize_sup

@[simp] theorem realize_iff {φ ψ : Sentence L} : (M ⊨ (φ ⇔ ψ)) ↔ ((M ⊨ φ) ↔ (M ⊨ ψ)) :=
  BoundedFormula.realize_iff

@[simp] theorem realize_allN {φ : BareFormula L 1 0} :
    (M ⊨ (∀ⁿ φ : Sentence L)) ↔ ∀ x : N, φ.Realize M ![x] Fin.elim0 := by
  simp only [realize_def, BoundedFormula.realize_allN, BareFormula.Realize,
    Subsingleton.elim (Fin.elim0 : Fin 0 → N) ![], Matrix.Fin.snoc_vecEmpty]

@[simp] theorem realize_exN {φ : BareFormula L 1 0} :
    (M ⊨ (∃ⁿ φ : Sentence L)) ↔ ∃ x : N, φ.Realize M ![x] Fin.elim0 := by
  simp only [BoundedFormula.exN_def, realize_not, realize_allN, BareFormula.Realize,
    BoundedFormula.realize_not, not_forall, Classical.not_not]

@[simp] theorem realize_allS {φ : BareFormula L 0 1} :
    (M ⊨ (∀ˢ φ : Sentence L)) ↔ ∀ X : CodedSet M, φ.Realize M Fin.elim0 ![X] := by
  simp only [realize_def, BoundedFormula.realize_allS, BareFormula.Realize,
    Subsingleton.elim (Fin.elim0 : Fin 0 → CodedSet M) ![], Matrix.Fin.snoc_vecEmpty]

@[simp] theorem realize_exS {φ : BareFormula L 0 1} :
    (M ⊨ (∃ˢ φ : Sentence L)) ↔ ∃ X : CodedSet M, φ.Realize M Fin.elim0 ![X] := by
  simp only [BoundedFormula.exS_def, realize_not, realize_allS, BareFormula.Realize,
    BoundedFormula.realize_not, not_forall, Classical.not_not]

/-- A universally closed bare formula holds in `M` iff its body is realized at all bound number
and set tuples. -/
@[simp] theorem realize_alls {n s : ℕ} (φ : BareFormula L n s) :
    (M ⊨ φ.alls) ↔ ∀ (xs : Fin n → N) (Xs : Fin s → CodedSet M), φ.Realize M xs Xs :=
  BoundedFormula.realize_alls φ

/-- An existentially closed bare formula holds in `M` iff its body is realized at some bound number
and set tuples. -/
@[simp] theorem realize_exs {n s : ℕ} (φ : BareFormula L n s) :
    (M ⊨ φ.exs) ↔ ∃ (xs : Fin n → N) (Xs : Fin s → CodedSet M), φ.Realize M xs Xs :=
  BoundedFormula.realize_exs φ

end Sentence

/-- A model of a second-order theory `T` satisfies every sentence in `T`. -/
class Theory.Model {L : FirstOrder.Language.{u, v}} {N : Type w} [L.Structure N]
    (M : Model N) (T : Theory L) : Prop where
  /-- Every sentence in `T` is realized in `M`. -/
  realize_of_mem : ∀ φ ∈ T, Sentence.Realize M φ

@[inherit_doc Theory.Model]
scoped infixl:51 " ⊨ " => TauCeti.SecondOrder.Theory.Model

namespace Theory

variable {L : FirstOrder.Language.{u, v}} {N : Type w} [L.Structure N]

/-- A model satisfies a theory `T` iff it satisfies every sentence in `T`. -/
@[simp default - 10]
theorem model_iff (M : SecondOrder.Model N) (T : Theory L) : M ⊨ T ↔ ∀ φ ∈ T, M ⊨ φ :=
  ⟨fun h => h.realize_of_mem, fun h => ⟨h⟩⟩

theorem realize_sentence_of_mem {M : SecondOrder.Model N} (T : Theory L) [M ⊨ T]
    {φ : Sentence L} (h : φ ∈ T) : M ⊨ φ :=
  Theory.Model.realize_of_mem φ h

/-- Every model trivially satisfies the empty theory `∅`. -/
instance model_empty (M : SecondOrder.Model N) : M ⊨ (∅ : Theory L) :=
  ⟨fun _ h => absurd h (Set.notMem_empty _)⟩

@[simp] theorem model_union_iff (M : SecondOrder.Model N) (T T' : Theory L) :
    M ⊨ T ∪ T' ↔ M ⊨ T ∧ M ⊨ T' := by
  simp only [model_iff, Set.mem_union]
  exact ⟨fun h => ⟨fun φ hφ => h φ (Or.inl hφ), fun φ hφ => h φ (Or.inr hφ)⟩,
    fun ⟨h₁, h₂⟩ φ hφ => hφ.elim (h₁ φ) (h₂ φ)⟩

@[simp] theorem model_singleton_iff (M : SecondOrder.Model N) (φ : Sentence L) :
    M ⊨ ({φ} : Theory L) ↔ M ⊨ φ := by
  simp [model_iff]

theorem model_insert_iff (M : SecondOrder.Model N) (φ : Sentence L) (T : Theory L) :
    M ⊨ insert φ T ↔ M ⊨ φ ∧ M ⊨ T := by
  rw [Set.insert_eq, model_union_iff, model_singleton_iff]

theorem Model.mono {M : SecondOrder.Model N} {T T' : Theory L} (h : M ⊨ T')
    (hs : T ⊆ T') : M ⊨ T :=
  ⟨fun _φ hφ => h.realize_of_mem _ (hs hφ)⟩

theorem Model.union {M : SecondOrder.Model N} {T T' : Theory L} (h : M ⊨ T) (h' : M ⊨ T') :
    M ⊨ T ∪ T' :=
  (model_union_iff M T T').mpr ⟨h, h'⟩

/-- A second-order theory `T` is **satisfiable** if it has an extensional model in minimal
universe `max u v` (matching `FirstOrder.Language.Theory.IsSatisfiable`). -/
def IsSatisfiable (T : Theory L) : Prop :=
  ∃ (N : Type (max u v)) (_ : L.Structure N) (M : SecondOrder.Model N), M ⊨ T

/-- Semantic entailment `T.Entails φ` (mathematically written `T ⊨ φ`) over extensional
second-order models in minimal universe `max u v`
(matching `FirstOrder.Language.Theory.ModelsBoundedFormula`). -/
def Entails (T : Theory L) (φ : Sentence L) : Prop :=
  ∀ (N : Type (max u v)) [L.Structure N] (M : SecondOrder.Model N), M ⊨ T → M ⊨ φ

/-- Semantic theory entailment `T₁.EntailsTheory T₂` (mathematically written `T₁ ⊨ T₂`) over
extensional second-order models in minimal universe `max u v`. -/
def EntailsTheory (T₁ T₂ : Theory L) : Prop :=
  ∀ (N : Type (max u v)) [L.Structure N] (M : SecondOrder.Model N), M ⊨ T₁ → M ⊨ T₂

theorem isSatisfiable_def {T : Theory L} :
    T.IsSatisfiable ↔
      ∃ (N : Type (max u v)) (_ : L.Structure N) (M : SecondOrder.Model N), M ⊨ T :=
  (Iff.rfl)

/-- A second-order theory `T` is finitely satisfiable if every finite subset of `T` has an
extensional model. -/
def IsFinitelySatisfiable (T : Theory L) : Prop :=
  ∀ T₀ : Finset (Sentence L), (T₀ : Theory L) ⊆ T → IsSatisfiable (T₀ : Theory L)

theorem isFinitelySatisfiable_def {T : Theory L} :
    T.IsFinitelySatisfiable ↔
      ∀ T₀ : Finset (Sentence L), (T₀ : Theory L) ⊆ T → IsSatisfiable (T₀ : Theory L) :=
  (Iff.rfl)

theorem entails_def {T : Theory L} {φ : Sentence L} :
    T.Entails φ ↔
      ∀ (N : Type (max u v)) [L.Structure N] (M : SecondOrder.Model N), M ⊨ T → M ⊨ φ :=
  (Iff.rfl)

theorem entailsTheory_def {T₁ T₂ : Theory L} :
    T₁.EntailsTheory T₂ ↔
      ∀ (N : Type (max u v)) [L.Structure N] (M : SecondOrder.Model N), M ⊨ T₁ → M ⊨ T₂ :=
  (Iff.rfl)

/-- The empty second-order theory is satisfiable (witnessed by a one-element model). -/
theorem isSatisfiable_empty (L : FirstOrder.Language.{u, v}) : IsSatisfiable (∅ : Theory L) :=
  letI : L.Structure PUnit.{max u v + 1} := FirstOrder.Language.Inhabited.trivialStructure (L := L)
  ⟨PUnit.{max u v + 1}, inferInstance,
    { sets := {Set.univ}, nonempty_sets := ⟨Set.univ, Set.mem_singleton _⟩ }, model_empty _⟩

/-- Every subtheory of a satisfiable theory is satisfiable. -/
theorem IsSatisfiable.mono {T T' : Theory L} (h : T'.IsSatisfiable) (hs : T ⊆ T') :
    T.IsSatisfiable :=
  let ⟨N, inst, M, hM⟩ := h
  ⟨N, inst, M, hM.mono hs⟩

/-- `T.Entails φ` holds iff `insert (∼φ) T` has no extensional model in universe `max u v`. -/
theorem entails_iff_not_isSatisfiable (T : Theory L) (φ : Sentence L) :
    T.Entails φ ↔ ¬ (insert (∼φ) T).IsSatisfiable := by
  simp only [Entails, IsSatisfiable, Theory.model_insert_iff, Sentence.realize_not, not_exists,
    not_and]
  constructor
  · intro h N inst M hneg hT
    exact hneg (h N M hT)
  · intro h N inst M hT
    by_contra hneg
    exact h N inst M hneg hT

/-- A theory semantically entails each of its own sentences. -/
theorem entails_of_mem {T : Theory L} {φ : Sentence L} (hφ : φ ∈ T) : T.Entails φ :=
  fun _ _ _ hM => hM.realize_of_mem φ hφ

/-- Semantic entailment is monotone in the theory: if `T ⊆ T'` and `T.Entails φ`, then
`T'.Entails φ`. -/
theorem Entails.mono {T T' : Theory L} {φ : Sentence L} (h : T.Entails φ) (hs : T ⊆ T') :
    T'.Entails φ :=
  fun N _ M hM => h N M (hM.mono hs)

/-- Semantic modus ponens for `Theory.Entails`. -/
theorem Entails.mp {T : Theory L} {φ ψ : Sentence L} (h₁ : T.Entails (φ ⟹ ψ))
    (h₂ : T.Entails φ) : T.Entails ψ :=
  fun N _ M hM => Sentence.realize_imp.mp (h₁ N M hM) (h₂ N M hM)

/-- `T₁.EntailsTheory T₂` holds iff `T₁.Entails φ` for every `φ ∈ T₂`. -/
theorem entailsTheory_iff {T₁ T₂ : Theory L} :
    T₁.EntailsTheory T₂ ↔ ∀ φ ∈ T₂, T₁.Entails φ := by
  refine ⟨fun h φ hφ N _ M hM => (h N M hM).realize_of_mem φ hφ,
    fun h N _ M hM => ⟨fun φ hφ => h φ hφ N M hM⟩⟩

/-- Semantic theory entailment is reflexive. -/
theorem EntailsTheory.refl (T : Theory L) : T.EntailsTheory T :=
  fun _ _ _ hM => hM

/-- Semantic theory entailment is transitive. -/
theorem EntailsTheory.trans {T₁ T₂ T₃ : Theory L} (h₁₂ : T₁.EntailsTheory T₂)
    (h₂₃ : T₂.EntailsTheory T₃) : T₁.EntailsTheory T₃ :=
  fun N _ M hM => h₂₃ N M (h₁₂ N M hM)

/-- A theory semantically entails every subtheory of itself. -/
theorem EntailsTheory.of_subset {T₁ T₂ : Theory L} (hs : T₂ ⊆ T₁) : T₁.EntailsTheory T₂ :=
  fun _ _ _ hM => hM.mono hs

/-- If `T₁.EntailsTheory T₂` and `T₂.Entails φ`, then `T₁.Entails φ`. -/
theorem Entails.of_entailsTheory {T₁ T₂ : Theory L} {φ : Sentence L}
    (h₁₂ : T₁.EntailsTheory T₂) (hφ : T₂.Entails φ) : T₁.Entails φ :=
  fun N _ M hM => hφ N M (h₁₂ N M hM)

end Theory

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
  map_bareFormula : ∀ {n s : ℕ} (φ : BareFormula L n s) (xs : Fin n → N₁)
      (Xs : Fin s → CodedSet M₁),
    φ.Realize M₂ (toFunN ∘ xs) (toFunS ∘ Xs) ↔ φ.Realize M₁ xs Xs

attribute [simp] ElementaryEmbedding.map_bareFormula

namespace ElementaryEmbedding

variable {L : FirstOrder.Language.{u, v}}
  {N₁ : Type w₁} {N₂ : Type w₂} [L.Structure N₁] [L.Structure N₂]
  {M₁ : Model N₁} {M₂ : Model N₂}

private theorem snoc_append {α : Type*} {a b : ℕ} (u : Fin a → α) (w : Fin b → α) (x : α) :
    Fin.snoc (Fin.append u w) x = Fin.append u (Fin.snoc w x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    simpa [Fin.natAdd_last] using (Fin.append_right u (Fin.snoc w x) (Fin.last b)).symm
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun p => ?_) (fun q => ?_) j
    · simp [Fin.castSucc_castAdd]
    · rw [Fin.castSucc_natAdd, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

private def toBareFormulaAux (k l : ℕ) :
    {n s : ℕ} → BoundedFormula L (Fin k) (Fin l) n s → BareFormula L (k + n) (l + s)
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ =>
    .equal (t₁.relabel (Sum.inr ∘ finSumFinEquiv)) (t₂.relabel (Sum.inr ∘ finSumFinEquiv))
  | _, _, .rel R ts =>
    .rel R fun i => (ts i).relabel (Sum.inr ∘ finSumFinEquiv)
  | _, _, .mem t X =>
    .mem (t.relabel (Sum.inr ∘ finSumFinEquiv)) (Sum.inr (finSumFinEquiv X))
  | _, _, .imp φ ψ => .imp (toBareFormulaAux k l φ) (toBareFormulaAux k l ψ)
  | _, _, .allN φ => .allN (toBareFormulaAux k l φ)
  | _, _, .allS φ => .allS (toBareFormulaAux k l φ)

private theorem realize_toBareFormulaAux {k l n s : ℕ} {M : Model N₁}
    (v : Fin k → N₁) (xs : Fin n → N₁) (V : Fin l → CodedSet M) (Xs : Fin s → CodedSet M)
    (φ : BoundedFormula L (Fin k) (Fin l) n s) :
    (toBareFormulaAux k l φ).Realize M (Fin.append v xs) (Fin.append V Xs) ↔
      φ.Realize M v xs V Xs := by
  induction φ with
  | falsum => simp [toBareFormulaAux, BareFormula.Realize]
  | equal t₁ t₂ =>
    simp [toBareFormulaAux, BareFormula.Realize, Term.realize_relabel, ← Function.comp_assoc,
      Fin.append_comp_finSumFinEquiv]
  | rel R ts =>
    simp [toBareFormulaAux, BareFormula.Realize, Term.realize_relabel, ← Function.comp_assoc,
      Fin.append_comp_finSumFinEquiv]
  | mem t X =>
    have hX : Fin.append V Xs (finSumFinEquiv X) = Sum.elim V Xs X :=
      congrFun (Fin.append_comp_finSumFinEquiv V Xs) X
    simp [toBareFormulaAux, BareFormula.Realize, Term.realize_relabel, hX, ← Function.comp_assoc,
      Fin.append_comp_finSumFinEquiv]
  | imp φ ψ ih₁ ih₂ =>
    simp [toBareFormulaAux, BareFormula.Realize, ih₁, ih₂]
  | allN φ ih =>
    simp only [toBareFormulaAux, BareFormula.Realize, BoundedFormula.realize_allN]
    exact forall_congr' fun x => by
      rw [snoc_append]
      exact ih (Fin.snoc xs x) Xs
  | allS φ ih =>
    simp only [toBareFormulaAux, BareFormula.Realize, BoundedFormula.realize_allS]
    exact forall_congr' fun X => by
      rw [snoc_append]
      exact ih xs (Fin.snoc Xs X)

private theorem relabel_restrictVarLeft {α β γ : Type*} [DecidableEq α]
    (t : L.Term (α ⊕ γ)) (f : t.varFinsetLeft → β) (g : β → α)
    (h : ∀ x, g (f x) = x.val) :
    (t.restrictVarLeft f).relabel (Sum.map g id) = t := by
  induction t with
  | var a =>
    cases a with
    | inl a =>
      simp only [Term.restrictVarLeft, Term.relabel, Sum.map_inl]
      exact congrArg (Term.var ∘ Sum.inl) (h ⟨a, by simp [Term.varFinsetLeft]⟩)
    | inr c => simp [Term.restrictVarLeft]
  | func fn ts ih =>
    simp only [Term.restrictVarLeft, Term.relabel]
    congr 1
    funext i
    exact ih i _ fun x => h _

private theorem exists_relabel_fin {α : Type u'} {β : Type v'} {n s : ℕ}
    (φ : BoundedFormula L α β n s) :
    ∃ (k l : ℕ) (f : Fin k → α) (g : Fin l → β) (ψ : BoundedFormula L (Fin k) (Fin l) n s),
      φ = ψ.relabel f g := by
  classical
  induction φ with
  | falsum => exact ⟨0, 0, Fin.elim0, Fin.elim0, .falsum, by simp⟩
  | equal t₁ t₂ =>
    let S := t₁.varFinsetLeft ∪ t₂.varFinsetLeft
    let e := S.equivFin
    refine ⟨S.card, 0, fun i => (e.symm i).val, Fin.elim0,
      .equal (t₁.restrictVarLeft fun x => e ⟨x.val, Finset.mem_union_left _ x.property⟩)
        (t₂.restrictVarLeft fun x => e ⟨x.val, Finset.mem_union_right _ x.property⟩), ?_⟩
    simp only [BoundedFormula.relabel_equal]
    congr 1 <;> exact (relabel_restrictVarLeft _ _ _ fun x => by simp).symm
  | rel R ts =>
    let S := Finset.univ.biUnion fun i => (ts i).varFinsetLeft
    let e := S.equivFin
    refine ⟨S.card, 0, fun i => (e.symm i).val, Fin.elim0,
      .rel R fun i => (ts i).restrictVarLeft fun x =>
        e ⟨x.val, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, x.property⟩⟩, ?_⟩
    simp only [BoundedFormula.relabel_rel]
    exact congrArg (BoundedFormula.rel R)
      (funext fun i => (relabel_restrictVarLeft _ _ _ fun x => by simp).symm)
  | mem t X =>
    let e := t.varFinsetLeft.equivFin
    have ht : (t.restrictVarLeft e).relabel (Sum.map (fun i => (e.symm i).val) id) = t :=
      relabel_restrictVarLeft _ _ _ fun x => by simp
    cases X with
    | inl b => exact ⟨_, 1, fun i => (e.symm i).val, fun _ => b,
        .mem (t.restrictVarLeft e) (.inl 0), by simp [ht]⟩
    | inr j => exact ⟨_, 0, fun i => (e.symm i).val, Fin.elim0,
        .mem (t.restrictVarLeft e) (.inr j), by simp [ht]⟩
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨k₁, l₁, f₁, g₁, ψ₁, rfl⟩ := ih₁
    obtain ⟨k₂, l₂, f₂, g₂, ψ₂, rfl⟩ := ih₂
    refine ⟨k₁ + k₂, l₁ + l₂, Fin.append f₁ f₂, Fin.append g₁ g₂,
      .imp (ψ₁.relabel (Fin.castAdd k₂) (Fin.castAdd l₂))
        (ψ₂.relabel (Fin.natAdd k₁) (Fin.natAdd l₁)), ?_⟩
    simp only [BoundedFormula.relabel_imp, BoundedFormula.relabel_comp,
      show Fin.append f₁ f₂ ∘ Fin.castAdd k₂ = f₁ from funext (Fin.append_left f₁ f₂),
      show Fin.append f₁ f₂ ∘ Fin.natAdd k₁ = f₂ from funext (Fin.append_right f₁ f₂),
      show Fin.append g₁ g₂ ∘ Fin.castAdd l₂ = g₁ from funext (Fin.append_left g₁ g₂),
      show Fin.append g₁ g₂ ∘ Fin.natAdd l₁ = g₂ from funext (Fin.append_right g₁ g₂)]
  | allN _ ih => obtain ⟨k, l, f, g, ψ, rfl⟩ := ih; exact ⟨k, l, f, g, .allN ψ, by simp⟩
  | allS _ ih => obtain ⟨k, l, f, g, ψ, rfl⟩ := ih; exact ⟨k, l, f, g, .allS ψ, by simp⟩

/-- An elementary embedding preserves and reflects every bounded formula with arbitrary free
variables. -/
@[simp]
theorem map_boundedFormula (e : ElementaryEmbedding L M₁ M₂) {α : Type u'} {β : Type v'}
    {n s : ℕ} (φ : BoundedFormula L α β n s) (v : α → N₁) (xs : Fin n → N₁)
    (V : β → CodedSet M₁) (Xs : Fin s → CodedSet M₁) :
    φ.Realize M₂ (e.toFunN ∘ v) (e.toFunN ∘ xs) (e.toFunS ∘ V) (e.toFunS ∘ Xs) ↔
      φ.Realize M₁ v xs V Xs := by
  obtain ⟨k, l, f, g, ψ, rfl⟩ := exists_relabel_fin φ
  rw [BoundedFormula.realize_relabel, BoundedFormula.realize_relabel,
    ← realize_toBareFormulaAux, ← realize_toBareFormulaAux,
    Function.comp_assoc, Function.comp_assoc, ← Fin.comp_append, ← Fin.comp_append]
  exact e.map_bareFormula (toBareFormulaAux k l ψ) (Fin.append (v ∘ f) xs) (Fin.append (V ∘ g) Xs)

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
@[simp]
theorem map_mem (e : ElementaryEmbedding L M₁ M₂) (x : N₁) (X : CodedSet M₁) :
    e.toFunN x ∈ e.toFunS X ↔ x ∈ X := by
  simpa [BareFormula.Realize] using
    e.map_bareFormula (BoundedFormula.mem (&0) (.inr 0) : BareFormula L 1 1) ![x] ![X]

/-- An elementary embedding commutes with the interpretation of every function symbol of `L`. -/
@[simp]
theorem map_fun (e : ElementaryEmbedding L M₁ M₂) {l : ℕ} (f : L.Functions l)
    (xs : Fin l → N₁) :
    e.toFunN (FirstOrder.Language.Structure.funMap (L := L) f xs) =
      FirstOrder.Language.Structure.funMap (L := L) f (e.toFunN ∘ xs) := by
  have h := e.map_bareFormula
    ((.equal (.func f fun i => &(i.castSucc)) &(Fin.last l)) : BareFormula L (l + 1) 0)
    (Fin.snoc xs (FirstOrder.Language.Structure.funMap (L := L) f xs)) Fin.elim0
  simp only [BareFormula.Realize, BoundedFormula.realize_equal, Term.realize_func,
    Term.realize_var, Sum.elim_inr, Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last,
    eq_self, iff_true] at h
  exact h.symm

/-- An elementary embedding preserves and reflects every relation symbol of `L`. -/
@[simp]
theorem map_rel (e : ElementaryEmbedding L M₁ M₂) {l : ℕ} (R : L.Relations l)
    (xs : Fin l → N₁) :
    FirstOrder.Language.Structure.RelMap (L := L) R (e.toFunN ∘ xs) ↔
      FirstOrder.Language.Structure.RelMap (L := L) R xs := by
  simpa [BareFormula.Realize, Function.comp_def] using
    e.map_bareFormula (.rel R (fun i => &i) : BareFormula L l 0) xs Fin.elim0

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
  map_bareFormula _ _ _ := Iff.rfl

@[simp]
theorem refl_toFunN (M : Model N₁) : (refl (L := L) M).toFunN = id :=
  (rfl)

@[simp]
theorem refl_toFunS (M : Model N₁) : (refl (L := L) M).toFunS = id :=
  (rfl)

/-- Composition of elementary embeddings between second-order models. -/
def comp {N₃ : Type*} [L.Structure N₃] {M₃ : Model N₃}
    (e₂ : ElementaryEmbedding L M₂ M₃) (e₁ : ElementaryEmbedding L M₁ M₂) :
    ElementaryEmbedding L M₁ M₃ where
  toFunN := e₂.toFunN ∘ e₁.toFunN
  toFunS := e₂.toFunS ∘ e₁.toFunS
  map_bareFormula φ xs Xs := by
    simpa only [Function.comp_assoc] using
      (e₂.map_bareFormula φ (e₁.toFunN ∘ xs) (e₁.toFunS ∘ Xs)).trans
        (e₁.map_bareFormula φ xs Xs)

@[simp]
theorem comp_toFunN {N₃ : Type*} [L.Structure N₃] {M₃ : Model N₃}
    (e₂ : ElementaryEmbedding L M₂ M₃) (e₁ : ElementaryEmbedding L M₁ M₂) :
    (e₂.comp e₁).toFunN = e₂.toFunN ∘ e₁.toFunN :=
  (rfl)

@[simp]
theorem comp_toFunS {N₃ : Type*} [L.Structure N₃] {M₃ : Model N₃}
    (e₂ : ElementaryEmbedding L M₂ M₃) (e₁ : ElementaryEmbedding L M₁ M₂) :
    (e₂.comp e₁).toFunS = e₂.toFunS ∘ e₁.toFunS :=
  (rfl)

end ElementaryEmbedding

end TauCeti.SecondOrder

namespace FirstOrder.Language

open TauCeti.SecondOrder
open scoped TauCeti.SecondOrder

namespace BoundedFormula

/-- Realizing an embedded first-order bounded formula in `M` agrees with its first-order
realization in the carrier `N`. -/
@[simp] theorem realize_toSecondOrder {L : Language.{u, v}} {α : Type u'} {β : Type v'}
    {N : Type w} [L.Structure N] {M : TauCeti.SecondOrder.Model N} {n s : ℕ}
    {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (φ : L.BoundedFormula α n) :
    (φ.toSecondOrder (β := β) (s := s)).Realize M v xs V Xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => simp [FirstOrder.Language.BoundedFormula.Realize]
  | equal => simp [FirstOrder.Language.BoundedFormula.Realize]
  | rel => simp [FirstOrder.Language.BoundedFormula.Realize]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih => simp [ih]

end BoundedFormula

namespace Formula

/-- Realizing an embedded first-order formula in `M` agrees with its first-order realization
in `N`. -/
theorem realize_toSecondOrder {L : Language.{u, v}} {α : Type u'} {β : Type v'}
    {N : Type w} [L.Structure N] {M : TauCeti.SecondOrder.Model N}
    {v : α → N} {V : β → CodedSet M} (φ : L.Formula α) :
    (φ.toSecondOrder (β := β) (s := 0)).Realize M v Fin.elim0 V Fin.elim0 ↔ φ.Realize v := by
  rw [BoundedFormula.realize_toSecondOrder, Formula.Realize,
    Subsingleton.elim (Fin.elim0 : Fin 0 → N) default]

end Formula

namespace Sentence

/-- A second-order model `M` over `N` satisfies `φ.toSecondOrder` iff `N ⊨ φ`. -/
@[simp] theorem realize_toSecondOrder {L : Language.{u, v}} {N : Type w} [L.Structure N]
    {M : TauCeti.SecondOrder.Model N} (φ : L.Sentence) :
    M ⊨ φ.toSecondOrder ↔ N ⊨ φ := by
  rw [TauCeti.SecondOrder.Sentence.realize_def, BoundedFormula.realize_toSecondOrder,
    Sentence.Realize, Formula.Realize,
    Subsingleton.elim (Empty.elim : Empty → N) default,
    Subsingleton.elim (Fin.elim0 : Fin 0 → N) default]

end Sentence

namespace Theory

/-- A second-order model `M` over `N` satisfies `T.toSecondOrder` iff `N ⊨ T`. -/
@[simp] theorem model_toSecondOrder_iff {L : Language.{u, v}} {N : Type w} [L.Structure N]
    (M : TauCeti.SecondOrder.Model N) (T : L.Theory) :
    M ⊨ T.toSecondOrder ↔ N ⊨ T := by
  simp [TauCeti.SecondOrder.Theory.model_iff, Theory.model_iff]

end Theory

namespace LHom

variable {L : Language.{u, v}} {L' : Language.{u', v'}}

/-- Along an expansion `g.IsExpansionOn N`, the image of a second-order bounded formula under `g`
is realized iff the original formula is realized. -/
@[simp] theorem realize_onSecondOrderBoundedFormula (g : L →ᴸ L') {α β : Type*}
    {N : Type w} [L.Structure N] [L'.Structure N] [g.IsExpansionOn N]
    {M : TauCeti.SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (φ : TauCeti.SecondOrder.BoundedFormula L α β n s) :
    (g.onSecondOrderBoundedFormula φ).Realize M v xs V Xs ↔ φ.Realize M v xs V Xs := by
  induction φ with
  | falsum => simp
  | equal => simp [LHom.realize_onTerm]
  | rel => simp [LHom.realize_onTerm, Function.comp_def, LHom.map_onRelation]
  | mem => simp [LHom.realize_onTerm]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | allN _ ih => simp [ih]
  | allS _ ih => simp [ih]

/-- Along an expansion `g.IsExpansionOn N`, a model `M` satisfies `g.onSecondOrderBoundedFormula φ`
iff it satisfies `φ`. -/
@[simp] theorem realize_sentence_onSecondOrderBoundedFormula (g : L →ᴸ L') {N : Type w}
    [L.Structure N] [L'.Structure N] [g.IsExpansionOn N] {M : TauCeti.SecondOrder.Model N}
    (φ : TauCeti.SecondOrder.Sentence L) :
    M ⊨ g.onSecondOrderBoundedFormula φ ↔ M ⊨ φ :=
  g.realize_onSecondOrderBoundedFormula φ

/-- Along an expansion `g.IsExpansionOn N`, a model `M` satisfies `g.onSecondOrderTheory T`
iff it satisfies `T`. -/
@[simp] theorem model_onSecondOrderTheory_iff (g : L →ᴸ L') {N : Type w} [L.Structure N]
    [L'.Structure N] [g.IsExpansionOn N] (M : TauCeti.SecondOrder.Model N)
    (T : TauCeti.SecondOrder.Theory L) :
    M ⊨ g.onSecondOrderTheory T ↔ M ⊨ T := by
  simp [TauCeti.SecondOrder.Theory.model_iff]

end LHom

end FirstOrder.Language
