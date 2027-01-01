/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Syntax.FreeVariables
public import Mathlib.ModelTheory.Semantics
import TauCeti.ModelTheory.Semantics
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Extensional semantics for monadic second-order logic

This file defines extensional (Henkin) second-order models `TauCeti.SecondOrder.Model N` pairing a
nonempty first-order carrier `N` with a nonempty collection `sets : Set (Set N)`, the `SetLike`
internal-set wrapper `TauCeti.SecondOrder.CodedSet M`, satisfaction `Realize` for bounded formulas,
bare formulas, sentences, and theories, and semantic satisfiability and entailment.

It also proves structural realization laws for all variable-management combinators and quantifier
closures (including free-variable congruence), together with compatibility with the first-order
embedding `toSecondOrder` and first-order language homomorphisms
`LHom.onSecondOrderBoundedFormula`.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.2.2–I.2.3.
-/

public section

universe u v u' v' u'' v'' w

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

/-- Realizing `wrapQ isEx φ` is existential number quantification when `isEx = true` and
universal number quantification when `isEx = false`. -/
@[simp] theorem realize_wrapQ (isEx : Bool) {n s : ℕ} (φ : BoundedFormula L α β (n + 1) s)
    {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M} :
    (wrapQ isEx φ).Realize M v xs V Xs ↔
      if isEx then ∃ x : N, φ.Realize M v (Fin.snoc xs x) V Xs
      else ∀ x : N, φ.Realize M v (Fin.snoc xs x) V Xs := by
  cases isEx <;> simp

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

/-- Realizing `φ.substBoundN (Fin.snoc (Fin.snoc σ t₁) t₂)` evaluates `φ` with the realizations
of `t₁` and `t₂` appended, in that order, to the realized prefix substitution `σ`. -/
theorem realize_substBoundN_snoc_snoc {m n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (σ : Fin m → L.Term (α ⊕ Fin n)) (t₁ t₂ : L.Term (α ⊕ Fin n))
    (φ : BoundedFormula L α β (m + 2) s) :
    (φ.substBoundN (Fin.snoc (Fin.snoc σ t₁) t₂)).Realize M v xs V Xs ↔
      φ.Realize M v
        (Fin.snoc (Fin.snoc (fun i => (σ i).realize (Sum.elim v xs)) (t₁.realize (Sum.elim v xs)))
          (t₂.realize (Sum.elim v xs)))
        V Xs := by
  rw [realize_substBoundN_snoc]
  exact iff_of_eq (congrArg (fun ys => φ.Realize M v (Fin.snoc ys _) V Xs)
    (Fin.comp_snoc (Term.realize (Sum.elim v xs)) σ t₁))

/-- Exchanging the last two bound number variables exchanges their assigned values. -/
@[simp] theorem realize_swapLast {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} {x y : N}
    (φ : BoundedFormula L α β (n + 2) s) :
    φ.swapLast.Realize M v (Fin.snoc (Fin.snoc xs x) y) V Xs ↔
      φ.Realize M v (Fin.snoc (Fin.snoc xs y) x) V Xs := by
  simp only [swapLast_def, realize_substBoundN_snoc_snoc, Term.realize_var, Function.comp_apply,
    Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]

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

/-- Realizing `φ.insertN p` drops the inserted bound number coordinate `p` via
`Fin.removeNth`. -/
@[simp] theorem realize_insertN {n s : ℕ} {v : α → N} {xs : Fin (n + 1) → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (p : Fin (n + 1))
    (φ : BoundedFormula L α β n s) :
    (φ.insertN p).Realize M v xs V Xs ↔ φ.Realize M v (p.removeNth xs) V Xs := by
  simp only [insertN_def, realize_substBoundN, Function.comp_apply, Term.realize_var,
    Sum.elim_inr]
  rfl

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

/-- A bounded formula has the same realization under free-variable valuations agreeing on
`freeVarN φ` and `freeVarS φ`. -/
theorem realize_congr_freeVars [DecidableEq α] [DecidableEq β] {n s : ℕ}
    {φ : BoundedFormula L α β n s} {v v' : α → N} {V V' : β → CodedSet M}
    {xs : Fin n → N} {Xs : Fin s → CodedSet M}
    (hv : Set.EqOn v v' φ.freeVarN) (hV : Set.EqOn V V' φ.freeVarS) :
    φ.Realize M v xs V Xs ↔ φ.Realize M v' xs V' Xs := by
  induction φ with
  | falsum => simp only [realize_falsum]
  | equal t₁ t₂ =>
    have h₁ : Set.EqOn v v' t₁.varFinsetLeft := fun a ha =>
      hv (by simp [ha])
    have h₂ : Set.EqOn v v' t₂.varFinsetLeft := fun a ha =>
      hv (by simp [ha])
    simp only [realize_equal, Term.realize_congr_varFinsetLeft h₁,
      Term.realize_congr_varFinsetLeft h₂]
  | rel _ ts =>
    simp only [realize_rel]
    exact iff_of_eq (congrArg _ (funext fun i => Term.realize_congr_varFinsetLeft
      (fun a ha => hv (by simp only [freeVarN_rel, Finset.mem_coe, Finset.mem_biUnion,
        Finset.mem_univ, true_and]; exact ⟨i, ha⟩)) xs))
  | mem t X =>
    simp only [freeVarN_mem] at hv
    simp only [realize_mem, Term.realize_congr_varFinsetLeft hv]
    cases X with
    | inl Y => simp [hV (by simp [freeVarS_mem_inl] : Y ∈ _)]
    | inr _ => rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [realize_imp]
    exact imp_congr
      (ih₁ (hv.mono (by simp)) (hV.mono (by simp)))
      (ih₂ (hv.mono (by simp)) (hV.mono (by simp)))
  | allN _ ih =>
    simp only [realize_allN]
    exact forall_congr' fun _ => ih (by simpa using hv) (by simpa using hV)
  | allS _ ih =>
    simp only [realize_allS]
    exact forall_congr' fun _ => ih (by simpa using hv) (by simpa using hV)

end RealizeSimp

end BoundedFormula

/-- Satisfaction of a bare bounded formula (no free variables) in `M`. -/
abbrev BareFormula.Realize {L : FirstOrder.Language.{u, v}} {N : Type w} [L.Structure N]
    {n s : ℕ} (φ : BareFormula L n s) (M : Model N) (xs : Fin n → N)
    (Xs : Fin s → CodedSet M) : Prop :=
  BoundedFormula.Realize φ M Empty.elim xs Empty.elim Xs

/-- Realizing `φ.bindFree` at appended bound valuations `Fin.append v xs` and `Fin.append V Xs`
agrees with realizing `φ` at free valuations `v`, `V` and bound valuations `xs`, `Xs`. -/
@[simp] theorem BoundedFormula.realize_bindFree {L : FirstOrder.Language.{u, v}} {N : Type w}
    [L.Structure N] {M : Model N} {p q n s : ℕ} (φ : BoundedFormula L (Fin p) (Fin q) n s)
    {v : Fin p → N} {xs : Fin n → N} {V : Fin q → CodedSet M} {Xs : Fin s → CodedSet M} :
    φ.bindFree.Realize M (Fin.append v xs) (Fin.append V Xs) ↔ φ.Realize M v xs V Xs := by
  have hterm {m : ℕ} (t : L.Term (Fin p ⊕ Fin m)) (ys : Fin m → N) :
      (t.relabel (Sum.inr ∘ finSumFinEquiv)).realize (Sum.elim Empty.elim (Fin.append v ys)) =
        t.realize (Sum.elim v ys) := by
    rw [Term.realize_relabel]
    congr 1
    exact Fin.append_comp_finSumFinEquiv v ys
  induction φ with
  | falsum => simp [BareFormula.Realize]
  | equal => simp [BareFormula.Realize, hterm]
  | rel => simp [BareFormula.Realize, hterm]
  | mem t X =>
    simp only [bindFree_mem, BareFormula.Realize, realize_mem, hterm, Sum.elim_inr]
    exact iff_of_eq (congrArg (t.realize (Sum.elim v xs) ∈ ·)
      (congrFun (Fin.append_comp_finSumFinEquiv V Xs) X))
  | imp _ _ ih₁ ih₂ =>
    simp only [bindFree_imp, BareFormula.Realize, realize_imp]
    exact imp_congr ih₁ ih₂
  | allN _ ih =>
    simp only [bindFree_allN, BareFormula.Realize, realize_allN]
    exact forall_congr' fun x => by simpa [Fin.append_snoc] using ih (xs := Fin.snoc xs x)
  | allS _ ih =>
    simp only [bindFree_allS, BareFormula.Realize, realize_allS]
    exact forall_congr' fun X => by simpa [Fin.append_snoc] using ih (Xs := Fin.snoc Xs X)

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

/-- Finite satisfiability for second-order theories with Henkin semantics. -/
def IsFinitelySatisfiable (T : Theory L) : Prop :=
  ∀ S : Finset (Sentence L), (S : Theory L) ⊆ T → IsSatisfiable (S : Theory L)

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

theorem isFinitelySatisfiable_def {T : Theory L} :
    T.IsFinitelySatisfiable ↔
      ∀ S : Finset (Sentence L), (S : Theory L) ⊆ T → IsSatisfiable (S : Theory L) :=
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
