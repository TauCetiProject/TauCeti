/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory
public import TauCeti.ModelTheory.Syntax
public import TauCeti.SetTheory.Forcing.PName.Atomic

/-!
# Forcing formulas of set theory over a family of poset names

Given a preorder `P` of forcing conditions, smaller conditions being stronger, and a set `N` of
poset names, this file defines when a condition `p` forces a bounded formula `φ` of the
first-order language of set theory `FirstOrder.Language.set`, with its free variables assigned
names of `N` by `v` and its bound variables by `xs`. Atomic formulas are forced by the atomic
forcing relations `TauCeti.Forcing.PName.ForcesEq` and `TauCeti.Forcing.PName.ForcesMem`;
falsity is never forced; an implication is forced at `p` when every strengthening of `p` forcing
its hypothesis forces its conclusion; and `∀ x, φ(x)` is forced at `p` when `φ(τ)` is forced at
`p` for every name `τ` of `N`. The quantifiers range over the stated family `N`, not over all
names: the forcing theorem takes `N` to be the names of a ground model.

The relation satisfies the laws on which the forcing theorem rests:

* persistence: a formula forced at `p` is forced at every strengthening of `p`;
* density regularity: a formula is forced at `p` once it is forced densely below `p`;
* the rules for the derived connectives `¬`, `⊓`, `⊔`, `⇔` and `∃` of Mathlib's syntax, the
  existential rule asking for densely available witnesses rather than a single one;
* density of the conditions deciding a formula;
* substitution of names forced to be equal.

Forcing also commutes with Mathlib's syntactic operations on bounded formulas: relabelling of
variables (`BoundedFormula.relabel`), lifting of bound variables (`BoundedFormula.liftAt`),
capture-avoiding substitution of terms for free variables (`BoundedFormula.subst`) and restriction
to the free variables that occur (`BoundedFormula.restrictFreeVar`).

The comparison with the Boolean values of formulas over the relabelled names in a completion is
`TauCeti.Forcing.CompletionMap.forces_iff_le_truth`, and the truth lemma, relating forcing to
truth in the extension by a filter meeting suitable dense sets, is
`TauCeti.Forcing.PName.realize_toExtension_iff_exists_forces`.

## Main declarations

* `TauCeti.Forcing.PName.Forces N φ v xs p`: the condition `p` forces `φ`, with its free
  variables assigned by `v` and its bound variables by `xs`, the quantifiers ranging over `N`.
* `TauCeti.Forcing.PName.Forces.mono`, `TauCeti.Forcing.PName.forces_iff_dense`: persistence and
  density regularity.
* `TauCeti.Forcing.PName.forces_relabel`, `TauCeti.Forcing.PName.forces_liftAt`,
  `TauCeti.Forcing.PName.forces_subst` and `TauCeti.Forcing.PName.forces_restrictFreeVar`: forcing
  under relabelling, lifting, substitution and restriction of the free variables.
* `TauCeti.Forcing.PName.forces_not`, `TauCeti.Forcing.PName.forces_inf`,
  `TauCeti.Forcing.PName.forces_sup`, `TauCeti.Forcing.PName.forces_iff`,
  `TauCeti.Forcing.PName.forces_ex`: the rules for the derived connectives.
* `TauCeti.Forcing.PName.isCoinitial_setOf_forces_or_forces_not`: the conditions deciding a
  formula are dense; `TauCeti.Forcing.PName.isCoinitial_setOf_forces_all_or_exists_forces_not`:
  so are the conditions forcing a universal formula or the negation of one of its instances.
* `TauCeti.Forcing.PName.Forces.of_forall_forcesEq`: substitution of names forced to be equal.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §3 (the definition of the forcing relation by recursion on formulas, and its
  persistence, density and connective laws).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14.
* Cameron Freer, `forcing` (Lean 4, https://github.com/cameronfreer/forcing): a formula forcing
  relation `ForcesFormula` whose quantifiers range over a stated family of names.
-/

public section

universe u w

namespace TauCeti.Forcing.PName

open FirstOrder Language BoundedFormula

variable {P : Type u} [Preorder P] (N : Set (PName.{u, w} P)) {α β : Type*} {n : ℕ}

/-- The condition `p` forces the bounded formula `φ` of set theory, with its free variables
assigned names by `v` and its bound variables by `xs`, the quantifiers ranging over the family
`N` of names. Logical equality and membership are forced by atomic forcing, falsity is never
forced, an implication is forced when every strengthening forcing the hypothesis forces the
conclusion, and `∀` is forced when every instance by a name of `N` is forced. -/
def Forces : ∀ {n : ℕ}, Language.set.BoundedFormula α n → (α → N) → (Fin n → N) → P → Prop
  | _, falsum, _, _, _ => False
  | _, equal t₁ t₂, v, xs, p =>
      (Sum.elim v xs t₁.toVar).val.ForcesEq (Sum.elim v xs t₂.toVar).val p
  | _, rel .mem ts, v, xs, p =>
      (Sum.elim v xs (ts 0).toVar).val.ForcesMem (Sum.elim v xs (ts 1).toVar).val p
  | _, imp φ ψ, v, xs, p => ∀ q ≤ p, Forces φ v xs q → Forces ψ v xs q
  | _, all φ, v, xs, p => ∀ τ : N, Forces φ v (Fin.snoc xs τ) p

variable {N} {v : α → N} {xs : Fin n → N} {p q : P}

@[simp]
theorem not_forces_falsum : ¬Forces N (falsum : Language.set.BoundedFormula α n) v xs p := by
  rw [Forces]
  exact id

@[simp]
theorem not_forces_bot : ¬Forces N (⊥ : Language.set.BoundedFormula α n) v xs p :=
  not_forces_falsum

/-- Logical equality is forced by atomic forcing of equality. -/
@[simp]
theorem forces_equal (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    Forces N (equal t₁ t₂) v xs p ↔
      (Sum.elim v xs t₁.toVar).val.ForcesEq (Sum.elim v xs t₂.toVar).val p := by
  rw [Forces]

@[simp]
theorem forces_bdEqual (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    Forces N (t₁.bdEqual t₂) v xs p ↔
      (Sum.elim v xs t₁.toVar).val.ForcesEq (Sum.elim v xs t₂.toVar).val p :=
  forces_equal t₁ t₂

/-- The membership symbol is forced by atomic forcing of membership. -/
@[simp]
theorem forces_rel (R : Language.set.Relations 2) (ts : Fin 2 → Language.set.Term (α ⊕ Fin n)) :
    Forces N (rel R ts) v xs p ↔
      (Sum.elim v xs (ts 0).toVar).val.ForcesMem (Sum.elim v xs (ts 1).toVar).val p := by
  cases R
  rw [Forces]

@[simp]
theorem forces_mem_boundedFormula₂ (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    Forces N (mem.boundedFormula₂ t₁ t₂) v xs p ↔
      (Sum.elim v xs t₁.toVar).val.ForcesMem (Sum.elim v xs t₂.toVar).val p :=
  forces_rel _ _

/-- An implication is forced at `p` when every strengthening of `p` forcing the hypothesis forces
the conclusion. -/
@[simp]
theorem forces_imp (φ ψ : Language.set.BoundedFormula α n) :
    Forces N (φ.imp ψ) v xs p ↔ ∀ q ≤ p, Forces N φ v xs q → Forces N ψ v xs q := by
  rw [Forces]

/-- The universal quantifier is forced when each of its instances by a name of `N` is forced. -/
@[simp]
theorem forces_all (φ : Language.set.BoundedFormula α (n + 1)) :
    Forces N φ.all v xs p ↔ ∀ τ : N, Forces N φ v (Fin.snoc xs τ) p := by
  rw [Forces]

/-- A negation is forced at `p` when no strengthening of `p` forces the negated formula. -/
@[simp]
theorem forces_not (φ : Language.set.BoundedFormula α n) :
    Forces N φ.not v xs p ↔ ∀ q ≤ p, ¬Forces N φ v xs q := by
  simp [BoundedFormula.not]

@[simp]
theorem forces_top : Forces N (⊤ : Language.set.BoundedFormula α n) v xs p := by
  simp [top_def]

/-! ### Syntactic operations on formulas -/

theorem forces_castLE_of_eq {m : ℕ} (h : m = n) {h' : m ≤ n}
    (φ : Language.set.BoundedFormula α m) (v : α → N) (xs : Fin n → N) :
    Forces N (φ.castLE h') v xs p ↔ Forces N φ v (xs ∘ Fin.cast h) p := by
  subst h
  rw [castLE_rfl, Fin.cast_refl, Function.comp_id]

/-- Forcing of a formula is unchanged by a map of terms and relation symbols that preserves the
names assigned to the terms. -/
theorem forces_mapTermRel_id
    {ft : ∀ n, Language.set.Term (α ⊕ Fin n) → Language.set.Term (β ⊕ Fin n)}
    {fr : ∀ n, Language.set.Relations n → Language.set.Relations n}
    (φ : Language.set.BoundedFormula α n) {v : α → N} {v' : β → N} (xs : Fin n → N)
    (h : ∀ (n) (t : Language.set.Term (α ⊕ Fin n)) (xs : Fin n → N),
      Sum.elim v' xs (ft n t).toVar = Sum.elim v xs t.toVar) :
    Forces N (φ.mapTermRel ft fr fun _ ↦ id) v' xs p ↔ Forces N φ v xs p := by
  induction φ generalizing p with
  | falsum => simp only [mapTermRel, not_forces_falsum]
  | equal => simp only [mapTermRel, forces_equal, h]
  | @rel _ l R _ =>
    obtain rfl : l = 2 := by cases R; rfl
    simp only [mapTermRel, forces_rel, h]
  | imp _ _ ih₁ ih₂ => simp only [mapTermRel, forces_imp, ih₁, ih₂]
  | all _ ih => simp only [mapTermRel, forces_all, id, ih]

/-- Forcing of a formula under a map of terms and relation symbols that adds `k` new bound
variables in front, for assignments of free variables that may depend on the names of those new
bound variables. -/
theorem forces_mapTermRel_add_castLE {k : ℕ}
    {ft : ∀ n, Language.set.Term (α ⊕ Fin n) → Language.set.Term (β ⊕ Fin (k + n))}
    {fr : ∀ n, Language.set.Relations n → Language.set.Relations n}
    (φ : Language.set.BoundedFormula α n) (v : ∀ {n}, (Fin (k + n) → N) → α → N) {v' : β → N}
    (xs : Fin (k + n) → N)
    (h : ∀ (n) (t : Language.set.Term (α ⊕ Fin n)) (xs : Fin (k + n) → N),
      Sum.elim v' xs (ft n t).toVar = Sum.elim (v xs) (xs ∘ Fin.natAdd k) t.toVar)
    (hv : ∀ (n) (xs : Fin (k + n) → N) (τ : N), v (n := n + 1) (Fin.snoc xs τ) = v xs) :
    Forces N (φ.mapTermRel ft fr fun _ ↦ castLE (add_assoc _ _ _).symm.le) v' xs p ↔
      Forces N φ (v xs) (xs ∘ Fin.natAdd k) p := by
  induction φ generalizing p with
  | falsum => simp only [mapTermRel, not_forces_falsum]
  | equal => simp only [mapTermRel, forces_equal, h]
  | @rel _ l R _ =>
    obtain rfl : l = 2 := by cases R; rfl
    simp only [mapTermRel, forces_rel, h]
  | imp _ _ ih₁ ih₂ => simp only [mapTermRel, forces_imp, ih₁, ih₂]
  | all _ ih => simp [mapTermRel, ih, hv, Fin.snoc_comp_natAdd]

/-- Forcing of a relabelled formula. -/
@[simp]
theorem forces_relabel {m : ℕ} (g : α → β ⊕ Fin m) (φ : Language.set.BoundedFormula α n)
    (v : β → N) (xs : Fin (m + n) → N) :
    Forces N (φ.relabel g) v xs p ↔
      Forces N φ (Sum.elim v (xs ∘ Fin.castAdd n) ∘ g) (xs ∘ Fin.natAdd m) p :=
  forces_mapTermRel_add_castLE φ (fun {n} xs ↦ Sum.elim v (xs ∘ Fin.castAdd n) ∘ g) xs
    (fun n t xs ↦ by
      rw [Term.toVar_relabel, ← Function.comp_apply (f := Sum.elim v xs), sumElim_comp_relabelAux])
    (fun n xs τ ↦ by simp)

/-- Forcing of a formula whose bound variables from `m` on are raised by `n'`. -/
theorem forces_liftAt {n' m : ℕ} (φ : Language.set.BoundedFormula α n) (v : α → N)
    (xs : Fin (n + n') → N) (hmn : m ≤ n) :
    Forces N (φ.liftAt n' m) v xs p ↔
      Forces N φ v (xs ∘ fun i ↦ if ↑i < m then Fin.castAdd n' i else Fin.addNat i n') p := by
  rw [liftAt]
  induction φ generalizing p with
  | falsum => simp only [mapTermRel, not_forces_falsum]
  | equal =>
    simp only [mapTermRel, Term.liftAt, forces_equal, Term.toVar_relabel, Sum.elim_map,
      Function.comp_id]
  | @rel _ l R _ =>
    obtain rfl : l = 2 := by cases R; rfl
    simp only [mapTermRel, Term.liftAt, forces_rel, Term.toVar_relabel, Sum.elim_map,
      Function.comp_id]
  | imp _ _ ih₁ ih₂ => simp only [mapTermRel, forces_imp, ih₁ _ hmn, ih₂ _ hmn]
  | @all k _ ih =>
    simp only [mapTermRel, forces_all, forces_castLE_of_eq (Nat.add_right_comm k 1 n'),
      ih _ (hmn.trans k.le_succ), snoc_comp_liftAt_index hmn]

/-- Lifting the last bound variable leaves it unused. -/
@[simp]
theorem forces_liftAt_one_self (φ : Language.set.BoundedFormula α n) (v : α → N)
    (xs : Fin (n + 1) → N) :
    Forces N (φ.liftAt 1 n) v xs p ↔ Forces N φ v (xs ∘ Fin.castSucc) p := by
  rw [forces_liftAt φ v xs le_rfl]
  congr! 1
  funext i
  simp [Fin.castSucc]

/-- Forcing of a formula after capture-avoiding substitution of terms for its free variables. -/
@[simp]
theorem forces_subst (φ : Language.set.BoundedFormula α n) (tf : α → Language.set.Term β)
    (v : β → N) (xs : Fin n → N) :
    Forces N (φ.subst tf) v xs p ↔ Forces N φ (fun a ↦ v (tf a).toVar) xs p :=
  forces_mapTermRel_id φ xs fun n t xs ↦ by
    rw [Term.toVar_subst]
    rcases t.toVar with a | i <;> simp

/-- Forcing of a formula restricted to its free variables, renamed by `f`
(`BoundedFormula.restrictFreeVar`), at an assignment `v` agreeing through `f` with the assignment
`v'` of the original formula. -/
theorem forces_restrictFreeVar [DecidableEq α] {φ : Language.set.BoundedFormula α n}
    {f : φ.freeVarFinset → β} {v : β → N} (v' : α → N) (hv : ∀ a, v (f a) = v' a)
    (xs : Fin n → N) :
    Forces N (φ.restrictFreeVar f) v xs p ↔ Forces N φ v' xs p := by
  induction φ generalizing p with
  | falsum => simp only [restrictFreeVar, not_forces_falsum]
  | equal =>
    simp only [restrictFreeVar, forces_equal]
    rw [Term.sumElim_toVar_restrictVarLeft v' (by exact fun _ ↦ hv _),
      Term.sumElim_toVar_restrictVarLeft v' (by exact fun _ ↦ hv _)]
  | @rel _ l R _ =>
    obtain rfl : l = 2 := by cases R; rfl
    simp only [restrictFreeVar, forces_rel]
    rw [Term.sumElim_toVar_restrictVarLeft v' (by exact fun _ ↦ hv _),
      Term.sumElim_toVar_restrictVarLeft v' (by exact fun _ ↦ hv _)]
  | imp _ _ ih₁ ih₂ =>
    simp only [restrictFreeVar, forces_imp]
    exact forall₂_congr fun q _ ↦
      imp_congr (ih₁ (by exact fun _ ↦ hv _) xs) (ih₂ (by exact fun _ ↦ hv _) xs)
  | all _ ih =>
    simp only [restrictFreeVar, forces_all]
    exact forall_congr' fun τ ↦ ih hv _

/-! ### Persistence and density -/

/-- **Persistence.** A formula forced at a condition is forced at every strengthening of it. -/
theorem Forces.mono {φ : Language.set.BoundedFormula α n} (h : Forces N φ v xs p) (hq : q ≤ p) :
    Forces N φ v xs q := by
  induction φ generalizing p q with
  | falsum => exact (not_forces_falsum h).elim
  | equal => exact (forces_equal _ _).mpr (((forces_equal _ _).mp h).mono hq)
  | @rel _ l R _ =>
    obtain rfl : l = 2 := by cases R; rfl
    exact (forces_rel _ _).mpr (((forces_rel _ _).mp h).mono hq)
  | imp _ _ =>
    exact (forces_imp _ _).mpr fun r hr ↦ (forces_imp _ _).mp h r (hr.trans hq)
  | all _ ih => exact (forces_all _).mpr fun τ ↦ ih ((forces_all _).mp h τ) hq

/-- **Density regularity.** A formula is forced at `p` exactly when it is forced densely below
`p`, that is, every strengthening of `p` has a strengthening forcing it. -/
theorem forces_iff_dense {φ : Language.set.BoundedFormula α n} :
    Forces N φ v xs p ↔ ∀ r ≤ p, ∃ q ≤ r, Forces N φ v xs q := by
  refine ⟨fun h r hr ↦ ⟨r, le_rfl, h.mono hr⟩, fun h ↦ ?_⟩
  induction φ generalizing p with
  | falsum =>
    obtain ⟨q, -, hq⟩ := h p le_rfl
    exact (not_forces_falsum hq).elim
  | equal =>
    refine (forces_equal _ _).mpr (forcesEq_iff_dense.mpr fun r hr ↦ ?_)
    obtain ⟨q, hqr, hq⟩ := h r hr
    exact ⟨q, hqr, (forces_equal _ _).mp hq⟩
  | @rel _ l R _ =>
    obtain rfl : l = 2 := by cases R; rfl
    refine (forces_rel _ _).mpr (forcesMem_iff_dense.mpr fun r hr ↦ ?_)
    obtain ⟨q, hqr, hq⟩ := h r hr
    exact ⟨q, hqr, (forces_rel _ _).mp hq⟩
  | imp _ _ _ ihψ =>
    -- Below a strengthening `q` of `p` forcing the hypothesis, the conclusion is forced at every
    -- strengthening of `q` that forces the implication, and these are dense below `q`.
    refine (forces_imp _ _).mpr fun q hqp hφ ↦ ihψ fun r hrq ↦ ?_
    obtain ⟨s, hsr, hs⟩ := h r (hrq.trans hqp)
    exact ⟨s, hsr, (forces_imp _ _).mp hs s le_rfl (hφ.mono (hsr.trans hrq))⟩
  | all _ ih =>
    refine (forces_all _).mpr fun τ ↦ ih fun r hr ↦ ?_
    obtain ⟨q, hqr, hq⟩ := h r hr
    exact ⟨q, hqr, (forces_all _).mp hq τ⟩

/-! ### Negation and decision -/

/-- A condition forcing a formula does not force its negation. -/
theorem Forces.not_forces_not {φ : Language.set.BoundedFormula α n} (h : Forces N φ v xs p) :
    ¬Forces N φ.not v xs p :=
  fun hn ↦ (forces_not φ).mp hn p le_rfl h

/-- A double negation is forced exactly when the formula itself is. -/
theorem forces_not_not (φ : Language.set.BoundedFormula α n) :
    Forces N φ.not.not v xs p ↔ Forces N φ v xs p := by
  simp only [forces_not, not_forall, not_not, exists_prop]
  exact forces_iff_dense.symm

/-- **Density of decision.** The conditions forcing a formula or its negation are dense. -/
theorem isCoinitial_setOf_forces_or_forces_not (φ : Language.set.BoundedFormula α n)
    (v : α → N) (xs : Fin n → N) :
    IsCoinitial {p | Forces N φ v xs p ∨ Forces N φ.not v xs p} := by
  intro p
  by_cases h : ∃ q ≤ p, Forces N φ v xs q
  · obtain ⟨q, hqp, hq⟩ := h
    exact ⟨q, Or.inl hq, hqp⟩
  · push Not at h
    exact ⟨p, Or.inr ((forces_not φ).mpr h), le_rfl⟩

/-- A condition not forcing a formula has a strengthening forcing its negation. -/
theorem exists_le_forces_not_of_not_forces {φ : Language.set.BoundedFormula α n}
    (h : ¬Forces N φ v xs p) : ∃ q ≤ p, Forces N φ.not v xs q := by
  rw [forces_iff_dense] at h
  push Not at h
  obtain ⟨q, hqp, hq⟩ := h
  exact ⟨q, hqp, (forces_not φ).mpr hq⟩

/-- The conditions forcing a universal formula, or the negation of one of its instances by a name
of `N`, are dense. -/
theorem isCoinitial_setOf_forces_all_or_exists_forces_not
    (φ : Language.set.BoundedFormula α (n + 1)) (v : α → N) (xs : Fin n → N) :
    IsCoinitial {p | Forces N φ.all v xs p ∨ ∃ τ : N, Forces N φ.not v (Fin.snoc xs τ) p} := by
  intro p
  by_cases h : Forces N φ.all v xs p
  · exact ⟨p, Or.inl h, le_rfl⟩
  · obtain ⟨τ, hτ⟩ := not_forall.mp (mt (forces_all φ).mpr h)
    obtain ⟨q, hqp, hq⟩ := exists_le_forces_not_of_not_forces hτ
    exact ⟨q, Or.inr ⟨τ, hq⟩, hqp⟩

/-! ### The derived connectives -/

/-- A conjunction is forced exactly when both conjuncts are. -/
@[simp]
theorem forces_inf (φ ψ : Language.set.BoundedFormula α n) :
    Forces N (φ ⊓ ψ) v xs p ↔ Forces N φ v xs p ∧ Forces N ψ v xs p := by
  rw [inf_def, forces_not]
  simp only [forces_imp, forces_not, not_forall, not_not, exists_prop]
  constructor
  · intro h
    -- Every strengthening of `p` has a strengthening forcing both conjuncts.
    have hboth (r : P) (hr : r ≤ p) : ∃ s ≤ r, Forces N φ v xs s ∧ Forces N ψ v xs s := by
      obtain ⟨r', hr'r, hφ, s, hsr', hψ⟩ := h r hr
      exact ⟨s, hsr'.trans hr'r, hφ.mono hsr', hψ⟩
    refine ⟨forces_iff_dense.mpr fun r hr ↦ ?_, forces_iff_dense.mpr fun r hr ↦ ?_⟩
    · obtain ⟨s, hsr, hs, -⟩ := hboth r hr
      exact ⟨s, hsr, hs⟩
    · obtain ⟨s, hsr, -, hs⟩ := hboth r hr
      exact ⟨s, hsr, hs⟩
  · rintro ⟨hφ, hψ⟩ q hq
    exact ⟨q, le_rfl, hφ.mono hq, q, le_rfl, hψ.mono hq⟩

/-- A disjunction is forced at `p` exactly when the conditions forcing one of the disjuncts are
dense below `p`. -/
@[simp]
theorem forces_sup (φ ψ : Language.set.BoundedFormula α n) :
    Forces N (φ ⊔ ψ) v xs p ↔
      ∀ r ≤ p, ∃ q ≤ r, Forces N φ v xs q ∨ Forces N ψ v xs q := by
  rw [sup_def, forces_imp]
  constructor
  · intro h r hr
    by_cases hφ : ∃ q ≤ r, Forces N φ v xs q
    · obtain ⟨q, hqr, hq⟩ := hφ
      exact ⟨q, hqr, Or.inl hq⟩
    · push Not at hφ
      exact ⟨r, le_rfl, Or.inr (h r hr ((forces_not φ).mpr hφ))⟩
  · intro h q hq hnφ
    refine forces_iff_dense.mpr fun r hr ↦ ?_
    obtain ⟨s, hsr, hs | hs⟩ := h r (hr.trans hq)
    · exact ((forces_not φ).mp hnφ s (hsr.trans hr) hs).elim
    · exact ⟨s, hsr, hs⟩

/-- A biconditional is forced at `p` exactly when every strengthening of `p` forces one side
if and only if it forces the other. -/
@[simp]
theorem forces_iff (φ ψ : Language.set.BoundedFormula α n) :
    Forces N (φ.iff ψ) v xs p ↔ ∀ q ≤ p, (Forces N φ v xs q ↔ Forces N ψ v xs q) := by
  simp only [BoundedFormula.iff, forces_inf, forces_imp]
  exact ⟨fun h q hq ↦ ⟨h.1 q hq, h.2 q hq⟩,
    fun h ↦ ⟨fun q hq ↦ (h q hq).mp, fun q hq ↦ (h q hq).mpr⟩⟩

/-- **The existential rule.** `∃ x, φ(x)` is forced at `p` exactly when the conditions forcing
`φ(τ)` for some name `τ` of `N` are dense below `p`. The witness may depend on the condition. -/
@[simp]
theorem forces_ex (φ : Language.set.BoundedFormula α (n + 1)) :
    Forces N φ.ex v xs p ↔ ∀ r ≤ p, ∃ q ≤ r, ∃ τ : N, Forces N φ v (Fin.snoc xs τ) q := by
  simp only [BoundedFormula.ex, forces_not, forces_all, not_forall, not_not, exists_prop]
  exact forall₂_congr fun r _ ↦ ⟨fun ⟨τ, q, hqr, hq⟩ ↦ ⟨q, hqr, τ, hq⟩,
    fun ⟨q, hqr, τ, hq⟩ ↦ ⟨τ, q, hqr, hq⟩⟩

/-! ### Substitution of names forced to be equal -/

/-- Componentwise forced equality of two pairs of assignments, as one assignment of all
variables. -/
private theorem forcesEq_sumElim {v v' : α → N} {xs xs' : Fin n → N}
    (hv : ∀ a, (v a).val.ForcesEq (v' a).val p) (hxs : ∀ i, (xs i).val.ForcesEq (xs' i).val p)
    (x : α ⊕ Fin n) : (Sum.elim v xs x).val.ForcesEq (Sum.elim v' xs' x).val p := by
  cases x with
  | inl a => exact hv a
  | inr i => exact hxs i

/-- Componentwise forced equality of two assignments of bound variables is preserved by extending
both with names forced to be equal. -/
theorem forcesEq_snoc {xs xs' : Fin n → N} {σ σ' : N}
    (hxs : ∀ i, (xs i).val.ForcesEq (xs' i).val p) (hσ : σ.val.ForcesEq σ'.val p)
    (i : Fin (n + 1)) :
    (Fin.snoc (α := fun _ ↦ N) xs σ i).val.ForcesEq (Fin.snoc (α := fun _ ↦ N) xs' σ' i).val p := by
  induction i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using hσ
  | cast i => simpa only [Fin.snoc_castSucc] using hxs i

/-- **Equality substitution.** If `p` forces the names assigned to each variable by two
assignments to be equal, then `p` forces a formula under the second assignment whenever it forces
it under the first. -/
theorem Forces.of_forall_forcesEq {φ : Language.set.BoundedFormula α n} {v' : α → N}
    {xs' : Fin n → N} (h : Forces N φ v xs p) (hv : ∀ a, (v a).val.ForcesEq (v' a).val p)
    (hxs : ∀ i, (xs i).val.ForcesEq (xs' i).val p) : Forces N φ v' xs' p := by
  induction φ generalizing v v' p with
  | falsum => exact (not_forces_falsum h).elim
  | equal =>
    have he := forcesEq_sumElim hv hxs
    rw [forces_equal] at h ⊢
    exact (forcesEq_comm.mp (he _)).trans (h.trans (he _))
  | @rel _ l R _ =>
    obtain rfl : l = 2 := by cases R; rfl
    have he := forcesEq_sumElim hv hxs
    rw [forces_rel] at h ⊢
    exact (h.congr_left (he _)).congr_right (he _)
  | imp _ _ ihφ ihψ =>
    -- The hypothesis is pulled back to the first assignment by symmetry of forced equality.
    refine (forces_imp _ _).mpr fun q hq hφ ↦ ihψ ((forces_imp _ _).mp h q hq ?_)
      (fun a ↦ (hv a).mono hq) fun i ↦ (hxs i).mono hq
    exact ihφ hφ (fun a ↦ forcesEq_comm.mp ((hv a).mono hq))
      fun i ↦ forcesEq_comm.mp ((hxs i).mono hq)
  | all _ ih =>
    exact (forces_all _).mpr fun τ ↦
      ih ((forces_all _).mp h τ) hv (forcesEq_snoc hxs (forcesEq_self _ _))

end TauCeti.Forcing.PName
