/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Sum
public import TauCeti.SetTheory.Forcing.CodedPreorder.Atomic
public import TauCeti.SetTheory.Forcing.PName.Forces

/-!
# Forcing over the ground names is definable over the ground

Let `P` be a preorder of forcing conditions coded in a transitive model `M` of ZF. Formula
forcing `TauCeti.Forcing.PName.Forces` over the canonical ground-name domain
`TauCeti.Forcing.CodedPreorder.groundNames` is defined outside `M`, by recursion on formulas, its
quantifiers ranging over the ground names. This file shows that, for each fixed bounded formula
`φ` of set theory with finitely many free variables, the relation between a condition `p` and
codes in `M` of names `τ` saying that `p` forces `φ(τ)` is definable over `M`
(`TauCeti.Forcing.CodedPreorder.definable_forces`). Hence, for ground names `τ`, the set of
conditions forcing `φ(τ)` is coded in the ground
(`TauCeti.Forcing.CodedPreorder.isCoded_setOf_forces`), and so is the set of conditions forcing
`φ(τ, σ)` for some ground name `σ` (`TauCeti.Forcing.CodedPreorder.isCoded_setOf_exists_forces`).
This is the definability of forcing over the ground, formula by formula: a schema, giving for
each formula a defining formula over `M`, not a single definable forcing relation for all formula
codes.

The proof is by induction on `φ`. The tuples considered list a condition and codes of names for
the variables of `φ`; a tuple belongs to the set defined for `φ` when its entries are name codes,
its first entry is a condition, and that condition forces `φ` at the decoded names.

* The atomic cases are the definability of atomic forcing,
  `TauCeti.Forcing.CodedPreorder.definable_forcesEq` and
  `TauCeti.Forcing.CodedPreorder.definable_forcesMem`.
* At an implication, the quantifier over the strengthenings of a condition is a quantifier over
  the elements `q` of `M` with `⟨q, p⟩` in the code of the order.
* At a universal quantifier, the quantifier over the ground names is a quantifier over the name
  codes in `M`, which are definable over `M`
  (`TauCeti.Forcing.CodedPreorder.definable_isNameCode`).

That the entries of a tuple are name codes is a finite conjunction because the formula has
finitely many free variables; this is why the free variables are indexed by a finite type.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.definable_forces`: over a transitive model of ZF, forcing a
  fixed formula at names coded in the model is definable over the model.
* `TauCeti.Forcing.CodedPreorder.definable_forces_comp`: in particular, forcing a formula without
  bound variables at a condition and name codes read off the entries of a tuple is definable;
  `TauCeti.Forcing.CodedPreorder.definable_forces_pairMemFormula` is the case of `⟨σ, τ⟩ ∈ R`.
* `TauCeti.Forcing.CodedPreorder.forces_preorderTopFormula_iff`: forcing the formula saying that a
  relation is reflexive on a set and transitive, with a greatest element in the set.
* `TauCeti.Forcing.CodedPreorder.isCoded_setOf_forces`: the set of conditions forcing a fixed
  formula at ground names is coded in the ground.
* `TauCeti.Forcing.CodedPreorder.isCoded_setOf_exists_forces`: so is the set of conditions forcing
  it at ground names and some ground name for its last bound variable.
* `TauCeti.Forcing.CodedPreorder.definable_forces_sumElim`: forcing a formula with some of its
  free variables fixed to ground names is definable over the model in the codes of the others.
* `TauCeti.Forcing.CodedPreorder.definable_forces_snoc`: forcing a formula at fixed ground names
  and a varying ground name for its last bound variable is definable over the model in the
  condition and the code of that name.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §3 (the definability of the forcing relation in the ground model, by induction on
  formulas from the atomic case).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14, the forcing
  theorem (Theorem 14.7), whose definability part is proved by induction on formulas.
-/

public section

universe u v w

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet BoundedFormula

variable {M : ZFSet.{u}} {P : CodedPreorder M} {α β : Type*} {n : ℕ}

variable (P) in
/-- The tuples of a condition and codes of names for the variables of `φ` at which the condition
forces `φ`: the entry `none` is a condition `p`, the other entries are name codes, decoding to
ground names `τ`, and `p` forces `φ` at `τ`. -/
private def forcesSet (φ : Language.set.BoundedFormula α n) : Set (Option (α ⊕ Fin n) → M) :=
  {w | ∃ (hc : (w none : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) (τ : α ⊕ Fin n → P.groundNames),
    (∀ i, P.IsNameCode (w (some i)) ∧ P.decodeName (w (some i)) = τ i) ∧
      PName.Forces P.groundNames φ (τ ∘ Sum.inl) (τ ∘ Sum.inr) ⟨w none, hc⟩}

/-- At a tuple of name codes decoding to ground names `τ`, membership in `forcesSet P φ` is forcing
of `φ` at `τ`. -/
private theorem mem_forcesSet_iff {φ : Language.set.BoundedFormula α n}
    {w : Option (α ⊕ Fin n) → M} {τ : α ⊕ Fin n → P.groundNames}
    (hw : ∀ i, P.IsNameCode (w (some i))) (hτ : ∀ i, P.decodeName (w (some i)) = τ i) :
    w ∈ forcesSet P φ ↔ ∃ hc : (w none : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
      PName.Forces P.groundNames φ (τ ∘ Sum.inl) (τ ∘ Sum.inr) ⟨w none, hc⟩ := by
  constructor
  · rintro ⟨hc, τ', h, hF⟩
    obtain rfl : τ' = τ := funext fun i ↦ Subtype.ext ((h i).2.symm.trans (hτ i))
    exact ⟨hc, hF⟩
  · rintro ⟨hc, hF⟩
    exact ⟨hc, τ, fun i ↦ ⟨hw i, hτ i⟩, hF⟩

/-- A tuple with an entry other than `none` that is not a name code is not in `forcesSet P φ`. -/
private theorem notMem_forcesSet {φ : Language.set.BoundedFormula α n}
    {w : Option (α ⊕ Fin n) → M} (hw : ¬∀ i, P.IsNameCode (w (some i))) :
    w ∉ forcesSet P φ :=
  fun ⟨_, _, h, _⟩ ↦ hw fun i ↦ (h i).1

/-- The ground names decoded from a tuple of name codes in `M`. -/
private noncomputable def groundNamesOf {w : β → M} (hw : ∀ i, P.IsNameCode (w i)) :
    β → P.groundNames :=
  fun i ↦ P.groundName (w i) (hw i)

/-- The reindexing appending a variable: the entries of a tuple indexed by `Option (α ⊕ Fin n)`,
followed by one more entry, become a tuple indexed by `Option (α ⊕ Fin (n + 1))`, the extra entry
being the last bound variable. -/
private def snocIndex : Option (α ⊕ Fin (n + 1)) → Option (α ⊕ Fin n) ⊕ Unit :=
  fun j ↦ j.elim (Sum.inl none) <| Sum.elim (fun a ↦ Sum.inl (some (Sum.inl a)))
    (Fin.snoc (fun i ↦ Sum.inl (some (Sum.inr i))) (Sum.inr ()))

/-- Appending to a tuple of name codes, decoding to ground names `τ`, the code `x` of a name, the
tuple obtained belongs to `forcesSet P φ` exactly when its condition forces `φ` at `τ` followed by
the name coded by `x`. -/
private theorem mem_forcesSet_snocIndex_iff {φ : Language.set.BoundedFormula α (n + 1)}
    {w : Option (α ⊕ Fin n) → M} {τ : α ⊕ Fin n → P.groundNames}
    (hw : ∀ i, P.IsNameCode (w (some i))) (hτ : ∀ i, P.decodeName (w (some i)) = τ i) {x : M}
    (hx : P.IsNameCode x) :
    Sum.elim w (fun _ ↦ x) ∘ snocIndex ∈ forcesSet P φ ↔
      ∃ hc : (w none : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), PName.Forces P.groundNames φ
        (τ ∘ Sum.inl) (Fin.snoc (τ ∘ Sum.inr) (P.groundName x hx)) ⟨w none, hc⟩ := by
  have hlast : (Sum.elim w (fun _ ↦ x) ∘ snocIndex) (some (Sum.inr (Fin.last n))) = x := by
    simp [snocIndex]
  have hcast (j : Fin n) :
      (Sum.elim w (fun _ ↦ x) ∘ snocIndex) (some (Sum.inr j.castSucc)) = w (some (Sum.inr j)) := by
    simp [snocIndex]
  refine mem_forcesSet_iff (τ := Sum.elim (τ ∘ Sum.inl)
    (Fin.snoc (τ ∘ Sum.inr) (P.groundName x hx))) ?_ ?_
  · rintro (a | i)
    · exact hw (Sum.inl a)
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [hlast]
        exact hx
      · rw [hcast]
        exact hw (Sum.inr j)
  · rintro (a | i)
    · exact hτ (Sum.inl a)
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [hlast]
        simp
      · rw [hcast]
        simpa using hτ (Sum.inr j)

section Forces

variable {P' : Type v} [Preorder P'] {N : Set (PName.{v, w} P')} {p : P'}

/-- **Forcing `preorderTopFormula`.** A condition `p` forces names `C`, `R` and `T` to satisfy
`TauCeti.Forcing.CodedPreorder.preorderTopFormula`, the quantifiers ranging over the family `N`,
exactly when every strengthening of `p` forcing `σ ∈ C` forces `⟨σ, σ⟩ ∈ R` and `⟨σ, T⟩ ∈ R`, a
strengthening forcing `⟨σ, τ⟩ ∈ R` and `⟨τ, ρ⟩ ∈ R` forces `⟨σ, ρ⟩ ∈ R`, and `p` forces
`T ∈ C`. Here `⟨σ, τ⟩ ∈ R` is `set.pairMemFormula` at `σ`, `τ` and `R`. -/
theorem forces_preorderTopFormula_iff {C R T : N} :
    PName.Forces N preorderTopFormula ![C, R, T] default p ↔
      (∀ σ : N, ∀ q ≤ p, σ.val.ForcesMem C.val q →
        PName.Forces N set.pairMemFormula ![σ, σ, R] default q) ∧
      (∀ σ τ ρ : N, ∀ q ≤ p, PName.Forces N set.pairMemFormula ![σ, τ, R] default q →
        ∀ r ≤ q, PName.Forces N set.pairMemFormula ![τ, ρ, R] default r →
          PName.Forces N set.pairMemFormula ![σ, ρ, R] default r) ∧
      T.val.ForcesMem C.val p ∧
      (∀ σ : N, ∀ q ≤ p, σ.val.ForcesMem C.val q →
        PName.Forces N set.pairMemFormula ![σ, T, R] default q) := by
  simp only [preorderTopFormula, PName.forces_inf, PName.forces_all, PName.forces_imp,
    PName.forces_mem_boundedFormula₂, PName.forces_relabel, Term.toVar_var, Function.comp_apply,
    Matrix.empty_eq (default : Fin 0 → N), Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val, and_assoc]
  refine and_congr ?_ (and_congr ?_ (and_congr Iff.rfl ?_))
  · refine forall₃_congr fun σ q _ ↦ imp_congr_right fun _ ↦ ?_
    exact PName.forces_congr fun | 0 | 1 | 2 => rfl
  · refine forall₄_congr fun σ τ ρ q ↦ forall_congr' fun _ ↦ imp_congr ?_ <|
      forall₂_congr fun r _ ↦ imp_congr ?_ ?_ <;>
    exact PName.forces_congr fun | 0 | 1 | 2 => rfl
  · refine forall₃_congr fun σ q _ ↦ imp_congr_right fun _ ↦ ?_
    exact PName.forces_congr fun | 0 | 1 | 2 => rfl

end Forces

section Ground

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- Over a transitive model of ZF, being a name code, for an entry of a tuple, is definable. -/
private theorem definable_isNameCode_apply (i : β) :
    (Set.univ : Set M).Definable Language.set {w : β → M | P.IsNameCode (w i)} := by
  simpa using (definable_isNameCode (P := P) hM).preimage_comp ![i]

/-- Over a transitive model of ZF, that the entries other than `none` of a tuple are name codes is
definable, when there are finitely many of them. -/
private theorem definable_forall_isNameCode [Finite β] :
    (Set.univ : Set M).Definable Language.set
      {w : Option β → M | ∀ i, P.IsNameCode (w (some i))} := by
  rw [Set.ofPred_forall]
  exact Set.definable_iInter_of_finite fun i ↦ definable_isNameCode_apply hM (some i)

/-- The atomic case of the definability of `forcesSet`: if forcing `φ` at names `τ` is a relation
`R` between the names assigned to two variables `i` and `j`, and `R` is definable over the ground
between names coded in the ground, then `forcesSet P φ` is definable. -/
private theorem definable_forcesSet_of_forces_iff [Finite α] {φ : Language.set.BoundedFormula α n}
    {R : PName.{u + 1, u} P.Cond → PName.{u + 1, u} P.Cond → P.Cond → Prop} (i j : α ⊕ Fin n)
    (hR : (Set.univ : Set M).Definable Language.set {v : Fin 3 → M |
      ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        R (P.decodeName (v 1)) (P.decodeName (v 2)) ⟨v 0, hc⟩})
    (hφ : ∀ (τ : α ⊕ Fin n → P.groundNames) p,
      PName.Forces P.groundNames φ (τ ∘ Sum.inl) (τ ∘ Sum.inr) p ↔ R (τ i) (τ j) p) :
    (Set.univ : Set M).Definable Language.set (forcesSet P φ) := by
  have h := (definable_forall_isNameCode (P := P) hM).inter
    (hR.preimage_comp ![none, some i, some j])
  convert h using 1
  ext w
  by_cases hw : ∀ i, P.IsNameCode (w (some i))
  · rw [mem_forcesSet_iff hw (τ := groundNamesOf hw) fun _ ↦ rfl]
    simp only [hφ]
    exact ⟨fun ⟨hc, h⟩ ↦ ⟨hw, hc, h⟩, fun ⟨_, hc, h⟩ ↦ ⟨hc, h⟩⟩
  · exact iff_of_false (notMem_forcesSet hw) fun h ↦ hw h.1

/-- The case of an implication of the definability of `forcesSet`. -/
private theorem definable_forcesSet_imp [Finite α] {φ ψ : Language.set.BoundedFormula α n}
    (hφ : (Set.univ : Set M).Definable Language.set (forcesSet P φ))
    (hψ : (Set.univ : Set M).Definable Language.set (forcesSet P ψ)) :
    (Set.univ : Set M).Definable Language.set (forcesSet P (φ.imp ψ)) := by
  -- The tuple obtained by replacing the condition by `q`.
  let f : Option (α ⊕ Fin n) → Option (α ⊕ Fin n) ⊕ Unit :=
    fun j ↦ j.elim (Sum.inr ()) fun i ↦ Sum.inl (some i)
  have h : (Set.univ : Set M).Definable Language.set {w : Option (α ⊕ Fin n) → M |
      (∀ i, P.IsNameCode (w (some i))) ∧ (w none : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}) ∧
        ∀ q : M, pair (q : ZFSet.{u}) (w none) ∈ (P.rel : ZFSet.{u}) →
          Sum.elim w (fun _ ↦ q) ∘ f ∈ forcesSet P φ →
            Sum.elim w (fun _ ↦ q) ∘ f ∈ forcesSet P ψ} := by
    refine (definable_forall_isNameCode hM).inter <| (P.definable_mem_carrier none).inter <|
      Set.Definable.ofPred_forall (L := Language.set) ?_
    -- Splitting off the last entry of a tuple and putting it back gives the tuple.
    simp only [show ∀ u : _ ⊕ Unit → M, Sum.elim (u ∘ Sum.inl) (fun _ ↦ u (Sum.inr ())) = u from
      Sum.elim_comp_inl_inr]
    exact (P.definable_pair_mem_rel hM (Sum.inr ()) (Sum.inl none)).ofPred_imp
      ((hφ.preimage_comp f).ofPred_imp (hψ.preimage_comp f))
  convert h using 1
  ext w
  by_cases hw : ∀ i, P.IsNameCode (w (some i))
  · -- Membership of the tuples with condition `q` is forcing at `q`.
    have hq (q : M) {χ : Language.set.BoundedFormula α n} :
        Sum.elim w (fun _ ↦ q) ∘ f ∈ forcesSet P χ ↔
          ∃ hc : (q : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), PName.Forces P.groundNames χ
            (groundNamesOf hw ∘ Sum.inl) (groundNamesOf hw ∘ Sum.inr) ⟨q, hc⟩ :=
      mem_forcesSet_iff hw fun _ ↦ rfl
    simp only [mem_forcesSet_iff hw (τ := groundNamesOf hw) fun _ ↦ rfl, PName.forces_imp,
      Set.mem_ofPred_eq, hq]
    rw [and_iff_right hw]
    -- Strengthenings of the condition are the elements `q` of `M` below it in the order.
    have key (hc : (w none : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) :=
      forall_le_iff_forall_pair_mem_rel hM (p := ⟨w none, hc⟩)
        (Φ := fun r ↦ PName.Forces P.groundNames φ (groundNamesOf hw ∘ Sum.inl)
          (groundNamesOf hw ∘ Sum.inr) r → PName.Forces P.groundNames ψ
            (groundNamesOf hw ∘ Sum.inl) (groundNamesOf hw ∘ Sum.inr) r)
        (Ψ := fun q ↦ (∃ hc : q ∈ (P.carrier : ZFSet.{u}), PName.Forces P.groundNames φ
          (groundNamesOf hw ∘ Sum.inl) (groundNamesOf hw ∘ Sum.inr) ⟨q, hc⟩) →
            ∃ hc : q ∈ (P.carrier : ZFSet.{u}), PName.Forces P.groundNames ψ
              (groundNamesOf hw ∘ Sum.inl) (groundNamesOf hw ∘ Sum.inr) ⟨q, hc⟩) fun r ↦
        ⟨fun h ⟨_, hφ⟩ ↦ ⟨r.mem_carrier, h hφ⟩, fun h hφ ↦ (h ⟨r.mem_carrier, hφ⟩).2⟩
    exact ⟨fun ⟨hc, h⟩ ↦ ⟨hc, (key hc).1 h⟩, fun ⟨hc, h⟩ ↦ ⟨hc, (key hc).2 h⟩⟩
  · exact iff_of_false (notMem_forcesSet hw) fun h ↦ hw h.1

/-- The case of a universal quantifier of the definability of `forcesSet`. -/
private theorem definable_forcesSet_all [Finite α] {φ : Language.set.BoundedFormula α (n + 1)}
    (hφ : (Set.univ : Set M).Definable Language.set (forcesSet P φ)) :
    (Set.univ : Set M).Definable Language.set (forcesSet P φ.all) := by
  have h : (Set.univ : Set M).Definable Language.set {w : Option (α ⊕ Fin n) → M |
      (∀ i, P.IsNameCode (w (some i))) ∧ (w none : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}) ∧
        ∀ x : M, P.IsNameCode x → Sum.elim w (fun _ ↦ x) ∘ snocIndex ∈ forcesSet P φ} := by
    refine (definable_forall_isNameCode hM).inter <| (P.definable_mem_carrier none).inter <|
      Set.Definable.ofPred_forall (L := Language.set) ?_
    -- Splitting off the last entry of a tuple and putting it back gives the tuple.
    simp only [show ∀ u : _ ⊕ Unit → M, Sum.elim (u ∘ Sum.inl) (fun _ ↦ u (Sum.inr ())) = u from
      Sum.elim_comp_inl_inr]
    exact (definable_isNameCode_apply hM (Sum.inr ())).ofPred_imp (hφ.preimage_comp snocIndex)
  convert h using 1
  ext w
  by_cases hw : ∀ i, P.IsNameCode (w (some i))
  · simp only [mem_forcesSet_iff hw (τ := groundNamesOf hw) fun _ ↦ rfl, PName.forces_all,
      Set.mem_ofPred_eq]
    rw [and_iff_right hw]
    -- The quantifier over the ground names is a quantifier over their codes, appended to `w`.
    have hmem (x : M) (hx : P.IsNameCode x) :=
      mem_forcesSet_snocIndex_iff (φ := φ) hw (τ := groundNamesOf hw) (fun _ ↦ rfl) hx
    constructor
    · rintro ⟨hc, hF⟩
      exact ⟨hc, fun x hx ↦ (hmem x hx).2 ⟨hc, forall_groundNames_iff.1 hF x hx⟩⟩
    · rintro ⟨hc, hF⟩
      refine ⟨hc, forall_groundNames_iff.2 fun x hx ↦ ?_⟩
      obtain ⟨_, h⟩ := (hmem x hx).1 (hF x hx)
      exact h
  · exact iff_of_false (notMem_forcesSet hw) fun h ↦ hw h.1

/-- **Forcing is definable over the ground, formula by formula**, in the form of `forcesSet`. -/
private theorem definable_forcesSet [Finite α] (φ : Language.set.BoundedFormula α n) :
    (Set.univ : Set M).Definable Language.set (forcesSet P φ) := by
  induction φ with
  | falsum =>
    convert Set.definable_empty using 1
    ext w
    simp [forcesSet]
  | equal t₁ t₂ =>
    exact definable_forcesSet_of_forces_iff hM t₁.toVar t₂.toVar (definable_forcesEq hM)
      fun τ p ↦ by simp
  | @rel _ l R ts =>
    obtain rfl : l = 2 := by cases R; rfl
    exact definable_forcesSet_of_forces_iff hM (ts 0).toVar (ts 1).toVar (definable_forcesMem hM)
      fun τ p ↦ by simp
  | imp φ ψ ihφ ihψ => exact definable_forcesSet_imp hM ihφ ihψ
  | all φ ih => exact definable_forcesSet_all hM ih

/-- **Forcing over the ground names is definable over the ground.** Let `P` be a preorder coded in
a transitive model `M` of ZF, and `φ` a bounded formula of set theory with `n` bound variables
whose free variables are indexed by a finite type `α`. Consider tuples `w` of elements of `M`
indexed by `Option (α ⊕ Fin n)`, listing a set `w none` and sets for the free and the bound
variables of `φ`. The set of the tuples whose entries other than `none` are name codes, decoding to
ground names `τ`, and whose entry `none` is a condition forcing `φ` at `τ`, the quantifiers ranging
over the ground names, is definable over `M`. -/
theorem definable_forces [Finite α] (φ : Language.set.BoundedFormula α n) :
    (Set.univ : Set M).Definable Language.set {w : Option (α ⊕ Fin n) → M |
      ∃ (hc : (w none : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) (τ : α ⊕ Fin n → P.groundNames),
        (∀ i, P.IsNameCode (w (some i)) ∧ P.decodeName (w (some i)) = τ i) ∧
          PName.Forces P.groundNames φ (τ ∘ Sum.inl) (τ ∘ Sum.inr) ⟨w none, hc⟩} :=
  definable_forcesSet hM φ

/-- Over a transitive model of ZF, forcing a formula `φ` without bound variables at a condition,
where the condition and the codes of the names assigned to the free variables of `φ` are entries
of a tuple `w`, is definable: the entry `w i` is the condition, and the entry `w (f b)` is the code
of the name assigned to the variable `b`. -/
theorem definable_forces_comp [Finite β] (φ : Language.set.Formula β) (i : α) (f : β → α) :
    (Set.univ : Set M).Definable Language.set {w : α → M |
      ∃ (hc : (w i : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) (hw : ∀ b, P.IsNameCode (w (f b))),
        PName.Forces P.groundNames φ (fun b ↦ P.groundName (w (f b)) (hw b)) default
          ⟨w i, hc⟩} := by
  let g : Option (β ⊕ Fin 0) → α := fun o ↦ o.elim i (Sum.elim f Fin.elim0)
  convert (definable_forcesSet (P := P) hM φ).preimage_comp g using 1
  ext w
  -- At name codes in the entries `f b`, membership in `forcesSet` is forcing at the ground names
  -- they code.
  have key (hw : ∀ b, P.IsNameCode (w (f b))) :
      w ∘ g ∈ forcesSet P φ ↔ ∃ hc : (w i : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        PName.Forces P.groundNames φ (fun b ↦ P.groundName (w (f b)) (hw b)) default
          ⟨w i, hc⟩ := by
    rw [mem_forcesSet_iff (τ := Sum.elim (fun b ↦ P.groundName (w (f b)) (hw b)) Fin.elim0)
      (fun | .inl b => hw b | .inr j => j.elim0) (fun | .inl _ => rfl | .inr j => j.elim0)]
    exact exists_congr fun _ ↦ PName.forces_congr fun _ ↦ rfl
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · rintro ⟨hc, hw, hF⟩
    exact (key hw).2 ⟨hc, hF⟩
  · -- The name-code hypothesis gives the codes of the names.
    rintro ⟨hc, τ, hτ, hF⟩
    obtain ⟨hc, hF⟩ := (key fun b ↦ (hτ (.inl b)).1).1 ⟨hc, τ, hτ, hF⟩
    exact ⟨hc, _, hF⟩

/-- Over a transitive model of ZF, forcing `⟨σ, τ⟩ ∈ R` at a condition, where the condition and
codes of `σ`, `τ` and `R` are entries of a tuple, is definable. -/
theorem definable_forces_pairMemFormula (i j k l : α) :
    (Set.univ : Set M).Definable Language.set {w : α → M |
      ∃ (hc : (w i : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) (hj : P.IsNameCode (w j))
        (hk : P.IsNameCode (w k)) (hl : P.IsNameCode (w l)),
        PName.Forces P.groundNames set.pairMemFormula
          ![P.groundName (w j) hj, P.groundName (w k) hk, P.groundName (w l) hl] default
          ⟨w i, hc⟩} := by
  convert definable_forces_comp (P := P) hM set.pairMemFormula i ![j, k, l] using 1
  ext w
  exact ⟨fun ⟨hc, hj, hk, hl, hF⟩ ↦ ⟨hc, fun | 0 => hj | 1 => hk | 2 => hl,
      (PName.forces_congr fun | 0 | 1 | 2 => rfl).1 hF⟩,
    fun ⟨hc, hw, hF⟩ ↦ ⟨hc, hw 0, hw 1, hw 2, (PName.forces_congr fun | 0 | 1 | 2 => rfl).1 hF⟩⟩

/-- **Forcing over the ground names is coded in the ground.** Let `P` be a preorder coded in a
transitive model `M` of ZF, and `φ` a bounded formula of set theory whose free variables are
indexed by a finite type. For ground names `v` and `xs` assigned to the free and the bound
variables of `φ`, the set of conditions forcing `φ`, the quantifiers ranging over the ground names,
is coded in `M`. -/
theorem isCoded_setOf_forces [Finite α] (φ : Language.set.BoundedFormula α n)
    (v : α → P.groundNames) (xs : Fin n → P.groundNames) :
    P.IsCoded {p | PName.Forces P.groundNames φ v xs p} := by
  obtain ⟨c, hc⟩ := exists_isNameCode_decodeName_eq (Sum.elim v xs)
  -- Fix the codes `c` of the names as parameters.
  let F : (Fin 1 → M) → Option (α ⊕ Fin n) → M := fun u j ↦ j.elim (u 0) c
  have hF : (Set.univ : Set M).DefinableMap Language.set F := by
    rintro (_ | i)
    · exact Set.DefinableFun.proj (L := Language.set) (i := 0)
    · exact Language.definableFun_const (L := Language.set) _ (Set.mem_univ (c i))
  refine isCoded_of_definable hM ?_
  convert (definable_forcesSet (P := P) hM φ).preimage_map hF using 1
  ext u
  rw [Set.mem_preimage, mem_forcesSet_iff (w := F u) (τ := Sum.elim v xs) (fun i ↦ (hc i).1)
    fun i ↦ (hc i).2]
  simp [F, Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- **Forcing with fixed parameters is definable over the ground.** Let `P` be a preorder coded in
a transitive model `M` of ZF, and `φ` a formula of set theory whose free variables are split into
parameters, indexed by a finite type `α` and assigned ground names `v`, and variables, indexed by a
finite type `β`. The set of tuples `w` of elements of `M` indexed by `Option β`, whose entries other
than `none` are name codes, decoding to ground names `τ`, and whose entry `none` is a condition
forcing `φ` at `v` and `τ`, the quantifiers ranging over the ground names, is definable over `M`. -/
theorem definable_forces_sumElim [Finite α] [Finite β] (φ : Language.set.Formula (α ⊕ β))
    (v : α → P.groundNames) :
    (Set.univ : Set M).Definable Language.set {w : Option β → M |
      ∃ (hc : (w none : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) (τ : β → P.groundNames),
        (∀ i, P.IsNameCode (w (some i)) ∧ P.decodeName (w (some i)) = τ i) ∧
          PName.Forces P.groundNames φ (Sum.elim v τ) Fin.elim0 ⟨w none, hc⟩} := by
  obtain ⟨c, hc⟩ := exists_isNameCode_decodeName_eq v
  -- Fix the codes `c` of the parameters, keeping the condition and the variables as entries.
  let F : (Option β → M) → Option ((α ⊕ β) ⊕ Fin 0) → M :=
    fun w j ↦ j.elim (w none) (Sum.elim (Sum.elim c (w ∘ some)) Fin.elim0)
  have hF : (Set.univ : Set M).DefinableMap Language.set F := by
    rintro (_ | (a | b) | i)
    · exact Set.DefinableFun.proj (L := Language.set) (i := none)
    · exact Language.definableFun_const (L := Language.set) _ (Set.mem_univ (c a))
    · exact Set.DefinableFun.proj (L := Language.set) (i := some b)
    · exact i.elim0
  convert (definable_forcesSet (P := P) hM φ).preimage_map hF using 1
  ext w
  by_cases hw : ∀ i, P.IsNameCode (w (some i))
  · rw [Set.mem_preimage, mem_forcesSet_iff (w := F w)
      (τ := Sum.elim (Sum.elim v (groundNamesOf hw)) Fin.elim0)
      (by rintro ((a | b) | i); exacts [(hc a).1, hw b, i.elim0])
      (by rintro ((a | b) | i); exacts [(hc a).2, rfl, i.elim0])]
    simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr]
    constructor
    · rintro ⟨hc', τ, hτ, hF⟩
      obtain rfl : τ = groundNamesOf hw := funext fun i ↦ Subtype.ext (hτ i).2.symm
      exact ⟨hc', hF⟩
    · rintro ⟨hc', hF⟩
      exact ⟨hc', groundNamesOf hw, fun i ↦ ⟨hw i, rfl⟩, hF⟩
  · refine iff_of_false (fun ⟨_, _, h, _⟩ ↦ hw fun i ↦ (h i).1) (notMem_forcesSet fun h ↦ ?_)
    exact hw fun b ↦ h (Sum.inl (Sum.inr b))

/-- **Forcing with a varying last name is definable over the ground.** Let `P` be a preorder coded
in a transitive model `M` of ZF, and `φ` a bounded formula of set theory, with `n + 1` bound
variables, whose free variables are indexed by a finite type. For ground names `v` and `xs`
assigned to the free variables and the first `n` bound variables of `φ`, the set of pairs of a
condition and a name code in `M` such that the condition forces `φ` at `v`, `xs` and the ground
name coded by the second entry, the quantifiers ranging over the ground names, is definable over
`M`. -/
theorem definable_forces_snoc [Finite α] (φ : Language.set.BoundedFormula α (n + 1))
    (v : α → P.groundNames) (xs : Fin n → P.groundNames) :
    (Set.univ : Set M).Definable Language.set {w : Fin 2 → M |
      ∃ (hc : (w 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) (hx : P.IsNameCode (w 1)),
        PName.Forces P.groundNames φ v
          (Fin.snoc xs (P.groundName (w 1) hx))
          ⟨w 0, hc⟩} := by
  obtain ⟨c, hc⟩ := exists_isNameCode_decodeName_eq (Sum.elim v xs)
  -- Fix the codes `c` of the names as parameters, the last entry being the code of the last name.
  let F : (Fin 2 → M) → Option (α ⊕ Fin n) ⊕ Unit → M :=
    fun w ↦ Sum.elim (fun j ↦ j.elim (w 0) c) fun _ ↦ w 1
  have hF : (Set.univ : Set M).DefinableMap Language.set F := by
    rintro ((_ | i) | _)
    · exact Set.DefinableFun.proj (L := Language.set) (i := 0)
    · exact Language.definableFun_const (L := Language.set) _ (Set.mem_univ (c i))
    · exact Set.DefinableFun.proj (L := Language.set) (i := 1)
  convert (definable_isNameCode_apply (P := P) hM 1).inter
    (((definable_forcesSet (P := P) hM φ).preimage_comp snocIndex).preimage_map hF) using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨hw, hx, hF⟩
    exact ⟨hx, (mem_forcesSet_snocIndex_iff (φ := φ) (w := fun j ↦ j.elim (w 0) c)
      (fun i ↦ (hc i).1) (fun i ↦ (hc i).2) hx).2 ⟨hw, hF⟩⟩
  · rintro ⟨hx, hF⟩
    obtain ⟨hw, hF⟩ := (mem_forcesSet_snocIndex_iff (φ := φ) (w := fun j ↦ j.elim (w 0) c)
      (fun i ↦ (hc i).1) (fun i ↦ (hc i).2) hx).1 hF
    exact ⟨hw, hx, hF⟩

/-- **Witnessed forcing over the ground names is coded in the ground.** Let `P` be a preorder coded
in a transitive model `M` of ZF, and `φ` a bounded formula of set theory, with `n + 1` bound
variables, whose free variables are indexed by a finite type. For ground names `v` and `xs`
assigned to the free variables and the first `n` bound variables of `φ`, the set of conditions
forcing `φ` at some ground name assigned to the last bound variable, the quantifiers ranging over
the ground names, is coded in `M`. -/
theorem isCoded_setOf_exists_forces [Finite α] (φ : Language.set.BoundedFormula α (n + 1))
    (v : α → P.groundNames) (xs : Fin n → P.groundNames) :
    P.IsCoded {p | ∃ τ, PName.Forces P.groundNames φ v (Fin.snoc xs τ) p} := by
  -- The witness ranges over the codes `x` in `M` of ground names.
  have h : (Set.univ : Set M).Definable Language.set {u : Fin 1 → M | ∃ x : M,
      ∃ (hc : (u 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) (hx : P.IsNameCode x),
        PName.Forces P.groundNames φ v
          (Fin.snoc xs (P.groundName x hx)) ⟨u 0, hc⟩} :=
    Set.Definable.ofPred_exists (L := Language.set) <| by
      simpa using (definable_forces_snoc hM φ v xs).preimage_comp ![Sum.inl 0, Sum.inr ()]
  refine isCoded_of_definable hM ?_
  convert h using 1
  ext u
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hu, hF⟩
    obtain ⟨x, hx, hFx⟩ := exists_groundNames_iff.1 hF
    exact ⟨x, hu, hx, hFx⟩
  · rintro ⟨x, hu, hx, hFx⟩
    exact ⟨hu, exists_groundNames_iff.2 ⟨x, hx, hFx⟩⟩

end Ground

end TauCeti.Forcing.CodedPreorder
