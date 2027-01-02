/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.CodedPreorder.Forces
public import TauCeti.SetTheory.Forcing.CodedPreorder.Generic
public import TauCeti.SetTheory.Forcing.PName.Extension

/-!
# The truth lemma for filters generic over a ground

Let `P` be a preorder of forcing conditions coded in a transitive model `M` of ZF, and `G` a
filter of conditions generic over `M`, that is meeting every dense set of conditions coded in `M`
(`TauCeti.Forcing.CodedPreorder.codedDenseSets`). This file proves the **truth lemma** for the
extension of `M` by `G`, whose sets are the valuations at `G` of the ground names
`TauCeti.Forcing.CodedPreorder.groundNames`: for a bounded formula `φ` of set theory with its free
variables assigned ground names `τ`,

`M[G] ⊨ φ(τ[G]) ↔ ∃ p ∈ G, p ⊩ φ(τ)`,

the quantifiers ranging over the extension on the left and over the ground names in the forcing
relation on the right (`TauCeti.Forcing.CodedPreorder.realize_toExtension_iff_exists_forces`).
Over a countable ground, every condition lies in a filter generic over the ground, so a condition
forces a formula exactly when the formula holds in the extension by every filter generic over the
ground containing it (`TauCeti.Forcing.CodedPreorder.forces_iff_forall_realize_toExtension`).

The truth lemma `TauCeti.Forcing.PName.realize_toExtension_iff_exists_forces` holds for every
subname-closed family of names and every filter meeting the *truth tests* of the formula
(`TauCeti.Forcing.PName.truthTests`), which are dense. The ground names are subname-closed, so it
suffices that, over the ground names, the truth tests are coded in the ground
(`TauCeti.Forcing.CodedPreorder.isCoded_of_mem_truthTests`): a filter generic over the ground then
meets them. Definability of forcing needs finitely many free variables, so an arbitrary formula is
first restricted to the free variables occurring in it
(`TauCeti.Forcing.PName.forces_restrictFreeVar`). The truth tests are

* the atomic tests, built from atomic forcing between ground names and between the children of
  ground names, which are coded in the ground by the definability of atomic forcing
  (`TauCeti.Forcing.CodedPreorder.isCoded_memTest`, `TauCeti.Forcing.CodedPreorder.isCoded_eqTest`);
* the sets of conditions deciding a formula, or forcing a universal formula or the negation of one
  of its instances, which are coded in the ground by the definability of forcing formula by
  formula (`TauCeti.Forcing.CodedPreorder.isCoded_setOf_forces`,
  `TauCeti.Forcing.CodedPreorder.isCoded_setOf_exists_forces`).

## Main declarations

* `TauCeti.Forcing.CodedPreorder.isCoded_memTest`, `TauCeti.Forcing.CodedPreorder.isCoded_eqTest`,
  `TauCeti.Forcing.CodedPreorder.isCoded_of_mem_atomicTests`: the atomic tests of the ground names
  are coded in the ground.
* `TauCeti.Forcing.CodedPreorder.isCoded_of_mem_truthTests`: so are the truth tests of a formula.
* `TauCeti.Forcing.CodedPreorder.isGeneric_truthTests`: a filter generic over the ground meets
  them.
* `TauCeti.Forcing.CodedPreorder.realize_toExtension_iff_exists_forces`: the truth lemma for
  filters generic over the ground, and
  `TauCeti.Forcing.CodedPreorder.realize_sumElim_toExtension_iff`: its form for a formula with
  parameters and distinguished variables.
* `TauCeti.Forcing.CodedPreorder.isGeneric_atomicTests`,
  `TauCeti.Forcing.CodedPreorder.mem_mk_val_iff_exists_forcesMem_decodeName_checkCode`: such a
  filter meets the atomic tests, so a ground set belongs to the valuation of a ground name exactly
  when some condition of the filter forces its canonical name into that name.
* `TauCeti.Forcing.CodedPreorder.forces_iff_forall_realize_toExtension`: over a countable ground,
  forcing is truth in every extension by a filter generic over the ground.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §3 (the forcing theorem for a countable transitive model, derived from the
  definability of forcing in the ground model).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14, the forcing
  theorem (Theorem 14.7).
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet BoundedFormula Order

variable {M : ZFSet.{u}} {P : CodedPreorder M} {α : Type*} {n : ℕ}

section Ground

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-! ### The atomic tests are coded in the ground -/

/-- The conditions lying below the condition of a child of the name coded by an element `x` of the
ground, and related to that child by `S`, form a set coded in the ground, as soon as `S`, between a
condition and the name coded by an element of the ground, is definable over the ground. -/
private theorem isCoded_setOf_exists_le_cond {x : ZFSet.{u}} (hx : x ∈ M)
    {S : P.Cond → PName.{u + 1, u} P.Cond → Prop}
    (hS : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), S ⟨v 0, hc⟩ (P.decodeName (v 1))}) :
    P.IsCoded {p | ∃ i, p ≤ (P.decodeName x).cond i ∧ S p ((P.decodeName x).child i)} := by
  -- The children of the name coded by `x` are given by the pairs `⟨σ, a⟩ ∈ x`.
  have hS' : (Set.univ : Set M).Definable Language.set {w : ((Fin 1 ⊕ Unit) ⊕ Unit) ⊕ Unit → M |
      ∃ hc : (w (Sum.inl (Sum.inl (Sum.inl 0))) : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        S ⟨_, hc⟩ (P.decodeName (w (Sum.inl (Sum.inr ()))))} := by
    simpa using hS.preimage_comp ![Sum.inl (Sum.inl (Sum.inl 0)), Sum.inl (Sum.inr ())]
  have h : (Set.univ : Set M).Definable Language.set {v : Fin 1 → M | ∃ σ a : M,
      pair (σ : ZFSet.{u}) a ∈ x ∧ pair (v 0 : ZFSet.{u}) a ∈ (P.rel : ZFSet.{u}) ∧
        ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), S ⟨v 0, hc⟩ (P.decodeName σ)} :=
    Set.Definable.ofPred_const (L := Language.set) (p := fun (v : Fin 1 → M) (X : M) ↦
      ∃ σ a : M, pair (σ : ZFSet.{u}) a ∈ (X : ZFSet.{u}) ∧
        pair (v 0 : ZFSet.{u}) a ∈ (P.rel : ZFSet.{u}) ∧
        ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), S ⟨v 0, hc⟩ (P.decodeName σ))
      (Set.Definable.ofPred_exists (L := Language.set) <|
        Set.Definable.ofPred_exists (L := Language.set) <|
        (hM.definable_pair_mem _ _ _ _).inter <| (P.definable_pair_mem_rel hM _ _).inter hS')
      (Set.mem_univ ⟨x, hx⟩)
  refine isCoded_of_definable hM ?_
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hc, hi⟩
    obtain ⟨σ, a, hσ, hle, hS⟩ := (exists_index_decodeName_iff
      (φ := fun a τ' ↦ (⟨v 0, hc⟩ : P.Cond) ≤ a ∧ S ⟨v 0, hc⟩ τ')).1 hi
    exact ⟨⟨σ, hM.mem_of_pair_mem_left (hM.mem_trans hσ hx)⟩, ⟨a.val, a.val_mem hM⟩, hσ,
      Cond.le_def.1 hle, hc, hS⟩
  · rintro ⟨σ, a, hσ, hrel, hc, hS⟩
    exact ⟨hc, (exists_index_decodeName_iff
      (φ := fun a τ' ↦ (⟨v 0, hc⟩ : P.Cond) ≤ a ∧ S ⟨v 0, hc⟩ τ')).2
      ⟨σ, ⟨a, (P.mem_carrier_of_pair_mem_rel hrel).2⟩, hσ, Cond.le_def.2 hrel, hS⟩⟩

/-- Forced equality with the name coded by an element `x` of the ground, as a relation between a
condition and the name coded by an element of the ground, is definable over the ground. -/
private theorem definable_forcesEq_left {x : ZFSet.{u}} (hx : x ∈ M) :
    (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName x).ForcesEq (P.decodeName (v 1)) ⟨v 0, hc⟩} := by
  have h : (Set.univ : Set M).Definable Language.set {w : Fin 2 ⊕ Unit → M |
      ∃ hc : (w (Sum.inl 0) : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (w (Sum.inr ()))).ForcesEq (P.decodeName (w (Sum.inl 1))) ⟨_, hc⟩} := by
    simpa using (definable_forcesEq (P := P) hM).preimage_comp ![Sum.inl 0, Sum.inr (), Sum.inl 1]
  exact Set.Definable.ofPred_const (L := Language.set) (p := fun (v : Fin 2 → M) (X : M) ↦
    ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
      (P.decodeName X).ForcesEq (P.decodeName (v 1)) ⟨v 0, hc⟩) h (Set.mem_univ ⟨x, hx⟩)

/-- That no strengthening of a condition forces the name coded by an element of the ground to
belong to the name coded by an element `y` of the ground, as a relation between the condition and
the first element, is definable over the ground. -/
private theorem definable_forall_le_not_forcesMem {y : ZFSet.{u}} (hy : y ∈ M) :
    (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        ∀ q ≤ (⟨v 0, hc⟩ : P.Cond), ¬(P.decodeName (v 1)).ForcesMem (P.decodeName y) q} := by
  -- Forced membership in the name coded by `y` is definable, with `y` as a parameter.
  have hF : (Set.univ : Set M).Definable Language.set {w : Fin 2 ⊕ Unit → M |
      ∃ hc : (w (Sum.inr ()) : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (w (Sum.inl 1))).ForcesMem (P.decodeName y) ⟨_, hc⟩} := by
    have h₀ : (Set.univ : Set M).Definable Language.set {w : Fin 2 ⊕ Unit → M |
        ∃ hc : (w (Sum.inl 0) : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
          (P.decodeName (w (Sum.inl 1))).ForcesMem (P.decodeName (w (Sum.inr ()))) ⟨_, hc⟩} := by
      simpa using (definable_forcesMem (P := P) hM).preimage_comp
        ![Sum.inl 0, Sum.inl 1, Sum.inr ()]
    have h := Set.Definable.ofPred_const (L := Language.set) (p := fun (v : Fin 2 → M) (Y : M) ↦
      ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (v 1)).ForcesMem (P.decodeName Y) ⟨v 0, hc⟩) h₀ (Set.mem_univ ⟨y, hy⟩)
    simpa using h.preimage_comp ![Sum.inr (), Sum.inl 1]
  have h : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}) ∧ ∀ q : M,
        pair (q : ZFSet.{u}) (v 0) ∈ (P.rel : ZFSet.{u}) →
          ¬∃ hc : (q : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
            (P.decodeName (v 1)).ForcesMem (P.decodeName y) ⟨q, hc⟩} :=
    (P.definable_mem_carrier 0).inter <| Set.Definable.ofPred_forall (L := Language.set) <|
      (P.definable_pair_mem_rel hM _ _).ofPred_imp hF.compl
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  -- Strengthenings of the condition are the elements `q` of `M` below it in the order.
  have key (hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) :=
    forall_le_iff_forall_pair_mem_rel hM (p := ⟨v 0, hc⟩)
      (Φ := fun r ↦ ¬(P.decodeName (v 1)).ForcesMem (P.decodeName y) r)
      (Ψ := fun q ↦ ¬∃ hc : q ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (v 1)).ForcesMem (P.decodeName y) ⟨q, hc⟩)
      fun r ↦ ⟨fun h ⟨_, hr⟩ ↦ h hr, fun h hr ↦ h ⟨r.mem_carrier, hr⟩⟩
  exact ⟨fun ⟨hc, h⟩ ↦ ⟨hc, (key hc).1 h⟩, fun ⟨hc, h⟩ ↦ ⟨hc, (key hc).2 h⟩⟩

/-- **The membership tests of the ground names are coded in the ground.** Over a transitive model
of ZF, for ground names `σ` and `τ`, the conditions deciding through a child of `τ` whether `σ`
belongs to `τ` form a set coded in the ground. -/
theorem isCoded_memTest {σ τ : PName.{u + 1, u} P.Cond} (hσ : σ ∈ P.groundNames)
    (hτ : τ ∈ P.groundNames) : P.IsCoded (PName.memTest σ τ) := by
  obtain ⟨y, hy, -, rfl⟩ := mem_groundNames_iff.1 hτ
  -- The first alternative is forcing of the formula `¬(x₀ ∈ x₁)` at `σ` and `τ`.
  have h₁ : P.IsCoded {p | ∀ q ≤ p, ¬σ.ForcesMem (P.decodeName y) q} := by
    convert isCoded_setOf_forces hM
      (mem.boundedFormula₂ (var (Sum.inl 0)) (var (Sum.inl 1)) :
        Language.set.BoundedFormula (Fin 2) 0).not ![⟨σ, hσ⟩, ⟨_, hτ⟩] Fin.elim0 using 3
    simp
  obtain ⟨x, hx, -, rfl⟩ := mem_groundNames_iff.1 hσ
  convert h₁.union hM (isCoded_setOf_exists_le_cond hM hy
    (S := fun p τ' ↦ (P.decodeName x).ForcesEq τ' p) (definable_forcesEq_left hM hx)) using 1
  ext p
  exact PName.mem_memTest

/-- **The equality tests of the ground names are coded in the ground.** Over a transitive model of
ZF, for ground names `σ` and `τ`, the conditions deciding through a child whether `σ` equals `τ`
form a set coded in the ground. -/
theorem isCoded_eqTest {σ τ : PName.{u + 1, u} P.Cond} (hσ : σ ∈ P.groundNames)
    (hτ : τ ∈ P.groundNames) : P.IsCoded (PName.eqTest σ τ) := by
  have h₁ := isCoded_setOf_forcesEq hM hσ hτ
  obtain ⟨x, hx, -, rfl⟩ := mem_groundNames_iff.1 hσ
  obtain ⟨y, hy, -, rfl⟩ := mem_groundNames_iff.1 hτ
  convert h₁.union hM <|
    (isCoded_setOf_exists_le_cond hM hx (S := fun p σ' ↦ ∀ q ≤ p, ¬σ'.ForcesMem (P.decodeName y) q)
      (definable_forall_le_not_forcesMem hM hy)).union hM
    (isCoded_setOf_exists_le_cond hM hy (S := fun p τ' ↦ ∀ q ≤ p, ¬τ'.ForcesMem (P.decodeName x) q)
      (definable_forall_le_not_forcesMem hM hx)) using 1
  ext p
  exact PName.mem_eqTest

/-- **The atomic tests of the ground names are coded in the ground.** -/
theorem isCoded_of_mem_atomicTests {D : Set P.Cond} (hD : D ∈ PName.atomicTests P.groundNames) :
    P.IsCoded D := by
  obtain ⟨σ, hσ, τ, hτ, rfl | rfl⟩ := PName.mem_atomicTests.1 hD
  exacts [isCoded_memTest hM hσ hτ, isCoded_eqTest hM hσ hτ]

/-! ### The truth tests are coded in the ground -/

/-- **The truth tests are coded in the ground.** Over a transitive model `M` of ZF, every truth
test of a bounded formula of set theory with finitely many free variables, assigned ground names,
over the ground names, is coded in `M`. -/
theorem isCoded_of_mem_truthTests [Finite α] {v : α → P.groundNames}
    {φ : Language.set.BoundedFormula α n} {D : Set P.Cond}
    (hD : D ∈ PName.truthTests P.groundNames v φ) : P.IsCoded D := by
  induction φ with
  | falsum => simp at hD
  | equal => exact isCoded_of_mem_atomicTests hM (by simpa using hD)
  | rel => exact isCoded_of_mem_atomicTests hM (by simpa using hD)
  | imp φ ψ ihφ ihψ =>
    rw [PName.truthTests_imp] at hD
    rcases hD with (hD | hD) | ⟨xs, rfl⟩
    exacts [ihφ hD, ihψ hD,
      (isCoded_setOf_forces hM φ v xs).union hM (isCoded_setOf_forces hM φ.not v xs)]
  | all φ ih =>
    rw [PName.truthTests_all] at hD
    rcases hD with hD | ⟨xs, rfl⟩
    exacts [ih hD,
      (isCoded_setOf_forces hM φ.all v xs).union hM (isCoded_setOf_exists_forces hM φ.not v xs)]

/-- A filter generic over a transitive model `M` of ZF meets the truth tests, over the ground names,
of every bounded formula of set theory with finitely many free variables, assigned ground names. -/
theorem isGeneric_truthTests [Finite α] {G : PFilter P.Cond} (hG : G.IsGeneric P.codedDenseSets)
    (v : α → P.groundNames) (φ : Language.set.BoundedFormula α n) :
    G.IsGeneric (PName.truthTests P.groundNames v φ) :=
  hG.subset fun _ hD ↦
    mem_codedDenseSets.2 ⟨isCoded_of_mem_truthTests hM hD, PName.isCoinitial_of_mem_truthTests hD⟩

/-! ### The truth lemma -/

/-- **The truth lemma for filters generic over the ground.** Let `M` be a transitive model of ZF,
`P` a preorder coded in `M`, and `G` a filter generic over `M`. For a bounded formula `φ` of set
theory whose free variables are assigned ground names `v`, and ground names `xs` assigned to its
bound variables, `φ` holds in the extension `M[G]` of the valuations of the ground names at the
valuations of `v` and `xs` exactly when some condition of `G` forces `φ` at `v` and `xs`, the
quantifiers of the forcing relation ranging over the ground names. -/
theorem realize_toExtension_iff_exists_forces {G : PFilter P.Cond}
    (hG : G.IsGeneric P.codedDenseSets) (φ : Language.set.BoundedFormula α n)
    (v : α → P.groundNames) (xs : Fin n → P.groundNames) :
    φ.Realize (PName.toExtension (G : Set P.Cond) ∘ v)
        (PName.toExtension (G : Set P.Cond) ∘ xs) ↔
      ∃ p ∈ G, PName.Forces P.groundNames φ v xs p := by
  classical
  -- Only the finitely many free variables occurring in `φ` matter.
  have h := PName.realize_toExtension_iff_exists_forces (subnameClosed_groundNames hM)
    (isGeneric_truthTests hM hG (v ∘ (↑)) (φ.restrictFreeVar id)) xs
  rw [BoundedFormula.realize_restrictFreeVar (f := id) (PName.toExtension (G : Set P.Cond) ∘ v)
    fun _ ↦ rfl] at h
  exact h.trans <| exists_congr fun p ↦ and_congr_right fun _ ↦
    PName.forces_restrictFreeVar (f := id) v (fun _ ↦ rfl) xs

/-- **The truth lemma for a formula with parameters and distinguished variables.** Let `M` be a
transitive model of ZF, `P` a preorder coded in `M`, and `G` a filter generic over `M`. A formula
`φ` of set theory with parameters assigned ground names `v`, and distinguished variables indexed
by `Fin n`, assigned ground names `τ`, holds in the extension `M[G]` at their valuations exactly
when some condition of `G` forces `φ` at `v` and `τ`. -/
theorem realize_sumElim_toExtension_iff {G : PFilter P.Cond}
    (hG : G.IsGeneric P.codedDenseSets) (φ : Language.set.Formula (α ⊕ Fin n))
    (v : α → P.groundNames) (τ : Fin n → P.groundNames) :
    φ.Realize (Sum.elim (PName.toExtension (G : Set P.Cond) ∘ v)
        (FinVec.map (PName.toExtension (G : Set P.Cond)) τ)) ↔
      ∃ p ∈ G, PName.Forces P.groundNames φ (Sum.elim v τ) Fin.elim0 p := by
  rw [FinVec.map_eq, ← Sum.comp_elim, ← realize_toExtension_iff_exists_forces hM hG,
    Formula.Realize]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

/-- A filter generic over a transitive model `M` of ZF meets the atomic tests of the ground
names. -/
theorem isGeneric_atomicTests {G : PFilter P.Cond} (hG : G.IsGeneric P.codedDenseSets) :
    G.IsGeneric (PName.atomicTests P.groundNames) :=
  hG.subset fun _ hD ↦ mem_codedDenseSets.2
    ⟨isCoded_of_mem_atomicTests hM hD, PName.isCoinitial_of_mem_atomicTests hD⟩

/-- **The truth lemma for the membership of a ground set.** Let `M` be a transitive model of ZF,
`G` a filter generic over `M`, `o` a member of `G`, and `σ` a ground name. An element `w` of `M`
belongs to the valuation of `σ` at `G` exactly when some condition of `G` forces the canonical name
of `w` built from `o` to belong to `σ`. -/
theorem mem_mk_val_iff_exists_forcesMem_decodeName_checkCode {G : PFilter P.Cond}
    (hG : G.IsGeneric P.codedDenseSets) {σ : PName.{u + 1, u} P.Cond} (hσ : σ ∈ P.groundNames)
    {o : P.Cond} (ho : o ∈ G) {w : ZFSet.{u}} (hw : w ∈ M) :
    w ∈ ZFSet.mk (σ.val G) ↔ ∃ q ∈ G, (P.decodeName (checkCode o.val w)).ForcesMem σ q := by
  conv_lhs => rw [← mk_val_decodeName_checkCode ho w]
  rw [ZFSet.mk_mem_iff]
  exact PName.val_mem_val_iff_exists_forcesMem (subnameClosed_groundNames hM)
    (isGeneric_atomicTests hM hG) (decodeName_checkCode_mem_groundNames hM o.mem_carrier hw) hσ

/-- **Forcing is truth in the generic extensions of a countable ground.** Let `M` be a countable
transitive model of ZF and `P` a preorder coded in `M`. A condition `p` forces a bounded formula
`φ` of set theory, whose free variables are assigned ground names `v`, at ground names `xs`
assigned to its bound variables, exactly when `φ` holds at the valuations of `v` and `xs` in the
extension `M[G]` by every filter `G` generic over `M` containing `p`. -/
theorem forces_iff_forall_realize_toExtension [Countable M]
    {φ : Language.set.BoundedFormula α n} {v : α → P.groundNames} {xs : Fin n → P.groundNames}
    {p : P.Cond} :
    PName.Forces P.groundNames φ v xs p ↔ ∀ G : PFilter P.Cond, p ∈ G →
      G.IsGeneric P.codedDenseSets → φ.Realize (PName.toExtension (G : Set P.Cond) ∘ v)
        (PName.toExtension (G : Set P.Cond) ∘ xs) := by
  refine ⟨fun h G hp hG ↦ (realize_toExtension_iff_exists_forces hM hG φ v xs).2 ⟨p, hp, h⟩,
    fun h ↦ ?_⟩
  by_contra hp
  -- A strengthening `r` of `p` forces the negation, and a filter generic over the ground through
  -- `r` contains a condition forcing the formula, which is compatible with `r`.
  obtain ⟨r, hrp, hr⟩ := PName.exists_le_forces_not_of_not_forces hp
  obtain ⟨G, hrG, hG⟩ := P.exists_mem_isGeneric_codedDenseSets r
  obtain ⟨q, hq, hqφ⟩ :=
    (realize_toExtension_iff_exists_forces hM hG φ v xs).1 (h G (G.mem_of_le hrp hrG) hG)
  obtain ⟨s, -, hsq, hsr⟩ := G.directed q hq r hrG
  exact (hqφ.mono hsq).not_forces_not (hr.mono hsr)

end Ground

end TauCeti.Forcing.CodedPreorder
