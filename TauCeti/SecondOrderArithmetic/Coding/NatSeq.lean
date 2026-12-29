/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Pairing

/-!
# Coded total functions in models of `RCA₀`

This file defines `TauCeti.SecondOrder.CodedSet.IsNatSeq`, expressing that a coded set
`g : CodedSet M` is the graph (under the quadratic pairing `L2.pair`) of a total function
`N → N` inside a second-order model `M` over an `L₂`-structure `N` [S, I.6.5, II.3.1].

It supplies the basic elimination and extensionality API together with a witness
`TauCeti.SecondOrder.CodedSet.exists_isNatSeq_id` showing that the identity function is coded in
every model of `basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀` comprehension.

## Main definitions

* `TauCeti.SecondOrder.CodedSet.IsNatSeq`: `g` consists solely of pairs `L2.pair i j` and assigns
  a unique `j` to every `i : N`.

## Main results

* `TauCeti.SecondOrder.CodedSet.IsNatSeq.ext`: two coded total functions with the same paired
  entries are equal.
* `TauCeti.SecondOrder.CodedSet.exists_isNatSeq_id`: the graph of the identity function exists as a
  coded total function in every model of `basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀` comprehension.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.6.5, II.3.1.
-/

public section

universe w

namespace TauCeti.SecondOrder.CodedSet

open TauCeti.SecondOrderArithmetic FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- A coded set `g : CodedSet M` codes a total function `N → N` via its `L2.pair`-graph:
every element of `g` is a pair `L2.pair i j`, and for every `i : N` there is a unique `j : N` with
`L2.pair i j ∈ g` [S, I.6.5, II.3.1]. -/
def IsNatSeq (g : CodedSet M) : Prop :=
  (∀ p ∈ g, ∃ i j : N, p = L2.pair i j) ∧
  ∀ i : N, ∃! j : N, L2.pair i j ∈ g

theorem isNatSeq_def (g : CodedSet M) :
    g.IsNatSeq ↔
      (∀ p ∈ g, ∃ i j : N, p = L2.pair i j) ∧
      ∀ i : N, ∃! j : N, L2.pair i j ∈ g :=
  (Iff.rfl)

/-- Every element of a coded total function is a quadratic pair `L2.pair i j`. -/
theorem IsNatSeq.exists_pair {g : CodedSet M} (hg : g.IsNatSeq) {p : N} (hp : p ∈ g) :
    ∃ i j : N, p = L2.pair i j :=
  hg.1 p hp

/-- For every input `i : N`, a coded total function has a unique output `j : N`. -/
theorem IsNatSeq.existsUnique {g : CodedSet M} (hg : g.IsNatSeq) (i : N) :
    ∃! j : N, L2.pair i j ∈ g :=
  hg.2 i

/-- For every input `i : N`, a coded total function has some output `j : N`. -/
theorem IsNatSeq.exists_mem {g : CodedSet M} (hg : g.IsNatSeq) (i : N) :
    ∃ j : N, L2.pair i j ∈ g :=
  (hg.existsUnique i).exists

/-- A coded total function assigns at most one output to each input. -/
theorem IsNatSeq.unique {g : CodedSet M} (hg : g.IsNatSeq) {i j₁ j₂ : N}
    (h₁ : L2.pair i j₁ ∈ g) (h₂ : L2.pair i j₂ ∈ g) : j₁ = j₂ :=
  (hg.existsUnique i).unique h₁ h₂

/-- Two coded total functions with the same paired entries are equal. -/
theorem IsNatSeq.ext {g₁ g₂ : CodedSet M} (h₁ : g₁.IsNatSeq) (h₂ : g₂.IsNatSeq)
    (h : ∀ i j : N, L2.pair i j ∈ g₁ ↔ L2.pair i j ∈ g₂) : g₁ = g₂ := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, j, rfl⟩ := h₁.exists_pair hp
    exact (h i j).mp hp
  · intro hp
    obtain ⟨i, j, rfl⟩ := h₂.exists_pair hp
    exact (h i j).mpr hp

/-- The graph `{L2.pair i i | i : N}` of the identity function is a coded total function in every
model of `basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀` comprehension. -/
theorem exists_isNatSeq_id (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA0 : M ⊨ sigma0kCA 0) :
    ∃ g : CodedSet M, g.IsNatSeq ∧ ∀ i j : N, L2.pair i j ∈ g ↔ i = j := by
  let φ : BareFormula L2 1 0 :=
    L2.exLtN (&(Fin.last 0) + 1)
      ((&(Fin.last 0).castSucc : L2.Term (Empty ⊕ Fin 2)) ='
        L2.pairTerm (&(Fin.last 1)) (&(Fin.last 1)))
  have hφ : φ.IsSigma0 0 := .of_isSigma00 (by simp [φ])
  obtain ⟨g, hg⟩ := (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA0 0 0 φ hφ)
    Fin.elim0 Fin.elim0
  have hmem : ∀ p : N, p ∈ g ↔ ∃ i : N, p = L2.pair i i := fun p => by
    rw [hg p]
    simp only [φ, BareFormula.Realize, L2.realize_exLtN, BoundedFormula.realize_equal,
      L2.realize_pairTerm, L2.realize_add, L2.realize_one, Term.realize_var,
      Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩,
      fun ⟨i, hi⟩ => ⟨i, (L2.lt_add_one_iff hB).mpr (hi ▸ L2.left_le_pair hB hI i i), hi⟩⟩
  have hpair : ∀ i j : N, L2.pair i j ∈ g ↔ i = j := fun i j => by
    rw [hmem]
    refine ⟨fun ⟨k, hk⟩ => ?_, fun h => h ▸ ⟨i, rfl⟩⟩
    obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI).mp hk
    rfl
  refine ⟨g, ⟨fun p hp => ?_, fun i => ⟨i, (hpair i i).mpr rfl, fun j hj =>
    ((hpair i j).mp hj).symm⟩⟩, hpair⟩
  obtain ⟨i, hi⟩ := (hmem p).mp hp
  exact ⟨i, i, hi⟩

end TauCeti.SecondOrder.CodedSet
