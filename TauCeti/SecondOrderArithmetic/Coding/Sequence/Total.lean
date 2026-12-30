/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Sequence.Construction

/-!
# Total coded sequences and constant finite sequence codes in models of `RCA₀`

This file defines coded total sequences `g : N → N` inside an extensional `L₂`-model `M` on top
of the canonical Gödel `β`-sequence coding of `Coding.Sequence.Construction` [S, II.2.6]:

* `TauCeti.SecondOrder.CodedSet.IsNatSeq`: coded total functions `g : N → N` represented by their
  graph under `L2.pair`.
* `TauCeti.SecondOrder.CodedSet.IsNatSeq.eq_of_mem`: single-valuedness of coded total sequences.
* `TauCeti.SecondOrder.CodedSet.IsNatSeq.existsUnique_prefix`: every coded total sequence has a
  unique canonical finite sequence code for each initial segment of length `l` in any model of
  `basicAxioms` and `Σ⁰₁` induction.
* `TauCeti.SecondOrder.CodedSet.exists_isNatSeq_const`: every constant function `i ↦ c` is a
  coded total sequence in any model of `basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀` comprehension.
* `TauCeti.SecondOrderArithmetic.L2.existsUnique_constSeqCode`: every finite constant sequence of
  length `k` with value `c` has a unique canonical code in any model of `basicAxioms` and `Σ⁰₁`
  induction.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §II.2.6.
-/

public section

universe w

namespace TauCeti.SecondOrder.CodedSet

open TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- `g : CodedSet M` codes a total function `N → N` inside `M` via its graph under `L2.pair`. -/
def IsNatSeq (g : CodedSet M) : Prop :=
  (∀ p ∈ g, ∃ i j : N, p = L2.pair i j) ∧ ∀ i : N, ∃! j : N, L2.pair i j ∈ g

theorem isNatSeq_def (g : CodedSet M) :
    g.IsNatSeq ↔
      (∀ p ∈ g, ∃ i j : N, p = L2.pair i j) ∧ ∀ i : N, ∃! j : N, L2.pair i j ∈ g :=
  (Iff.rfl)

/-- A coded total sequence assigns a unique value to each input. -/
theorem IsNatSeq.eq_of_mem {g : CodedSet M} (hg : g.IsNatSeq) {i j₁ j₂ : N}
    (h₁ : L2.pair i j₁ ∈ g) (h₂ : L2.pair i j₂ ∈ g) : j₁ = j₂ :=
  (hg.2 i).unique h₁ h₂

/-- Every coded total sequence has a unique canonical sequence code for its initial segment of
length `l` in any model of `basicAxioms` and `Σ⁰₁` induction. -/
theorem IsNatSeq.existsUnique_prefix (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {g : CodedSet M} (hg : g.IsNatSeq) (l : N) :
    ∃! s : N, L2.IsSeqCode s l ∧ ∀ i j : N, L2.lt i l → (L2.SeqAt s i j ↔ L2.pair i j ∈ g) :=
  L2.existsUnique_seqCode hB hI l g fun i _ => hg.2 i

/-- For any `c : N`, the constant function `i ↦ c` is a coded total sequence in any model of
`basicAxioms`, `Σ⁰₀` induction, and `Σ⁰₀` comprehension. -/
theorem exists_isNatSeq_const (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) (c : N) :
    ∃ g : CodedSet M, g.IsNatSeq ∧ ∀ i j : N, L2.pair i j ∈ g ↔ j = c := by
  let φ : BareFormula L2 2 0 := L2.exLtN (&1 + 1) (&1 =' L2.pairTerm (&2) (&0))
  obtain ⟨g, hg⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 1 0 φ (.of_isSigma00 (by simp [φ])))
      ![c] Fin.elim0
  have hg_iff : ∀ p : N, p ∈ g ↔ ∃ i : N, p = L2.pair i c := fun p => by
    simp only [φ, BareFormula.Realize, L2.realize_exLtN, BoundedFormula.realize_equal,
      L2.realize_pairTerm, L2.realize_add, L2.realize_one,
      FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr] at hg
    rw [hg p]
    refine ⟨fun ⟨i, _, hp⟩ => ⟨i, by simpa using hp⟩, fun ⟨i, hp⟩ => ⟨i, ?_, by simpa using hp⟩⟩
    simpa using (L2.lt_add_one_iff hB).mpr (hp ▸ L2.left_le_pair hB hI i c)
  have hpair : ∀ i j : N, L2.pair i j ∈ g ↔ j = c := fun i j => by
    rw [hg_iff]
    exact ⟨fun ⟨_, heq⟩ => ((L2.pair_inj hB hI).mp heq).2, fun h => ⟨i, by rw [h]⟩⟩
  refine ⟨g, ⟨fun p hp => let ⟨i, hp'⟩ := (hg_iff p).mp hp; ⟨i, c, hp'⟩, fun i => ?_⟩, hpair⟩
  exact (existsUnique_congr fun j => (hpair i j).symm).mp existsUnique_eq

end TauCeti.SecondOrder.CodedSet

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

/-- For any `c k : N`, there is a unique canonical code of the finite constant sequence of
length `k` whose entries are all equal to `c` in any model of `basicAxioms` and `Σ⁰₁` induction. -/
theorem existsUnique_constSeqCode {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1) (c k : N) :
    ∃! s : N, IsSeqCode s k ∧ ∀ i j : N, lt i k → (SeqAt s i j ↔ j = c) := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let φ : BareFormula L2 3 0 := exLtN (&1) (&2 =' pairTerm (&3) (&0))
  let P : N → Prop := fun p => ∃ i : N, lt i k ∧ p = pair i c
  have hP : ∀ p : N, φ.Realize M (Fin.snoc ![c, k] p) Fin.elim0 ↔ P p := fun p => by
    simp [φ, P]
  have hbdd : Set.Bounded lt {p : N | P p} :=
    ⟨pair k c, fun _ ⟨i, hi, hp⟩ => hp ▸ pair_lt_pair_of_add_lt_add hB hI0
      (add_lt_add_left hB hI0 hi c)⟩
  have hpair : ∀ i j : N, lt i k → (P (pair i j) ↔ j = c) := fun i j hi =>
    ⟨fun ⟨_, _, heq⟩ => ((pair_inj hB hI0).mp heq).2, fun h => h ▸ ⟨i, hi, rfl⟩⟩
  have huniq : ∀ i : N, lt i k → ∃! j : N, P (pair i j) := fun i hi =>
    (existsUnique_congr fun j => (hpair i j hi).symm).mp existsUnique_eq
  refine (existsUnique_congr fun s => and_congr_right fun _ =>
    forall₂_congr fun i j => imp_congr_right fun hi => iff_congr Iff.rfl (hpair i j hi)).mp ?_
  exact existsUnique_isSeqCode_of_isSigma00 hB hI φ (by simp [φ])
    ![c, k] Fin.elim0 hP hbdd (fun _ ⟨i, hi, hp⟩ => ⟨i, c, hi, hp⟩) huniq

end TauCeti.SecondOrderArithmetic.L2
