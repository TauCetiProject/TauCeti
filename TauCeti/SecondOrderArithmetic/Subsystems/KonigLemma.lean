/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Subsystems.WKL
import TauCeti.SecondOrderArithmetic.Subsystems.ACA0
import TauCeti.SecondOrderArithmetic.Subsystems.Induction

/-!
# König's lemma in models of `RCA₀` and equivalence with `ACA₀`

This file defines König's lemma `TauCeti.SecondOrder.Model.ModelsKL` inside extensional
`L₂`-models—every coded infinite finitely branching tree `T ⊆ N^{<N}` has a coded infinite
path—derives weak König's lemma from it, records that every model of `ACA₀` satisfies it (via
`TauCeti.SecondOrderArithmetic.exists_isNatPath_of_models_ACA0`), and proves the reversal to
`ACA₀` over `basicAxioms`, `Σ⁰₁` induction, and `Σ⁰₀` comprehension (in particular, over `RCA₀`)
[S, §§III.7.1–III.7.2].

The reversal follows the witness-code tree construction [S, III.7.2; DM, Proposition 3.6.10]:
given a coded set `f`, a canonical sequence code `σ` of length `l` belongs to the coded tree `T`
when each entry `σ(i)` either equals `0` (while no `s < l` satisfies `(s, i) ∈ f`) or equals
`s + 1` for the least `s` with `(s, i) ∈ f`. The tree `T` is `Σ⁰₀`-definable, infinite (each
length `k` admits the unique sequence assigning `s + 1` to the least `s < k` with `(s, i) ∈ f`, or
`0` if none exists), and finitely branching (each position `l` allows at most `0` and `s₀ + 1` for
the least `s₀` with `(s₀, l) ∈ f`). Along any coded infinite path `g` through `T`, a coordinate
`i` lies in the second projection `{i | ∃ s, (s, i) ∈ f}` exactly when `(i, 0) ∉ g`, which yields
the range of every coded total function by `Σ⁰₀` comprehension and hence `ACA₀` via
`TauCeti.SecondOrderArithmetic.models_ACA0_iff_forall_exists_range`.

## Main definitions

* `TauCeti.SecondOrder.Model.ModelsKL`: König's lemma in an extensional `L₂`-model.

## Main results

* `TauCeti.SecondOrder.Model.modelsKL_def`: unfolding characterization of `ModelsKL`.
* `TauCeti.SecondOrder.Model.modelsKL_of_models_ACA0`: every model of `ACA₀` satisfies König's
  lemma [S, III.7.2].
* `TauCeti.SecondOrder.Model.modelsWKL_of_modelsKL`: König's lemma implies weak König's lemma
  over `basicAxioms` and `Σ⁰₀` induction.
* `TauCeti.SecondOrderArithmetic.models_ACA0_of_modelsKL`: König's lemma implies `ACA₀` over
  `basicAxioms`, `Σ⁰₁` induction, and `Σ⁰₀` comprehension [S, III.7.2].
* `TauCeti.SecondOrderArithmetic.modelsKL_iff_models_ACA0`: equivalence of König's lemma and
  `ACA₀` over `basicAxioms`, `Σ⁰₁` induction, and `Σ⁰₀` comprehension [S, Thm. III.7.2].

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§III.7.1–III.7.2.
* [DM] D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, Proposition 3.6.10.
-/

public section

universe w

namespace TauCeti.SecondOrder.Model

open TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N]

/-- König's lemma in `M`: every coded infinite finitely branching tree has a coded infinite path
[S, III.7.1]. -/
def ModelsKL (M : Model N) : Prop :=
  ∀ T : CodedSet M, T.IsInfiniteNatTree → T.IsFinitelyBranchingTree →
    ∃ f : CodedSet M, f.IsNatPath T

/-- Unfolding characterization of `ModelsKL`. -/
theorem modelsKL_def (M : Model N) :
    M.ModelsKL ↔ ∀ T : CodedSet M, T.IsInfiniteNatTree → T.IsFinitelyBranchingTree →
      ∃ f : CodedSet M, f.IsNatPath T :=
  (Iff.rfl)

/-- König's lemma in `ACA₀`: every model of `ACA₀` satisfies König's lemma [S, III.7.2]. -/
theorem modelsKL_of_models_ACA0 {M : Model N} (hM : M ⊨ ACA0) : M.ModelsKL :=
  fun _ hT hfb => exists_isNatPath_of_models_ACA0 hM hT hfb

/-- Every model of `basicAxioms` and `Σ⁰₀` induction satisfying König's lemma satisfies weak
König's lemma. -/
theorem modelsWKL_of_modelsKL {M : Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hKL : M.ModelsKL) : M.ModelsWKL := (modelsWKL_def M).mpr fun T hT => by
  obtain ⟨f, hf⟩ := hKL T hT.isInfiniteNatTree (hT.isBinaryTree.isFinitelyBranchingTree hB hI)
  exact ⟨f, hf.isPath hB hI hT.isBinaryTree⟩

end TauCeti.SecondOrder.Model

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

/-- `Σ⁰₀` formula expressing the bounded witness-entry condition on `(k, i, v)` with set
parameter `f`: either `v = 0` and no `s < k` satisfies `(s, i) ∈ f`, or `v = s + 1` for some
`s < k` which is least with `(s, i) ∈ f`. -/
private def witnessEntryBoundedFormula : BareFormula L2 3 1 :=
  ((&2 =' 0) ⊓ L2.allLtN (&0) (∼(.bdMem (L2.pairTerm (&3) (&1)) 0))) ⊔
    L2.exLtN (&0) ((&2 =' (&3 + 1)) ⊓ .bdMem (L2.pairTerm (&3) (&1)) 0 ⊓
      L2.allLtN (&3) (∼(.bdMem (L2.pairTerm (&4) (&1)) 0)))

/-- `Σ⁰₀` formula defining the witness-code tree of a set parameter `f`. -/
private def witnessTreeFormula : BareFormula L2 1 1 :=
  L2.exLtN (&0 + 1)
    (L2.isSeqCodeFormula (&0) (&1) ⊓
      L2.allLtN (&1)
        (L2.allLtN (&0)
          (L2.seqAtFormula (&0) (&2) (&3) ⟹
            (((&3 =' 0) ⊓ L2.allLtN (&1) (∼(.bdMem (L2.pairTerm (&4) (&2)) 0))) ⊔
              L2.exLtN (&3) ((&3 =' (&4 + 1)) ⊓ .bdMem (L2.pairTerm (&4) (&2)) 0 ⊓
                L2.allLtN (&4) (∼(.bdMem (L2.pairTerm (&5) (&2)) 0)))))))

section Reversal

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- Entry condition for a node of length `l` in the witness-code tree of `f`: either `v = 0` and
no `s < l` satisfies `(s, i) ∈ f`, or `v = s + 1` for the least `s` with `(s, i) ∈ f`. -/
private def WitnessEntry (f : CodedSet M) (l i v : N) : Prop :=
  (v = L2.zero ∧ ∀ s : N, L2.lt s l → L2.pair s i ∉ f) ∨
    ∃ s : N, v = L2.add s L2.one ∧ L2.pair s i ∈ f ∧ ∀ t : N, L2.lt t s → L2.pair t i ∉ f

/-- Bounded variant of `WitnessEntry` used to construct a canonical sequence code of length `k`:
the witness `s` is required to satisfy `s < k`. -/
private def WitnessEntryBounded (f : CodedSet M) (k i v : N) : Prop :=
  (v = L2.zero ∧ ∀ s : N, L2.lt s k → L2.pair s i ∉ f) ∨
    ∃ s : N, L2.lt s k ∧ v = L2.add s L2.one ∧ L2.pair s i ∈ f ∧
      ∀ t : N, L2.lt t s → L2.pair t i ∉ f

private theorem exists_least_pair_mem (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    (f : CodedSet M) {i : N} (h : ∃ s : N, L2.pair s i ∈ f) :
    ∃ s : N, L2.pair s i ∈ f ∧ ∀ t : N, L2.lt t s → L2.pair t i ∉ f :=
  exists_least_of_models_sigma0kInd hB hI0 (.bdMem (L2.pairTerm (&1) (&0)) 0)
    (.of_isSigma00 (by simp)) ![i] ![f] (fun _ => by simp [BareFormula.Realize]) h

private theorem eq_of_least_pair_mem (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    {f : CodedSet M} {i s₁ s₂ : N} (h₁ : L2.pair s₁ i ∈ f)
    (hm₁ : ∀ t : N, L2.lt t s₁ → L2.pair t i ∉ f) (h₂ : L2.pair s₂ i ∈ f)
    (hm₂ : ∀ t : N, L2.lt t s₂ → L2.pair t i ∉ f) : s₁ = s₂ := by
  rcases L2.lt_trichotomy hB hI0 s₁ s₂ with hlt | rfl | hgt
  · exact absurd h₁ (hm₂ s₁ hlt)
  · rfl
  · exact absurd h₂ (hm₁ s₂ hgt)

private theorem exists_witnessTreeSet (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    (hCA0 : M ⊨ sigma0kCA 0) (f : CodedSet M) :
    ∃ T : CodedSet M, ∀ σ : N, σ ∈ T ↔
      ∃ l : N, L2.IsSeqCode σ l ∧
        ∀ i v : N, L2.lt i l → L2.SeqAt σ i v → WitnessEntry f l i v := by
  obtain ⟨T, hT⟩ := (M.satisfies_caInstance witnessTreeFormula).mp
    (models_sigma0kCA_iff.mp hCA0 0 1 witnessTreeFormula
      (.of_isSigma00 (by simp [witnessTreeFormula]))) Fin.elim0 ![f]
  refine ⟨T, fun σ => ?_⟩
  rw [hT σ]
  have hreal : witnessTreeFormula.Realize M (Fin.snoc Fin.elim0 σ) ![f] ↔
      ∃ l : N, L2.lt l (L2.add σ L2.one) ∧ L2.IsSeqCode σ l ∧
        ∀ i : N, L2.lt i l → ∀ v : N, L2.lt v σ → L2.SeqAt σ i v →
          (v = L2.zero ∧ ∀ s : N, L2.lt s l → L2.pair s i ∉ f) ∨
            ∃ s : N, L2.lt s v ∧ v = L2.add s L2.one ∧ L2.pair s i ∈ f ∧
              ∀ t : N, L2.lt t s → L2.pair t i ∉ f := by
    simp [witnessTreeFormula, BareFormula.Realize, L2.realize_isSeqCodeFormula hB hI0,
      L2.realize_seqAtFormula hB hI0, Fin.snoc, and_assoc]
  rw [hreal]
  constructor
  · rintro ⟨l, -, hl, hentry⟩
    refine ⟨l, hl, fun i v hi hat => ?_⟩
    rcases hentry i hi v (hat.lt_right hB hI0) hat with h0 | ⟨s, -, hs⟩
    · exact .inl h0
    · exact .inr ⟨s, hs⟩
  · rintro ⟨l, hl, hentry⟩
    refine ⟨l, hl.lt_add_one hB hI0, hl, fun i hi v _ hat => ?_⟩
    rcases hentry i v hi hat with h0 | ⟨s, hvs, hs⟩
    · exact .inl h0
    · exact .inr ⟨s, hvs ▸ L2.lt_add_one hB s, hvs, hs⟩

private theorem isNatTree_witnessTree (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    {f T : CodedSet M}
    (hT : ∀ σ : N, σ ∈ T ↔
      ∃ l : N, L2.IsSeqCode σ l ∧
        ∀ i v : N, L2.lt i l → L2.SeqAt σ i v → WitnessEntry f l i v) :
    T.IsNatTree := by
  refine (CodedSet.isNatTree_def T).mpr
    ⟨fun σ hσ => let ⟨l, hl, _⟩ := (hT σ).mp hσ; ⟨l, hl⟩, fun σ τ hτ hp => ?_⟩
  obtain ⟨l₂, hl₂, hτe⟩ := (hT τ).mp hτ
  obtain ⟨l₁, l₂', hs₁, ht₂, h12, hagree⟩ := (L2.isSeqPrefix_def σ τ).mp hp
  obtain rfl := hl₂.unique_length hB hI0 ht₂
  refine (hT σ).mpr ⟨l₁, hs₁, fun i v hi hat => ?_⟩
  have hlt₂ : L2.lt i l₂ := L2.lt_of_lt_of_le hB hI0 hi h12
  rcases hτe i v hlt₂ ((hagree i v hi).mp hat) with ⟨hv0, hnone⟩ | hpos
  · exact .inl ⟨hv0, fun s hs => hnone s (L2.lt_of_lt_of_le hB hI0 hs h12)⟩
  · exact .inr hpos

private theorem existsUnique_witnessEntryBounded (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    (f : CodedSet M) (k i : N) : ∃! v : N, WitnessEntryBounded f k i v := by
  by_cases h : ∃ s : N, L2.lt s k ∧ L2.pair s i ∈ f
  · obtain ⟨s, hsk, hs⟩ := h
    obtain ⟨s₀, hs₀, hmin⟩ := exists_least_pair_mem hB hI0 f ⟨s, hs⟩
    have hs₀k : L2.lt s₀ k := L2.lt_of_le_of_lt hB hI0
      ((L2.not_lt hB hI0).mp fun hlt => hmin s hlt hs) hsk
    refine ⟨L2.add s₀ L2.one, .inr ⟨s₀, hs₀k, rfl, hs₀, hmin⟩, fun v hv => ?_⟩
    rcases hv with ⟨_, hnone⟩ | ⟨s₁, _, rfl, hs₁, hmin₁⟩
    · exact absurd hs₀ (hnone s₀ hs₀k)
    · rw [eq_of_least_pair_mem hB hI0 hs₁ hmin₁ hs₀ hmin]
  · refine ⟨L2.zero, .inl ⟨rfl, fun s hsk hs => h ⟨s, hsk, hs⟩⟩, fun v hv => ?_⟩
    rcases hv with ⟨rfl, _⟩ | ⟨s, hsk, _, hs, _⟩
    · rfl
    · exact absurd ⟨s, hsk, hs⟩ h

private theorem isInfiniteNatTree_witnessTree (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {f T : CodedSet M}
    (hT : ∀ σ : N, σ ∈ T ↔
      ∃ l : N, L2.IsSeqCode σ l ∧
        ∀ i v : N, L2.lt i l → L2.SeqAt σ i v → WitnessEntry f l i v) :
    T.IsInfiniteNatTree := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  refine (CodedSet.isInfiniteNatTree_def T).mpr ⟨isNatTree_witnessTree hB hI0 hT, fun k => ?_⟩
  obtain ⟨σ, ⟨hσk, hσat⟩, -⟩ := L2.existsUnique_isSeqCode_of_isSigma01 hB hI
    witnessEntryBoundedFormula (.of_isSigma00 (by simp [witnessEntryBoundedFormula]))
    ![k] ![f] (l := k) (R := WitnessEntryBounded f k)
    (fun i v _ => by
      simp [witnessEntryBoundedFormula, WitnessEntryBounded, BareFormula.Realize, and_assoc])
    (fun i _ => existsUnique_witnessEntryBounded hB hI0 f k i)
  refine ⟨σ, (hT σ).mpr ⟨k, hσk, fun i v hi hat => ?_⟩, hσk⟩
  rcases (hσat i v hi).mp hat with h0 | ⟨s, _, hs⟩
  · exact .inl h0
  · exact .inr ⟨s, hs⟩

private theorem isFinitelyBranchingTree_witnessTree (hB : M ⊨ basicAxioms)
    (hI0 : M ⊨ sigma0kInd 0) {f T : CodedSet M}
    (hT : ∀ σ : N, σ ∈ T ↔
      ∃ l : N, L2.IsSeqCode σ l ∧
        ∀ i v : N, L2.lt i l → L2.SeqAt σ i v → WitnessEntry f l i v) :
    T.IsFinitelyBranchingTree := by
  refine (CodedSet.isFinitelyBranchingTree_def T).mpr
    ⟨isNatTree_witnessTree hB hI0 hT, fun σ _ l _ => ?_⟩
  have hentry {j σ' : N} (hσ' : σ' ∈ T) (hext : L2.ExtendsSeq σ l j σ') :
      WitnessEntry f (L2.add l L2.one) l j := by
    obtain ⟨l', hl', hσ'e⟩ := (hT σ').mp hσ'
    have hext' := (L2.extendsSeq_def σ l j σ').mp hext
    obtain rfl := hl'.unique_length hB hI0 hext'.2.1
    exact hσ'e l j (L2.lt_add_one hB l) hext'.2.2.2
  by_cases h : ∃ s : N, L2.pair s l ∈ f
  · obtain ⟨s₀, hs₀, hmin⟩ := exists_least_pair_mem hB hI0 f h
    refine ⟨L2.add (L2.add s₀ L2.one) L2.one, fun j σ' hσ' hext => ?_⟩
    rcases hentry hσ' hext with ⟨rfl, _⟩ | ⟨s', rfl, hs', hmin'⟩
    · exact L2.zero_lt_of_ne_zero hB hI0 (L2.add_one_ne_zero hB _)
    · rw [eq_of_least_pair_mem hB hI0 hs' hmin' hs₀ hmin]
      exact L2.lt_add_one hB _
  · refine ⟨L2.one, fun j σ' hσ' hext => ?_⟩
    rcases hentry hσ' hext with ⟨rfl, _⟩ | ⟨s', _, hs', _⟩
    · exact L2.zero_lt_one hB hI0
    · exact absurd ⟨s', hs'⟩ h

private theorem exists_pair_mem_iff_pair_zero_notMem_of_isNatPath (hB : M ⊨ basicAxioms)
    (hI0 : M ⊨ sigma0kInd 0) {f T g : CodedSet M}
    (hT : ∀ σ : N, σ ∈ T ↔
      ∃ l : N, L2.IsSeqCode σ l ∧
        ∀ i v : N, L2.lt i l → L2.SeqAt σ i v → WitnessEntry f l i v)
    (hg : g.IsNatPath T) (i : N) :
    (∃ s : N, L2.pair s i ∈ f) ↔ L2.pair i L2.zero ∉ g := by
  constructor
  · rintro ⟨s, hs⟩ h0
    let k : N := L2.add (L2.add i s) L2.one
    have hik : L2.lt i k := (L2.lt_add_one_iff hB).mpr (L2.le_add_right hB hI0 i s)
    have hsk : L2.lt s k := (L2.lt_add_one_iff hB).mpr (L2.le_add_left hB hI0 i s)
    obtain ⟨σ, hσT, hσk, hagree⟩ := ((CodedSet.isNatPath_def g T).mp hg).2 k
    obtain ⟨l, hl, hσe⟩ := (hT σ).mp hσT
    obtain rfl := hl.unique_length hB hI0 hσk
    rcases hσe i L2.zero hik ((hagree i L2.zero hik).mp h0) with ⟨_, hnone⟩ | ⟨s', hzero, _, _⟩
    · exact hnone s hsk hs
    · exact L2.add_one_ne_zero hB s' hzero.symm
  · intro hnot
    obtain ⟨v, hv, -⟩ := ((CodedSet.isNatSeq_def g).mp hg.isNatSeq).2 i
    obtain ⟨σ, hσT, hσk, hagree⟩ := ((CodedSet.isNatPath_def g T).mp hg).2 (L2.add i L2.one)
    obtain ⟨l, hl, hσe⟩ := (hT σ).mp hσT
    obtain rfl := hl.unique_length hB hI0 hσk
    have hilt : L2.lt i (L2.add i L2.one) := L2.lt_add_one hB i
    rcases hσe i v hilt ((hagree i v hilt).mp hv) with ⟨rfl, _⟩ | ⟨s, _, hs, _⟩
    · exact absurd hv hnot
    · exact ⟨s, hs⟩

/-- Over `basicAxioms`, `Σ⁰₁` induction, and `Σ⁰₀` comprehension (in particular, over `RCA₀`),
König's lemma implies `ACA₀` [S, III.7.2]. -/
theorem models_ACA0_of_modelsKL (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA0 : M ⊨ sigma0kCA 0) (hKL : M.ModelsKL) : M ⊨ ACA0 := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  refine (models_ACA0_iff_forall_exists_range hB (models_setInd_of_models_sigma0kInd hI) hCA0).mpr
    fun f _ => ?_
  obtain ⟨T, hT⟩ := exists_witnessTreeSet hB hI0 hCA0 f
  obtain ⟨g, hg⟩ := hKL T (isInfiniteNatTree_witnessTree hB hI hT)
    (isFinitelyBranchingTree_witnessTree hB hI0 hT)
  let φ : BareFormula L2 1 1 := ∼(.bdMem (L2.pairTerm (&0) 0) 0)
  obtain ⟨X, hX⟩ := (M.satisfies_caInstance φ).mp
    (models_sigma0kCA_iff.mp hCA0 0 1 φ (.of_isSigma00 (by simp [φ]))) Fin.elim0 ![g]
  refine ⟨X, fun i => (hX i).trans ?_⟩
  have hreal : φ.Realize M (Fin.snoc Fin.elim0 i) ![g] ↔ L2.pair i L2.zero ∉ g := by
    simp [φ, BareFormula.Realize, Fin.snoc]
  exact hreal.trans (exists_pair_mem_iff_pair_zero_notMem_of_isNatPath hB hI0 hT hg i).symm

/-- Over `basicAxioms`, `Σ⁰₁` induction, and `Σ⁰₀` comprehension (in particular, over `RCA₀`),
König's lemma is equivalent to `ACA₀` [S, Thm. III.7.2]. -/
theorem modelsKL_iff_models_ACA0 (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA0 : M ⊨ sigma0kCA 0) : M.ModelsKL ↔ M ⊨ ACA0 :=
  ⟨models_ACA0_of_modelsKL hB hI hCA0, M.modelsKL_of_models_ACA0⟩

end Reversal

end TauCeti.SecondOrderArithmetic
