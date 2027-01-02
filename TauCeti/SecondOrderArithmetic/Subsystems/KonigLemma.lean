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
# Equivalence of König's lemma and `ACA₀`

This file proves the reversal from internal König's lemma (`TauCeti.SecondOrder.Model.ModelsKL`,
defined in `TauCeti.SecondOrderArithmetic.Subsystems.WKL`) to `ACA₀` over `basicAxioms`, `Σ⁰₁`
induction, and `Σ⁰₀` comprehension (in particular, over `RCA₀`), and combines it with
`TauCeti.SecondOrderArithmetic.exists_isNatPath_of_models_ACA0` for the equivalence with `ACA₀`
[S, §§III.7.1–III.7.2].

The reversal follows the witness-code tree construction [S, III.7.2; DM, Proposition 3.6.10]:
given a coded set `f`, a canonical sequence code `σ` of length `l` belongs to the coded tree `T`
when each entry `σ(i)` either equals `0` (while no `s < l` satisfies `(s, i) ∈ f`) or equals
`s + 1` for the least `s` with `(s, i) ∈ f`. This is the internal `L₂`-model counterpart of the
external witness-code tree `TauCeti.ReverseMathematics.witnessCodeTree` in
`TauCeti.Computability.Problem.KonigLemma`. The tree `T` is built via
`TauCeti.SecondOrder.CodedSet.exists_natTree_of_isSigma00` from a single `Σ⁰₀` witness-entry
formula with separate bounds for the zero and positive cases, shown infinite by
`L2.existsUnique_isSeqCode_of_isSigma01` (each length `k` admits the unique sequence assigning
`s + 1` to the least `s < k` with `(s, i) ∈ f`, or `0` if none exists), and shown finitely
branching via `CodedSet.IsNatTree.isFinitelyBranchingTree_of_entry_bound` (each position `l`
allows at most `0` and `s₀ + 1` for the least `s₀` with `(s₀, l) ∈ f`). Along any coded infinite
path `g` through `T`, a coordinate `i` lies in the second projection `{i | ∃ s, (s, i) ∈ f}`
exactly when `(i, 0) ∉ g`, which yields the range of every coded total function by `Σ⁰₀`
comprehension and hence `ACA₀` via
`TauCeti.SecondOrderArithmetic.models_ACA0_iff_forall_exists_range`.

## Main results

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

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

/-- `Σ⁰₀` formula expressing the witness-entry condition on `(b₀, b₁, i, v)` with set parameter
`f`: either `v = 0` and no `s < b₀` satisfies `(s, i) ∈ f`, or `v = s + 1` for some `s < b₁` which
is least with `(s, i) ∈ f`. -/
private def witnessEntryFormula : BareFormula L2 4 1 :=
  ((&3 =' 0) ⊓
      L2.allLtN (&0) (∼(.bdMem (L2.pairTerm (&(Fin.last 4)) (&((2 : Fin 4).castSucc))) 0))) ⊔
    L2.exLtN (&1) ((&((3 : Fin 4).castSucc) =' (&(Fin.last 4) + 1)) ⊓
      BoundedFormula.leastWitness
        (.bdMem (L2.pairTerm (&(Fin.last 4)) (&((2 : Fin 4).castSucc))) 0))

section Reversal

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- Witness-entry condition with separate bounds `b₀` (zero case) and `b₁` (positive witness):
either `v = 0` and no `s < b₀` satisfies `(s, i) ∈ f`, or `v = s + 1` for some `s < b₁` which is
least with `(s, i) ∈ f`. -/
private def WitnessEntry (f : CodedSet M) (b₀ b₁ i v : N) : Prop :=
  (v = L2.zero ∧ ∀ s : N, L2.lt s b₀ → L2.pair s i ∉ f) ∨
    ∃ s : N, L2.lt s b₁ ∧ v = L2.add s L2.one ∧ L2.pair s i ∈ f ∧
      ∀ t : N, L2.lt t s → L2.pair t i ∉ f

private theorem realize_witnessEntryFormula (f : CodedSet M) (xs : Fin 4 → N) :
    witnessEntryFormula.Realize M xs ![f] ↔
      WitnessEntry f (xs 0) (xs 1) (xs 2) (xs 3) := by
  simp only [witnessEntryFormula, WitnessEntry, BareFormula.Realize,
    BoundedFormula.realize_sup, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_equal, BoundedFormula.realize_bdMem,
    BoundedFormula.realize_leastWitness, L2.realize_allLtN, L2.realize_exLtN,
    L2.realize_pairTerm, L2.realize_zero, L2.realize_one, L2.realize_add,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_fin_one]

private theorem existsUnique_witnessEntry (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    (f : CodedSet M) (k i : N) : ∃! v : N, WitnessEntry f k k i v := by
  by_cases h : ∃ s : N, L2.lt s k ∧ L2.pair s i ∈ f
  · obtain ⟨s, hsk, hs⟩ := h
    obtain ⟨s₀, ⟨hs₀, hmin⟩, huniq⟩ := existsUnique_least_pair_mem hB hI0 ⟨s, hs⟩
    have hs₀k : L2.lt s₀ k := L2.lt_of_le_of_lt hB hI0
      ((L2.not_lt hB hI0).mp fun hlt => hmin s hlt hs) hsk
    refine ⟨L2.add s₀ L2.one, .inr ⟨s₀, hs₀k, rfl, hs₀, hmin⟩, fun v hv => ?_⟩
    rcases hv with ⟨_, hnone⟩ | ⟨s₁, _, rfl, hs₁, hmin₁⟩
    · exact absurd hs₀ (hnone s₀ hs₀k)
    · rw [huniq s₁ ⟨hs₁, hmin₁⟩]
  · refine ⟨L2.zero, .inl ⟨rfl, fun s hsk hs => h ⟨s, hsk, hs⟩⟩, fun v hv => ?_⟩
    rcases hv with ⟨rfl, _⟩ | ⟨s, hsk, _, hs, _⟩
    · rfl
    · exact absurd ⟨s, hsk, hs⟩ h

private theorem isInfiniteNatTree_witnessTree (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {f T : CodedSet M} (hTtree : T.IsNatTree)
    (hT : ∀ σ : N, σ ∈ T ↔
      ∃ l : N, L2.IsSeqCode σ l ∧
        ∀ i v : N, L2.lt i l → L2.SeqAt σ i v → WitnessEntry f l v i v) :
    T.IsInfiniteNatTree := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  refine (CodedSet.isInfiniteNatTree_def T).mpr ⟨hTtree, fun k => ?_⟩
  let φ : BareFormula L2 3 1 := witnessEntryFormula.substBoundN ![&0, &0, &1, &2]
  have hφ : φ.IsSigma0 1 := .of_isSigma00 (by simp [φ, witnessEntryFormula])
  obtain ⟨σ, ⟨hσk, hσat⟩, -⟩ := L2.existsUnique_isSeqCode_of_isSigma01 hB hI φ hφ
    ![k] ![f] (l := k) (R := WitnessEntry f k k)
    (fun i v _ => by
      simp only [φ, BareFormula.Realize, BoundedFormula.realize_substBoundN]
      exact (realize_witnessEntryFormula f _).trans (by simp))
    (fun i _ => existsUnique_witnessEntry hB hI0 f k i)
  refine ⟨σ, (hT σ).mpr ⟨k, hσk, fun i v hi hat => ?_⟩, hσk⟩
  rcases (hσat i v hi).mp hat with h0 | ⟨s, _, hvs, hs⟩
  · exact .inl h0
  · exact .inr ⟨s, hvs ▸ L2.lt_add_one hB s, hvs, hs⟩

private theorem isFinitelyBranchingTree_witnessTree (hB : M ⊨ basicAxioms)
    (hI0 : M ⊨ sigma0kInd 0) {f T : CodedSet M} (hTtree : T.IsNatTree)
    (hT : ∀ σ : N, σ ∈ T ↔
      ∃ l : N, L2.IsSeqCode σ l ∧
        ∀ i v : N, L2.lt i l → L2.SeqAt σ i v → WitnessEntry f l v i v) :
    T.IsFinitelyBranchingTree := by
  refine hTtree.isFinitelyBranchingTree_of_entry_bound hB hI0 (fun σ => (hT σ).mp) fun l => ?_
  by_cases h : ∃ s : N, L2.pair s l ∈ f
  · obtain ⟨s₀, -, huniq⟩ := existsUnique_least_pair_mem hB hI0 h
    refine ⟨L2.add (L2.add s₀ L2.one) L2.one, fun v hv => ?_⟩
    rcases hv with ⟨rfl, _⟩ | ⟨s', _, rfl, hs', hmin'⟩
    · exact L2.zero_lt_of_ne_zero hB hI0 (L2.add_one_ne_zero hB _)
    · rw [huniq s' ⟨hs', hmin'⟩]
      exact L2.lt_add_one hB _
  · refine ⟨L2.one, fun v hv => ?_⟩
    rcases hv with ⟨rfl, _⟩ | ⟨s', _, _, hs', _⟩
    · exact L2.zero_lt_one hB hI0
    · exact absurd ⟨s', hs'⟩ h

private theorem exists_pair_mem_iff_pair_zero_notMem_of_isNatPath (hB : M ⊨ basicAxioms)
    (hI0 : M ⊨ sigma0kInd 0) {f T g : CodedSet M}
    (hT : ∀ σ : N, σ ∈ T ↔
      ∃ l : N, L2.IsSeqCode σ l ∧
        ∀ i v : N, L2.lt i l → L2.SeqAt σ i v → WitnessEntry f l v i v)
    (hg : g.IsNatPath T) (i : N) :
    (∃ s : N, L2.pair s i ∈ f) ↔ L2.pair i L2.zero ∉ g := by
  constructor
  · rintro ⟨s, hs⟩ h0
    let k : N := L2.add (L2.add i s) L2.one
    have hik : L2.lt i k := (L2.lt_add_one_iff hB).mpr (L2.le_add_right hB hI0 i s)
    have hsk : L2.lt s k := (L2.lt_add_one_iff hB).mpr (L2.le_add_left hB hI0 i s)
    obtain ⟨σ, hσT, hσk, hagree⟩ := ((CodedSet.isNatPath_def g T).mp hg).2 k
    rcases hσk.entry_of_exists hB hI0 ((hT σ).mp hσT) ((hagree i L2.zero hik).mp h0) with
      ⟨_, hnone⟩ | ⟨s', _, hzero, _, _⟩
    · exact hnone s hsk hs
    · exact L2.add_one_ne_zero hB s' hzero.symm
  · intro hnot
    obtain ⟨v, hv, -⟩ := ((CodedSet.isNatSeq_def g).mp hg.isNatSeq).2 i
    obtain ⟨σ, hσT, hσk, hagree⟩ := ((CodedSet.isNatPath_def g T).mp hg).2 (L2.add i L2.one)
    have hilt : L2.lt i (L2.add i L2.one) := L2.lt_add_one hB i
    rcases hσk.entry_of_exists hB hI0 ((hT σ).mp hσT) ((hagree i v hilt).mp hv) with
      ⟨rfl, _⟩ | ⟨s, _, _, hs, _⟩
    · exact absurd hv hnot
    · exact ⟨s, hs⟩

/-- Over `basicAxioms`, `Σ⁰₁` induction, and `Σ⁰₀` comprehension (in particular, over `RCA₀`),
König's lemma implies `ACA₀` [S, III.7.2]. -/
theorem models_ACA0_of_modelsKL (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA0 : M ⊨ sigma0kCA 0) (hKL : M.ModelsKL) : M ⊨ ACA0 := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  refine (models_ACA0_iff_forall_exists_range hB (models_setInd_of_models_sigma0kInd hI) hCA0).mpr
    fun f _ => ?_
  let ψ : BareFormula L2 3 1 := witnessEntryFormula.substBoundN ![&0, &2, &1, &2]
  obtain ⟨T, hT, hTtree⟩ := CodedSet.exists_natTree_of_isSigma00 hB hI0 hCA0 ψ
    (by simp [ψ, witnessEntryFormula]) Fin.elim0 ![f]
    (P := fun l i v => WitnessEntry f l v i v)
    (fun l i v _ => by
      simp only [ψ, BareFormula.Realize, BoundedFormula.realize_substBoundN]
      exact (realize_witnessEntryFormula f _).trans (by simp [Fin.snoc]))
    (fun l₁ l₂ i v hle _ h => h.elim
      (fun ⟨hv0, hnone⟩ => .inl ⟨hv0, fun s hs => hnone s (L2.lt_of_lt_of_le hB hI0 hs hle)⟩)
      .inr)
  obtain ⟨g, hg⟩ := (Model.modelsKL_def M).mp hKL T (isInfiniteNatTree_witnessTree hB hI hTtree hT)
    (isFinitelyBranchingTree_witnessTree hB hI0 hTtree hT)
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
  ⟨models_ACA0_of_modelsKL hB hI hCA0,
    fun hM => (Model.modelsKL_def M).mpr fun _ hT hfb => exists_isNatPath_of_models_ACA0 hM hT hfb⟩

end Reversal

end TauCeti.SecondOrderArithmetic
