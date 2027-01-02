/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Function.Basic
public import TauCeti.SecondOrderArithmetic.Subsystems.WKL.Basic
import Mathlib.Tactic.FinCases
import TauCeti.ModelTheory.Semantics
import TauCeti.SecondOrderArithmetic.Coding.Function.PrimRec
import TauCeti.SecondOrderArithmetic.Subsystems.BinarySeparation
import TauCeti.SecondOrderArithmetic.Subsystems.Induction
import TauCeti.SecondOrderArithmetic.Subsystems.RangeSeparation

/-!
# Equivalence of `WKL₀`, `Σ⁰₁` separation, and injective range separation

Over `RCA₀`, this file proves Simpson's equivalence between weak König's lemma (`WKL₀`),
`Σ⁰₁` separation (`sigma01Sep`), and separation of disjoint ranges of total coded injections
[S, Lemma IV.4.4]. The forward direction `WKL₀ → sigma01Sep` comes from
`TauCeti.SecondOrderArithmetic.models_sigma01Sep_of_forall_exists_path` in
`Subsystems.BinarySeparation`, and the equivalence with injective range separation comes from
`TauCeti.SecondOrderArithmetic.models_sigma01Sep_iff_injective_range_separation` in
`Subsystems.RangeSeparation`.

To derive `WKL` from `Σ⁰₁` separation inside an arbitrary model `M ⊨ RCA₀`, we first construct
a coded upper bound `B : N → N` on all canonical binary sequence codes of length `k`
(`exists_isBinarySeqCode_bound`) using `Σ⁰₁` bounding and primitive recursion. Given an infinite
coded binary tree `T`, the two disjoint `Σ⁰₁` predicates say which child of a node `σ` ceases to
have extensions in `T` at a strictly smaller length. Any separating set `X` selects an extendable
child at every extendable node, so primitive recursion yields a coded binary path through `T`.

## Main results

* `TauCeti.SecondOrderArithmetic.exists_isBinarySeqCode_bound`: in any model of `RCA₀`, a coded
  function bounds all canonical binary sequence codes of each length.
* `TauCeti.SecondOrderArithmetic.models_sigma01Sep_of_models_WKL0`: every model of `WKL₀`
  satisfies `sigma01Sep`.
* `TauCeti.SecondOrderArithmetic.models_WKL0_of_models_sigma01Sep`: over `basicAxioms` and
  `sigma0kInd 1`, `sigma01Sep` implies `WKL₀`.
* `TauCeti.SecondOrderArithmetic.models_WKL0_iff_sigma01Sep`: over `basicAxioms` and
  `sigma0kInd 1`, `M ⊨ WKL₀ ↔ M ⊨ sigma01Sep`.
* `TauCeti.SecondOrderArithmetic.models_WKL0_iff_models_RCA0_union_sigma01Sep`:
  `M ⊨ WKL₀ ↔ M ⊨ RCA₀ ∪ sigma01Sep`.
* `TauCeti.SecondOrderArithmetic.WKL0_entailsTheory_sigma01Sep` and
  `TauCeti.SecondOrderArithmetic.RCA0_union_sigma01Sep_entailsTheory_WKL0`.
* `TauCeti.SecondOrderArithmetic.models_WKL0_iff_injective_range_separation`: over
  `basicAxioms`, `sigma0kInd 1`, and `sigma0kCA 0`, `WKL₀` is equivalent to separating disjoint
  ranges of total coded injections.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §IV.4, Lemma IV.4.4.
-/

public section

universe w

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-! ### Coded upper bounds on binary sequence codes -/

private def BinStepBound (b k w : N) : Prop :=
  ∀ s : N, L2.lt s b → L2.IsBinarySeqCode s k →
    (∃ t : N, L2.lt t w ∧ L2.ExtendsSeq s k L2.zero t) ∧
    (∃ t : N, L2.lt t w ∧ L2.ExtendsSeq s k L2.one t)

private def binStepFormula : BareFormula L2 3 0 :=
  L2.allLtN (&0) (L2.isBinarySeqCodeFormula (&3) (&1) ⟹
    L2.exLtN (&2) (L2.extendsSeqFormula (&3) (&1) 0 (&4)) ⊓
    L2.exLtN (&2) (L2.extendsSeqFormula (&3) (&1) 1 (&4)))

private theorem isSigma00_binStepFormula : binStepFormula.IsSigma00 := by
  simp [binStepFormula]

private theorem realize_binStepFormula (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (b k w : N) :
    binStepFormula.Realize M ![b, k, w] Fin.elim0 ↔ BinStepBound b k w := by
  simp [binStepFormula, BinStepBound, L2.realize_isBinarySeqCodeFormula hB hI,
    L2.realize_extendsSeqFormula hB hI]

private theorem exists_binStepBound (hM : M ⊨ RCA0) (b k : N) :
    ∃ w : N, BinStepBound b k w := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI1 := (models_RCA0_iff.mp hM).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  let ψ : BareFormula L2 3 0 :=
    ∼(L2.isBinarySeqCodeFormula (&1) (&0)) ⊔
      (L2.exLtN (&2) (L2.extendsSeqFormula (&1) (&0) 0 (&3)) ⊓
       L2.exLtN (&2) (L2.extendsSeqFormula (&1) (&0) 1 (&3)))
  have hψ : ∀ s p : N, ψ.Realize M (Fin.snoc (Fin.snoc ![k] s) p) Fin.elim0 ↔
      L2.IsBinarySeqCode s k →
        (∃ t : N, L2.lt t p ∧ L2.ExtendsSeq s k L2.zero t) ∧
        (∃ t : N, L2.lt t p ∧ L2.ExtendsSeq s k L2.one t) := fun s p => by
    simp [ψ, L2.realize_isBinarySeqCodeFormula hB hI0, L2.realize_extendsSeqFormula hB hI0,
      imp_iff_not_or]
  obtain ⟨w, hw⟩ := bounding_of_models_sigma0kBound (models_sigma01Bound hM)
    (ψ := ψ) (.of_isSigma00 (by simp [ψ])) (v := Empty.elim) (V := Empty.elim)
    (xs := ![k]) (Xs := Fin.elim0) b fun s _ => by
      by_cases hs : L2.IsBinarySeqCode s k
      · obtain ⟨t₀, ht₀, -⟩ := L2.existsUnique_extendsSeq hB hI1 hs.isSeqCode L2.zero
        obtain ⟨t₁, ht₁, -⟩ := L2.existsUnique_extendsSeq hB hI1 hs.isSeqCode L2.one
        refine ⟨L2.add (L2.add t₀ t₁) L2.one, (hψ s _).mpr fun _ => ?_⟩
        exact ⟨⟨t₀, (L2.lt_add_one_iff hB).mpr (L2.le_add_right hB hI0 t₀ t₁), ht₀⟩,
          ⟨t₁, (L2.lt_add_one_iff hB).mpr (L2.le_add_left hB hI0 t₀ t₁), ht₁⟩⟩
      · exact ⟨L2.zero, (hψ s _).mpr fun h => absurd h hs⟩
  refine ⟨w, fun s hsb hs => ?_⟩
  obtain ⟨p, hpw, hp⟩ := hw s hsb
  obtain ⟨⟨t₀, ht₀p, ht₀⟩, ⟨t₁, ht₁p, ht₁⟩⟩ := (hψ s p).mp hp hs
  exact ⟨⟨t₀, L2.lt_trans hB hI0 ht₀p hpw, ht₀⟩, ⟨t₁, L2.lt_trans hB hI0 ht₁p hpw, ht₁⟩⟩

private theorem exists_coded_binStepBound (hM : M ⊨ RCA0) :
    let U := codedUniv (models_sigma0kCA_zero_of_models_RCA0 hM)
    ∃ step : N → N → N, M.IsCodedFun2 U U step ∧ ∀ b k : N, BinStepBound b k (step b k) := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA := models_sigma0kCA_zero_of_models_RCA0 hM
  have hex : ∀ b k : N, ∃ w : N, BinStepBound b k w ∧
      ∀ w' : N, L2.lt w' w → ¬ BinStepBound b k w' := fun b k =>
    exists_least_of_models_sigma0kInd hB hI0 binStepFormula (.of_isSigma00 isSigma00_binStepFormula)
      ![b, k] Fin.elim0 (fun w => by
        simpa [Matrix.Fin.snoc_vecCons] using realize_binStepFormula hB hI0 b k w)
      (exists_binStepBound hM b k)
  choose step hstep using hex
  let := L2.linearOrder hB hI0
  have hmin (b k : N) : Minimal (BinStepBound b k) (step b k) :=
    minimal_iff_forall_lt.mpr (hstep b k)
  refine ⟨step, ?_, fun b k => (hstep b k).1⟩
  refine Model.isCodedFun2_of_sigma00_graph hB hI0 hCA binStepFormula.leastWitness
    isSigma00_binStepFormula.leastWitness Fin.elim0 Fin.elim0 fun b _ k _ w => ?_
  have heq : Minimal (BinStepBound b k) w ↔ w = step b k :=
    minimal_iff_eq (hstep b k).1 fun _ hw => (hmin b k).le hw
  rw [← heq, minimal_iff_forall_lt]
  have hreal (u : N) :
      binStepFormula.Realize M ![b, k, u] Fin.elim0 ↔ BinStepBound b k u :=
    realize_binStepFormula hB hI0 b k u
  have hsnoc (u : N) : Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 b) k) u = ![b, k, u] := by
    ext i; fin_cases i <;> rfl
  simp only [BareFormula.Realize, BoundedFormula.realize_leastWitness, Fin.init_snoc]
  simp only [hsnoc, Fin.snoc_last]
  exact and_congr (hreal w) (forall_congr' fun u => imp_congr_right fun _ => not_congr (hreal u))

/-- In every model of `RCA₀`, there is a coded total function `B : N → N` strictly bounding all
canonical binary sequence codes of each internal length `k`. -/
theorem exists_isBinarySeqCode_bound (hM : M ⊨ RCA0) :
    ∃ B : N → N, M.IsCodedFun (codedUniv (models_sigma0kCA_zero_of_models_RCA0 hM)) B ∧
      ∀ k s : N, L2.IsBinarySeqCode s k → L2.lt s (B k) := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI1 := (models_RCA0_iff.mp hM).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA := models_sigma0kCA_zero_of_models_RCA0 hM
  obtain ⟨step, hstep_coded, hstep_bound⟩ := exists_coded_binStepBound hM
  obtain ⟨B, hB_coded, hB0, hBsucc⟩ :=
    exists_primrec_unary hM (codedUniv hCA) (mem_codedUniv hCA) L2.one step hstep_coded
  refine ⟨B, hB_coded, ?_⟩
  let indF : BareFormula L2 1 1 :=
    ∀ⁿ ∀ⁿ (.bdMem (L2.pairTerm (&0) (&1)) 0 ⟹ L2.isBinarySeqCodeFormula (&2) (&0) ⟹
      L2.ltFormula (&2) (&1))
  refine induction_of_models_pi0kInd (models_pi01Ind hM) indF
    (.allN (.allN (.of_isSigma00 (by simp)))) Fin.elim0 ![hB_coded.graph]
    (P := fun k => ∀ s : N, L2.IsBinarySeqCode s k → L2.lt s (B k)) (fun k => ?_) ?_ ?_
  · simp [indF, hB_coded.pair_mem_graph_iff hB hI0 (mem_codedUniv hCA k),
      L2.realize_isBinarySeqCodeFormula hB hI0, Fin.snoc]
  · intro s hs
    rw [hs.isSeqCode.eq_zero_of_isSeqCode_zero hB hI0, hB0]
    exact L2.zero_lt_one hB hI0
  · intro k ih s hs
    obtain ⟨⟨s₀, j⟩, hext, -⟩ :=
      L2.existsUnique_extendsSeq_of_isSeqCode_add_one hB hI1 hs.isSeqCode
    obtain ⟨l₀, -, hs₀_bin⟩ := (hext.isSeqPrefix hB).isBinarySeqCode hB hI0 hs
    have hl₀ : l₀ = k :=
      hs₀_bin.isSeqCode.unique_length hB hI0 ((L2.extendsSeq_def _ _ _ _).mp hext).1
    have hs₀_bin' : L2.IsBinarySeqCode s₀ k := hl₀ ▸ hs₀_bin
    have hbd := hstep_bound (B k) k s₀ (ih s₀ hs₀_bin') hs₀_bin'
    rw [hBsucc]
    rcases ((L2.isBinarySeqCode_def _ _).mp hs).2 k j (L2.lt_add_one hB k)
        ((L2.extendsSeq_def _ _ _ _).mp hext).2.2.2 with rfl | rfl
    · obtain ⟨t, htw, ht⟩ := hbd.1
      rwa [hext.unique hB hI0 ht]
    · obtain ⟨t, htw, ht⟩ := hbd.2
      rwa [hext.unique hB hI0 ht]

/-! ### Non-extendability and the `Σ⁰₁` turning predicates -/

private def NoExtAt (T : CodedSet M) (B : N → N) (τ m : N) : Prop :=
  ∀ t : N, L2.lt t (B m) → L2.IsBinarySeqCode t m → L2.IsSeqPrefix τ t → t ∉ T

private def noExtAtFormula {n s : ℕ} (τ m b : L2.Term (Empty ⊕ Fin n)) :
    BareFormula L2 n (s + 1) :=
  L2.allLtN b (L2.isBinarySeqCodeFormula (&(Fin.last n)) (m.liftAt 1 n) ⟹
    L2.isSeqPrefixFormula (τ.liftAt 1 n) (&(Fin.last n)) ⟹
    ∼(.bdMem (&(Fin.last n)) 0))

private theorem isSigma00_noExtAtFormula {n s : ℕ} (τ m b : L2.Term (Empty ⊕ Fin n)) :
    (noExtAtFormula (s := s) τ m b).IsSigma00 := by
  simp [noExtAtFormula]

private theorem realize_noExtAtFormula (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} (τ m b : L2.Term (Empty ⊕ Fin n)) (xs : Fin n → N) (Xs : Fin (s + 1) → CodedSet M)
    {B : N → N} (hb : b.realize (Sum.elim Empty.elim xs) = B (m.realize (Sum.elim Empty.elim xs))) :
    (noExtAtFormula τ m b).Realize M xs Xs ↔
      NoExtAt (Xs 0) B (τ.realize (Sum.elim Empty.elim xs))
        (m.realize (Sum.elim Empty.elim xs)) := by
  simp only [noExtAtFormula, NoExtAt, BareFormula.Realize, L2.realize_allLtN,
    BoundedFormula.realize_imp, L2.realize_isBinarySeqCodeFormula hB hI,
    L2.realize_isSeqPrefixFormula hB hI, BoundedFormula.realize_not, BoundedFormula.realize_bdMem,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last,
    FirstOrder.Language.Term.realize_liftAt_self (k := 1),
    Fin.snoc_comp_castAdd (m := 0), Fin.castAdd_zero, Fin.cast_refl, Function.comp_id, hb]

private theorem noExtAt_mono (hB : M ⊨ basicAxioms) (hI1 : M ⊨ sigma0kInd 1)
    {T : CodedSet M} (hT : T.IsBinaryTree) {B : N → N}
    (hB_bound : ∀ k s : N, L2.IsBinarySeqCode s k → L2.lt s (B k))
    {τ l m₁ m₂ : N} (hτ : L2.IsBinarySeqCode τ l) (hl : L2.le l m₁) (hm : L2.le m₁ m₂)
    (hno : NoExtAt T B τ m₁) : NoExtAt T B τ m₂ := by
  have hI0 := hI1.mono (sigma0kInd_mono zero_le_one)
  intro t _ ht hτt htT
  obtain ⟨u, ⟨hu, hut⟩, -⟩ := L2.existsUnique_prefix_of_isSeqCode hB hI1 ht.isSeqCode hm
  obtain ⟨l', -, hubin⟩ := hut.isBinarySeqCode hB hI0 ht
  have hl' : l' = m₁ := hubin.isSeqCode.unique_length hB hI0 hu
  have hubin' : L2.IsBinarySeqCode u m₁ := hl' ▸ hubin
  exact hno u (hB_bound m₁ u hubin') hubin'
    (hτt.isSeqPrefix_of_le hB hI0 hut hτ.isSeqCode hu hl) (hT.isNatTree.mem_of_isSeqPrefix htT hut)

private theorem exists_noExtAt_iff_not_isExtendable (hB : M ⊨ basicAxioms) (hI1 : M ⊨ sigma0kInd 1)
    {T : CodedSet M} (hT : T.IsBinaryTree) {B : N → N}
    (hB_bound : ∀ k s : N, L2.IsBinarySeqCode s k → L2.lt s (B k))
    {τ l : N} (hτ : L2.IsBinarySeqCode τ l) :
    (∃ m : N, L2.le l m ∧ NoExtAt T B τ m) ↔ ¬ T.IsExtendable τ := by
  have hI0 := hI1.mono (sigma0kInd_mono zero_le_one)
  constructor
  · rintro ⟨m, hlm, hm⟩ hext
    obtain ⟨t, htT, hτt, l', htl', hml'⟩ := (CodedSet.isExtendable_def T τ).mp hext m
    obtain ⟨l'', hl''⟩ := hT.exists_isBinarySeqCode htT
    have hl''_eq : l'' = l' := hl''.isSeqCode.unique_length hB hI0 htl'
    have hl''_bin : L2.IsBinarySeqCode t l' := hl''_eq ▸ hl''
    exact noExtAt_mono hB hI1 hT hB_bound hτ hlm hml' hm t
      (hB_bound l' t hl''_bin) hl''_bin hτt htT
  · intro hnot
    simp only [CodedSet.isExtendable_def, not_forall, not_exists, not_and] at hnot
    obtain ⟨m, hm⟩ := hnot
    refine ⟨L2.add l m, L2.le_add_right hB hI0 l m, fun t _ ht hτt htT => ?_⟩
    exact hm t htT hτt (L2.add l m) ht.isSeqCode (L2.le_add_left hB hI0 l m)

private theorem isExtendable_child_or (hB : M ⊨ basicAxioms) (hI1 : M ⊨ sigma0kInd 1)
    {T : CodedSet M} (hT : T.IsBinaryTree) {B : N → N}
    (hB_bound : ∀ k s : N, L2.IsBinarySeqCode s k → L2.lt s (B k))
    {σ l σ₀ σ₁ : N} (hσ : L2.IsBinarySeqCode σ l) (hext : T.IsExtendable σ)
    (h₀ : L2.ExtendsSeq σ l L2.zero σ₀) (h₁ : L2.ExtendsSeq σ l L2.one σ₁) :
    T.IsExtendable σ₀ ∨ T.IsExtendable σ₁ := by
  have hI0 := hI1.mono (sigma0kInd_mono zero_le_one)
  by_contra hboth
  push Not at hboth
  have hb₀ : L2.IsBinarySeqCode σ₀ (L2.add l L2.one) := h₀.isBinarySeqCode hB hI0 hσ (.inl rfl)
  have hb₁ : L2.IsBinarySeqCode σ₁ (L2.add l L2.one) := h₁.isBinarySeqCode hB hI0 hσ (.inr rfl)
  obtain ⟨m₀, hm₀l, hm₀⟩ := (exists_noExtAt_iff_not_isExtendable hB hI1 hT hB_bound hb₀).mpr hboth.1
  obtain ⟨m₁, hm₁l, hm₁⟩ := (exists_noExtAt_iff_not_isExtendable hB hI1 hT hB_bound hb₁).mpr hboth.2
  let m := L2.add m₀ m₁
  obtain ⟨u, huT, hσu, L, huL, hmL⟩ := (CodedSet.isExtendable_def T σ).mp hext m
  obtain ⟨L', hu'⟩ := hT.exists_isBinarySeqCode huT
  obtain rfl := hu'.isSeqCode.unique_length hB hI0 huL
  obtain ⟨t, ⟨ht, htu⟩, -⟩ := L2.existsUnique_prefix_of_isSeqCode hB hI1 huL hmL
  obtain ⟨m', -, htbin⟩ := htu.isBinarySeqCode hB hI0 hu'
  obtain rfl := htbin.isSeqCode.unique_length hB hI0 ht
  have hl_lt_m : L2.lt l m := L2.lt_of_lt_of_le hB hI0 (L2.lt_add_one hB l)
    (L2.le_trans hB hI0 hm₀l (L2.le_add_right hB hI0 m₀ m₁))
  have hσt : L2.IsSeqPrefix σ t :=
    hσu.isSeqPrefix_of_le hB hI0 htu hσ.isSeqCode ht (L2.le_of_lt hl_lt_m)
  obtain ⟨j, hj, -⟩ := ht.existsUnique_seqAt hB hI0 hl_lt_m
  rcases ((L2.isBinarySeqCode_def _ _).mp htbin).2 l j hl_lt_m hj with rfl | rfl
  · exact noExtAt_mono hB hI1 hT hB_bound hb₀ hm₀l (L2.le_add_right hB hI0 m₀ m₁) hm₀ t
      (hB_bound m t htbin) htbin (h₀.isSeqPrefix_of_seqAt hB hI0 hσt hj)
      (hT.isNatTree.mem_of_isSeqPrefix huT htu)
  · exact noExtAt_mono hB hI1 hT hB_bound hb₁ hm₁l (L2.le_add_left hB hI0 m₀ m₁) hm₁ t
      (hB_bound m t htbin) htbin (h₁.isSeqPrefix_of_seqAt hB hI0 hσt hj)
      (hT.isNatTree.mem_of_isSeqPrefix huT htu)

/-- `turnFormula false` says the `1`-child of `σ` dies at a length where the `0`-child still has
an extension in `T`; `turnFormula true` swaps the roles of `0` and `1`. -/
private def turnFormula (swap : Bool) : BareFormula L2 1 2 :=
  let dead : L2.Term (Empty ⊕ Fin 6) := if swap then &2 else &3
  let alive : L2.Term (Empty ⊕ Fin 6) := if swap then &3 else &2
  ∃ⁿ ∃ⁿ ∃ⁿ ∃ⁿ ∃ⁿ (
    L2.isBinarySeqCodeFormula (&0) (&1) ⊓
    L2.extendsSeqFormula (&0) (&1) 0 (&2) ⊓
    L2.extendsSeqFormula (&0) (&1) 1 (&3) ⊓
    L2.ltFormula (&1) (&4) ⊓
    .bdMem (L2.pairTerm (&4) (&5)) 1 ⊓
    noExtAtFormula (s := 1) dead (&4) (&5) ⊓
    ∼(noExtAtFormula (s := 1) alive (&4) (&5)))

private theorem isSigma01_turnFormula (swap : Bool) : (turnFormula swap).IsSigma0 1 :=
  .exN (.exN (.exN (.exN (.exN (.of_isSigma00 (by simp [isSigma00_noExtAtFormula]))))))

private theorem realize_turnFormula (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) {T : CodedSet M} {B : N → N}
    (hB_coded : M.IsCodedFun (codedUniv hCA) B) (swap : Bool) (σ : N) :
    (turnFormula swap).Realize M (Fin.snoc Fin.elim0 σ) ![T, hB_coded.graph] ↔
      ∃ l σ₀ σ₁ m : N, L2.IsBinarySeqCode σ l ∧ L2.ExtendsSeq σ l L2.zero σ₀ ∧
        L2.ExtendsSeq σ l L2.one σ₁ ∧ L2.lt l m ∧
        NoExtAt T B (if swap then σ₀ else σ₁) m ∧
        ¬ NoExtAt T B (if swap then σ₁ else σ₀) m := by
  have hg (m b : N) : L2.pair m b ∈ hB_coded.graph ↔ b = B m :=
    hB_coded.pair_mem_graph_iff hB hI0 (mem_codedUniv hCA m)
  have hsnoc (l σ₀ σ₁ m b : N) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc Fin.elim0 σ) l) σ₀) σ₁) m) b = ![σ, l, σ₀, σ₁, m, b] := by
    ext i; fin_cases i <;> rfl
  simp only [turnFormula, BareFormula.Realize, BoundedFormula.realize_exN,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_bdMem,
    L2.realize_isBinarySeqCodeFormula hB hI0, L2.realize_extendsSeqFormula hB hI0,
    L2.realize_ltFormula, L2.realize_pairTerm, L2.realize_zero, L2.realize_one,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    hsnoc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, hg]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ]
  refine exists_congr fun l => exists_congr fun σ₀ => exists_congr fun σ₁ =>
    exists_congr fun m => ?_
  have hno_iff (ρ : L2.Term (Empty ⊕ Fin 6)) (hb : B m = B m) :
      (noExtAtFormula (s := 1) ρ (&4) (&5)).Realize M ![σ, l, σ₀, σ₁, m, B m]
        ![T, hB_coded.graph] ↔
        NoExtAt T B (ρ.realize (Sum.elim Empty.elim ![σ, l, σ₀, σ₁, m, B m])) m :=
    realize_noExtAtFormula hB hI0 _ _ _ _ _ hb
  constructor
  · rintro ⟨b, ⟨⟨⟨⟨⟨⟨hbin, h0⟩, h1⟩, hlt⟩, rfl⟩, hd⟩, ha⟩⟩
    have hd' : NoExtAt T B (if swap then σ₀ else σ₁) m := by
      cases swap <;> exact (hno_iff _ rfl).mp hd
    have ha' : ¬ NoExtAt T B (if swap then σ₁ else σ₀) m := by
      cases swap <;> exact fun h => ha ((hno_iff _ rfl).mpr h)
    exact ⟨hbin, h0, h1, hlt, hd', ha'⟩
  · rintro ⟨hbin, h0, h1, hlt, hd, ha⟩
    refine ⟨B m, ⟨⟨⟨⟨⟨⟨hbin, h0⟩, h1⟩, hlt⟩, rfl⟩, ?_⟩, ?_⟩⟩
    · cases swap <;> exact (hno_iff _ rfl).mpr hd
    · cases swap <;> exact fun h => ha ((hno_iff _ rfl).mp h)

private theorem not_exists_turnFormula_both (hB : M ⊨ basicAxioms) (hI1 : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {T : CodedSet M} (hT : T.IsBinaryTree) {B : N → N}
    (hB_coded : M.IsCodedFun (codedUniv hCA) B)
    (hB_bound : ∀ k s : N, L2.IsBinarySeqCode s k → L2.lt s (B k)) :
    ¬ ∃ σ : N, (turnFormula false).Realize M (Fin.snoc Fin.elim0 σ) ![T, hB_coded.graph] ∧
      (turnFormula true).Realize M (Fin.snoc Fin.elim0 σ) ![T, hB_coded.graph] := by
  have hI0 := hI1.mono (sigma0kInd_mono zero_le_one)
  rintro ⟨σ, hF, hT'⟩
  obtain ⟨l, σ₀, σ₁, m, hbin, h₀, h₁, hlm, hd₁, ha₀⟩ :=
    (realize_turnFormula hB hI0 hCA hB_coded false σ).mp hF
  obtain ⟨l', σ₀', σ₁', m', hbin', h₀', h₁', hl'm', hd₀', ha₁'⟩ :=
    (realize_turnFormula hB hI0 hCA hB_coded true σ).mp hT'
  obtain rfl := hbin.isSeqCode.unique_length hB hI0 hbin'.isSeqCode
  obtain rfl := h₀.unique hB hI0 h₀'
  obtain rfl := h₁.unique hB hI0 h₁'
  have hb₀ : L2.IsBinarySeqCode σ₀ (L2.add l L2.one) := h₀.isBinarySeqCode hB hI0 hbin (.inl rfl)
  have hb₁ : L2.IsBinarySeqCode σ₁ (L2.add l L2.one) := h₁.isBinarySeqCode hB hI0 hbin (.inr rfl)
  have hlm_le := (L2.add_one_le_iff hB hI0).mpr hlm
  have hl'm'_le := (L2.add_one_le_iff hB hI0).mpr hl'm'
  rcases L2.lt_trichotomy hB hI0 m m' with hlt | rfl | hgt
  · exact ha₁' (noExtAt_mono hB hI1 hT hB_bound hb₁ hlm_le (L2.le_of_lt hlt) hd₁)
  · exact ha₀ hd₀'
  · exact ha₀ (noExtAt_mono hB hI1 hT hB_bound hb₀ hl'm'_le (L2.le_of_lt hgt) hd₀')

/-! ### Recursive path construction from a separator -/

open scoped Classical in
private noncomputable def nextNode (X : CodedSet M) (σ k : N) : N :=
  if h : L2.IsBinarySeqCode σ k ∧
      ∃ t : N, L2.ExtendsSeq σ k (if σ ∈ X then L2.zero else L2.one) t then
    Classical.choose h.2
  else
    L2.zero

private def nextNodeFormula : BareFormula L2 3 1 :=
  let bitExt := (.bdMem (&0) 0 ⊓ L2.extendsSeqFormula (&0) (&1) 0 (&2)) ⊔
    (∼(.bdMem (&0) 0) ⊓ L2.extendsSeqFormula (&0) (&1) 1 (&2))
  (L2.isBinarySeqCodeFormula (&0) (&1) ⊓ bitExt) ⊔
    (∼(L2.isBinarySeqCodeFormula (&0) (&1)) ⊓ (&2 =' 0))

open scoped Classical in
private theorem isCodedFun2_nextNode (hB : M ⊨ basicAxioms) (hI1 : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) (X : CodedSet M) :
    M.IsCodedFun2 (codedUniv hCA) (codedUniv hCA) (nextNode X) := by
  have hI0 := hI1.mono (sigma0kInd_mono zero_le_one)
  refine Model.isCodedFun2_of_sigma00_graph hB hI0 hCA nextNodeFormula
    (by simp [nextNodeFormula]) Fin.elim0 ![X] fun σ _ k _ t => ?_
  have hreal : nextNodeFormula.Realize M (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 σ) k) t) ![X] ↔
      (L2.IsBinarySeqCode σ k ∧ L2.ExtendsSeq σ k (if σ ∈ X then L2.zero else L2.one) t) ∨
        (¬ L2.IsBinarySeqCode σ k ∧ t = L2.zero) := by
    by_cases hX : σ ∈ X <;>
      simp [nextNodeFormula, hX, L2.realize_isBinarySeqCodeFormula hB hI0,
        L2.realize_extendsSeqFormula hB hI0, Fin.snoc]
  rw [hreal]
  by_cases hbin : L2.IsBinarySeqCode σ k
  · have hex : ∃ u : N, L2.ExtendsSeq σ k (if σ ∈ X then L2.zero else L2.one) u :=
      (L2.existsUnique_extendsSeq hB hI1 hbin.isSeqCode _).exists
    have hspec : L2.ExtendsSeq σ k (if σ ∈ X then L2.zero else L2.one) (nextNode X σ k) := by
      simp only [nextNode, hbin, hex, and_self, dite_true]
      exact Classical.choose_spec hex
    simp only [hbin, true_and, not_true_eq_false, false_and, or_false]
    exact ⟨fun ht => ht.unique hB hI0 hspec, fun h => h ▸ hspec⟩
  · simp [nextNode, hbin]

private def extIndFormula : BareFormula L2 1 3 :=
  ∀ⁿ ∀ⁿ ∀ⁿ (.bdMem (L2.pairTerm (&0) (&1)) 2 ⟹ .bdMem (L2.pairTerm (&2) (&3)) 1 ⟹
    L2.isBinarySeqCodeFormula (&1) (&0) ⊓
      (L2.leFormula (&0) (&2) ⟹ ∼(noExtAtFormula (s := 2) (&1) (&2) (&3))))

private theorem realize_extIndFormula (hB : M ⊨ basicAxioms) (hI1 : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {T : CodedSet M} (hT : T.IsBinaryTree) {B s : N → N}
    (hB_coded : M.IsCodedFun (codedUniv hCA) B) (hs_coded : M.IsCodedFun (codedUniv hCA) s)
    (hB_bound : ∀ k t : N, L2.IsBinarySeqCode t k → L2.lt t (B k)) (k : N) :
    extIndFormula.Realize M (Fin.snoc Fin.elim0 k) ![T, hB_coded.graph, hs_coded.graph] ↔
      L2.IsBinarySeqCode (s k) k ∧ T.IsExtendable (s k) := by
  have hI0 := hI1.mono (sigma0kInd_mono zero_le_one)
  have hsnoc (y m b : N) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 k) y) m) b = ![k, y, m, b] := by
    ext i; fin_cases i <;> rfl
  have hreal : extIndFormula.Realize M (Fin.snoc Fin.elim0 k)
        ![T, hB_coded.graph, hs_coded.graph] ↔
      L2.IsBinarySeqCode (s k) k ∧ ∀ m : N, L2.le k m → ¬ NoExtAt T B (s k) m := by
    simp only [extIndFormula, BareFormula.Realize, BoundedFormula.realize_allN,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      BoundedFormula.realize_bdMem, L2.realize_pairTerm,
      L2.realize_isBinarySeqCodeFormula hB hI0, L2.realize_leFormula,
      FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
      hsnoc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      hs_coded.pair_mem_graph_iff hB hI0 (mem_codedUniv hCA k),
      hB_coded.pair_mem_graph_iff hB hI0 (mem_codedUniv hCA _)]
    constructor
    · intro h
      refine ⟨(h (s k) L2.zero (B L2.zero) rfl rfl).1, fun m hkm hno => ?_⟩
      exact (h (s k) m (B m) rfl rfl).2 hkm
        ((realize_noExtAtFormula hB hI0 _ _ _ _ _ rfl).mpr hno)
    · rintro ⟨hbin, hno⟩ y m b rfl rfl
      exact ⟨hbin, fun hkm h => hno m hkm
        ((realize_noExtAtFormula hB hI0 _ _ _ _ _ rfl).mp h)⟩
  rw [hreal]
  refine and_congr_right fun hbin => ?_
  rw [← not_iff_not, ← exists_noExtAt_iff_not_isExtendable hB hI1 hT hB_bound hbin]
  push Not
  exact Iff.rfl

private theorem isExtendable_of_turn_sep (hB : M ⊨ basicAxioms) (hI1 : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {T : CodedSet M} (hT : T.IsBinaryTree) {B : N → N}
    (hB_coded : M.IsCodedFun (codedUniv hCA) B)
    (hB_bound : ∀ k t : N, L2.IsBinarySeqCode t k → L2.lt t (B k))
    {σ k σ₀ σ₁ : N} (hbin : L2.IsBinarySeqCode σ k)
    (h₀ : L2.ExtendsSeq σ k L2.zero σ₀) (h₁ : L2.ExtendsSeq σ k L2.one σ₁)
    (hor : T.IsExtendable σ₀ ∨ T.IsExtendable σ₁) (swap : Bool)
    (hno_turn : ¬ (turnFormula swap).Realize M (Fin.snoc Fin.elim0 σ) ![T, hB_coded.graph]) :
    T.IsExtendable (if swap then σ₀ else σ₁) := by
  have hI0 := hI1.mono (sigma0kInd_mono zero_le_one)
  have hb₀ : L2.IsBinarySeqCode σ₀ (L2.add k L2.one) := h₀.isBinarySeqCode hB hI0 hbin (.inl rfl)
  have hb₁ : L2.IsBinarySeqCode σ₁ (L2.add k L2.one) := h₁.isBinarySeqCode hB hI0 hbin (.inr rfl)
  by_contra hdead
  have halive : T.IsExtendable (if swap then σ₁ else σ₀) := by
    cases swap
    · exact hor.resolve_right hdead
    · exact hor.resolve_left hdead
  have hb_dead : L2.IsBinarySeqCode (if swap then σ₀ else σ₁) (L2.add k L2.one) := by
    cases swap <;> assumption
  have hb_alive : L2.IsBinarySeqCode (if swap then σ₁ else σ₀) (L2.add k L2.one) := by
    cases swap <;> assumption
  obtain ⟨m, hkm, hm⟩ :=
    (exists_noExtAt_iff_not_isExtendable hB hI1 hT hB_bound hb_dead).mpr hdead
  exact hno_turn <| (realize_turnFormula hB hI0 hCA hB_coded swap σ).mpr
    ⟨k, σ₀, σ₁, m, hbin, h₀, h₁, (L2.add_one_le_iff hB hI0).mp hkm, hm, fun hno_a =>
      (exists_noExtAt_iff_not_isExtendable hB hI1 hT hB_bound hb_alive).mp
        ⟨m, hkm, hno_a⟩ halive⟩

open scoped Classical in
private theorem exists_extendable_nodeSeq (hM : M ⊨ RCA0) {T X : CodedSet M}
    (hT : T.IsInfiniteBinaryTree) {B : N → N}
    (hB_coded : M.IsCodedFun (codedUniv (models_sigma0kCA_zero_of_models_RCA0 hM)) B)
    (hB_bound : ∀ k s : N, L2.IsBinarySeqCode s k → L2.lt s (B k))
    (hsep : ∀ σ : N,
      ((turnFormula false).Realize M (Fin.snoc Fin.elim0 σ) ![T, hB_coded.graph] → σ ∈ X) ∧
      ((turnFormula true).Realize M (Fin.snoc Fin.elim0 σ) ![T, hB_coded.graph] → σ ∉ X)) :
    ∃ s : N → N, M.IsCodedFun (codedUniv (models_sigma0kCA_zero_of_models_RCA0 hM)) s ∧
      s L2.zero = L2.zero ∧
      (∀ k : N, L2.ExtendsSeq (s k) k (if s k ∈ X then L2.zero else L2.one) (s (L2.add k L2.one))) ∧
      (∀ k : N, L2.IsBinarySeqCode (s k) k ∧ T.IsExtendable (s k)) := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI1 := (models_RCA0_iff.mp hM).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA := models_sigma0kCA_zero_of_models_RCA0 hM
  obtain ⟨s, hs_coded, hs0, hssucc⟩ := exists_primrec_unary hM (codedUniv hCA) (mem_codedUniv hCA)
    L2.zero (nextNode X) (isCodedFun2_nextNode hB hI1 hCA X)
  have hstep_ext (k : N) (hbin : L2.IsBinarySeqCode (s k) k) :
      L2.ExtendsSeq (s k) k (if s k ∈ X then L2.zero else L2.one) (s (L2.add k L2.one)) := by
    rw [hssucc k]
    have hex : ∃ u : N, L2.ExtendsSeq (s k) k (if s k ∈ X then L2.zero else L2.one) u :=
      (L2.existsUnique_extendsSeq hB hI1 hbin.isSeqCode _).exists
    simp only [nextNode, hbin, hex, and_self, dite_true]
    exact Classical.choose_spec hex
  have hind : ∀ k : N, L2.IsBinarySeqCode (s k) k ∧ T.IsExtendable (s k) :=
    induction_of_models_pi0kInd (models_pi01Ind hM) extIndFormula
      (.allN (.allN (.allN (.of_isSigma00 (by simp [isSigma00_noExtAtFormula])))))
      Fin.elim0 ![T, hB_coded.graph, hs_coded.graph]
      (realize_extIndFormula hB hI1 hCA hT.isBinaryTree hB_coded hs_coded hB_bound)
      (by rw [hs0]; exact ⟨L2.isBinarySeqCode_zero_zero hB,
        hT.isInfiniteNatTree.isExtendable_zero hB hI0⟩)
      fun k ⟨hbin, hext⟩ => by
        obtain ⟨σ₀, h₀, -⟩ := L2.existsUnique_extendsSeq hB hI1 hbin.isSeqCode L2.zero
        obtain ⟨σ₁, h₁, -⟩ := L2.existsUnique_extendsSeq hB hI1 hbin.isSeqCode L2.one
        have hor := isExtendable_child_or hB hI1 hT.isBinaryTree hB_bound hbin hext h₀ h₁
        by_cases hX : s k ∈ X
        · have hchoice : L2.ExtendsSeq (s k) k L2.zero (s (L2.add k L2.one)) := by
            simpa only [hX, ite_true] using hstep_ext k hbin
          rw [hchoice.unique hB hI0 h₀]
          exact ⟨h₀.isBinarySeqCode hB hI0 hbin (.inl rfl),
            isExtendable_of_turn_sep hB hI1 hCA hT.isBinaryTree hB_coded hB_bound hbin h₀ h₁ hor
              true fun h => (hsep (s k)).2 h hX⟩
        · have hchoice : L2.ExtendsSeq (s k) k L2.one (s (L2.add k L2.one)) := by
            simpa only [hX, ite_false] using hstep_ext k hbin
          rw [hchoice.unique hB hI0 h₁]
          exact ⟨h₁.isBinarySeqCode hB hI0 hbin (.inr rfl),
            isExtendable_of_turn_sep hB hI1 hCA hT.isBinaryTree hB_coded hB_bound hbin h₀ h₁ hor
              false fun h => hX ((hsep (s k)).1 h)⟩
  exact ⟨s, hs_coded, hs0, fun k => hstep_ext k (hind k).1, hind⟩

private theorem isSeqPrefix_of_le_nodeSeq (hM : M ⊨ RCA0) {s : N → N}
    (hs_coded : M.IsCodedFun (codedUniv (models_sigma0kCA_zero_of_models_RCA0 hM)) s)
    (hs_bin : ∀ k : N, L2.IsBinarySeqCode (s k) k)
    (hs_step : ∀ k : N, L2.IsSeqPrefix (s k) (s (L2.add k L2.one)))
    {k₁ k₂ : N} (hle : L2.le k₁ k₂) : L2.IsSeqPrefix (s k₁) (s k₂) := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI1 := (models_RCA0_iff.mp hM).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA := models_sigma0kCA_zero_of_models_RCA0 hM
  let indF : BareFormula L2 3 1 :=
    ∃ⁿ (.bdMem (L2.pairTerm (&0 + &2) (&3)) 0 ⊓ L2.isSeqPrefixFormula (&1) (&3))
  have hadd : ∀ d : N, L2.IsSeqPrefix (s k₁) (s (L2.add k₁ d)) :=
    induction_of_models_sigma0kInd hI1 indF (.exN (.of_isSigma00 (by simp)))
      ![k₁, s k₁] ![hs_coded.graph]
      (P := fun d => L2.IsSeqPrefix (s k₁) (s (L2.add k₁ d)))
      (fun d => by
        simp [indF, hs_coded.pair_mem_graph_iff hB hI0 (mem_codedUniv hCA _),
          L2.realize_isSeqPrefixFormula hB hI0])
      (by
        rw [L2.add_zero hB]
        exact L2.IsSeqPrefix.refl (hs_bin k₁).isSeqCode)
      (fun d ih => by
        rw [L2.add_add_one hB]
        exact ih.trans hB hI0 (hs_step (L2.add k₁ d)))
  rcases (L2.le_def k₁ k₂).mp hle with hlt | rfl
  · obtain ⟨d, -, rfl⟩ := L2.exists_eq_add_of_lt hB hI0 hlt
    rw [L2.add_assoc hB hI0]
    exact hadd (L2.add d L2.one)
  · simpa [L2.add_zero hB] using hadd L2.zero

private theorem exists_isPath_of_models_sigma01Sep (hM : M ⊨ RCA0) (hS : M ⊨ sigma01Sep)
    {T : CodedSet M} (hT : T.IsInfiniteBinaryTree) : ∃ f : CodedSet M, f.IsPath T := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI1 := (models_RCA0_iff.mp hM).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA := models_sigma0kCA_zero_of_models_RCA0 hM
  obtain ⟨B, hB_coded, hB_bound⟩ := exists_isBinarySeqCode_bound hM
  obtain ⟨X, hX⟩ := (M.satisfies_sepInstance (turnFormula false) (turnFormula true)).mp
    (models_sigma01Sep_iff.mp hS 0 2 (turnFormula false) (turnFormula true)
      (isSigma01_turnFormula false) (isSigma01_turnFormula true))
    Fin.elim0 ![T, hB_coded.graph]
    (not_exists_turnFormula_both hB hI1 hCA hT.isBinaryTree hB_coded hB_bound)
  obtain ⟨s, hs_coded, -, hs_step, hs_ind⟩ :=
    exists_extendable_nodeSeq hM hT hB_coded hB_bound fun σ => by
      simpa only [Matrix.Fin.snoc_vecEmpty] using hX σ
  let chiX : N → N := open scoped Classical in fun v => if v ∈ X then L2.zero else L2.one
  have hchi_coded : M.IsCodedFun (codedUniv hCA) chiX :=
    Model.isCodedFun_of_sigma00_graph hB hI0 hCA
      ((.bdMem (&0) 0 ⊓ (&1 =' 0)) ⊔ (∼(.bdMem (&0) 0) ⊓ (&1 =' 1)))
      (by simp) Fin.elim0 ![X] fun v _ y => by
        by_cases hv : v ∈ X <;> simp [chiX, hv, Fin.snoc]
  have hf_coded : M.IsCodedFun (codedUniv hCA) (chiX ∘ s) :=
    hs_coded.comp hB hI0 (models_RCA0_iff.mp hM).2.2 hchi_coded fun _ _ => mem_codedUniv hCA _
  refine ⟨hf_coded.graph, (CodedSet.isPath_def _ _).mpr ⟨?_, ?_⟩⟩
  · refine (CodedSet.isNatPath_iff_pair_and_prefixes hB hI0).mpr ⟨?_, fun k => ?_⟩
    · intro p hp
      obtain ⟨i, -, rfl⟩ := hf_coded.mem_graph.mp hp
      exact ⟨i, chiX (s i), rfl⟩
    · refine ⟨s k, (hs_ind k).2.mem hT.isBinaryTree.isNatTree, (hs_ind k).1.isSeqCode,
        fun i j hik => ?_⟩
      rw [hf_coded.pair_mem_graph_iff hB hI0 (mem_codedUniv hCA i)]
      have hpref := isSeqPrefix_of_le_nodeSeq hM hs_coded (fun m => (hs_ind m).1)
        (fun m => (hs_step m).isSeqPrefix hB) ((L2.add_one_le_iff hB hI0).mpr hik)
      have hagree := ((L2.isSeqPrefix_iff_of_isSeqCode hB hI0 (hs_ind (L2.add i L2.one)).1.isSeqCode
        (hs_ind k).1.isSeqCode).mp hpref).2 i j (L2.lt_add_one hB i)
      rw [← hagree, (hs_step i).seqAt_iff hB hI0]
      simp only [L2.lt_irrefl hB hI0, false_and, true_and, false_or, Function.comp_apply, chiX]
  · intro i j hij
    rw [hf_coded.pair_mem_graph_iff hB hI0 (mem_codedUniv hCA i)] at hij
    by_cases hv : s i ∈ X <;> simp [chiX, hv, hij]

/-! ### Equivalence theorems -/

/-- Every model of `WKL₀` satisfies `Σ⁰₁` separation [S, IV.4.4]. -/
theorem models_sigma01Sep_of_models_WKL0 (hM : M ⊨ WKL0) : M ⊨ sigma01Sep := by
  obtain ⟨hR, hW⟩ := models_WKL0_iff.mp hM
  exact models_sigma01Sep_of_forall_exists_path (models_RCA0_iff.mp hR).1
    (models_RCA0_iff.mp hR).2.1 (models_sigma0kCA_zero_of_models_RCA0 hR)
    ((Model.modelsWKL_def M).mp hW)

/-- Over `basicAxioms` and `Σ⁰₁` induction, `Σ⁰₁` separation implies `WKL₀` [S, IV.4.4]. -/
theorem models_WKL0_of_models_sigma01Sep (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hS : M ⊨ sigma01Sep) : M ⊨ WKL0 := by
  have hR : M ⊨ RCA0 := models_RCA0_iff.mpr ⟨hB, hI, models_delta01CA_of_models_sigma01Sep hS⟩
  exact models_WKL0_iff.mpr ⟨hR, (Model.modelsWKL_def M).mpr fun _ hT =>
    exists_isPath_of_models_sigma01Sep hR hS hT⟩

/-- Over `basicAxioms` and `Σ⁰₁` induction (in particular, over `RCA₀`), `WKL₀` is equivalent to
`Σ⁰₁` separation [S, IV.4.4]. -/
theorem models_WKL0_iff_sigma01Sep (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1) :
    M ⊨ WKL0 ↔ M ⊨ sigma01Sep :=
  ⟨models_sigma01Sep_of_models_WKL0, models_WKL0_of_models_sigma01Sep hB hI⟩

/-- A second-order model satisfies `WKL₀` if and only if it satisfies `RCA₀ ∪ sigma01Sep`
[S, IV.4.4]. -/
theorem models_WKL0_iff_models_RCA0_union_sigma01Sep :
    M ⊨ WKL0 ↔ M ⊨ RCA0 ∪ sigma01Sep := by
  rw [Theory.model_union_iff]
  exact ⟨fun h => ⟨models_RCA0_of_models_WKL0 h, models_sigma01Sep_of_models_WKL0 h⟩,
    fun ⟨hR, hS⟩ => models_WKL0_of_models_sigma01Sep (models_RCA0_iff.mp hR).1
      (models_RCA0_iff.mp hR).2.1 hS⟩

/-- `WKL₀` semantically entails `Σ⁰₁` separation [S, IV.4.4]. -/
theorem WKL0_entailsTheory_sigma01Sep : WKL0.EntailsTheory sigma01Sep :=
  Theory.entailsTheory_def.mpr fun _ _ _ hM => models_sigma01Sep_of_models_WKL0 hM

/-- `RCA₀ ∪ sigma01Sep` semantically entails `WKL₀` [S, IV.4.4]. -/
theorem RCA0_union_sigma01Sep_entailsTheory_WKL0 :
    (RCA0 ∪ sigma01Sep).EntailsTheory WKL0 :=
  Theory.entailsTheory_def.mpr fun _ _ _ hM =>
    models_WKL0_iff_models_RCA0_union_sigma01Sep.mpr hM

/-- Over `basicAxioms`, `Σ⁰₁` induction, and `Σ⁰₀` comprehension (in particular, over `RCA₀`),
`WKL₀` is equivalent to separating disjoint ranges of total coded injections [S, IV.4.4]. -/
theorem models_WKL0_iff_injective_range_separation (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 1) (hCA : M ⊨ sigma0kCA 0) :
    M ⊨ WKL0 ↔
      ∀ f g : N → N, M.IsCodedFun (codedUniv hCA) f → M.IsCodedFun (codedUniv hCA) g →
        Function.Injective f → Function.Injective g → Disjoint (Set.range f) (Set.range g) →
        ∃ X : CodedSet M, ∀ i, f i ∈ X ∧ g i ∉ X :=
  (models_WKL0_iff_sigma01Sep hB hI).trans
    (models_sigma01Sep_iff_injective_range_separation hB
      (models_setInd_of_models_sigma0kInd hI) hCA)

end TauCeti.SecondOrderArithmetic
