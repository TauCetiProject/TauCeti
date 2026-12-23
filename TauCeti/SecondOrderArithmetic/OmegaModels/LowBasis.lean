/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Join
public import TauCeti.Computability.Jump.Low
public import TauCeti.SetTheory.Descriptive.WellFoundedTree
import TauCeti.Computability.Hierarchy.Post
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.BitString
import TauCeti.Computability.SingleOracle.Relative
import TauCeti.Data.List.Sections

/-!
# The Relativized Low Basis Theorem

This file proves the **Relativized Low Basis Theorem** of Jockusch and Soare: for any oracle
`X : Set ℕ` and any infinite `X`-computable binary tree `T : Descriptive.tree Bool`, there is an
infinite path `f ∈ Descriptive.Tree.body T` whose coded set `Y = {n | f n = true}` satisfies
`(Y.join X).jump ≤_T X.jump`.

The proof builds a decreasing sequence of infinite subtrees `T = T₀ ⊇ T₁ ⊇ …` by `Π⁰₁`-forcing,
deciding membership of `e` in `({n | f n = true}.join X)'` at stage `e`. Given the finite set
`F_e` of indices forced to diverge before stage `e`, the filtered subtree `T_{F_e}` removes all
nodes `w` at which some `e' ∈ F_e` halts within fuel `|w|` against the partial parity join of `w`
and `X`.
By compactness over the finite alphabet `Bool`, finiteness of `T_{F_e ∪ {e}}` is a `Σ⁰₁(X)`
condition (some level is empty, checked over all binary lists of that length), hence decidable in
`X'`. At stage `e`, if `T_{F_e ∪ {e}}` is infinite we force `e` to diverge by setting
`F_{e+1} = F_e ∪ {e}`; otherwise we leave `F_{e+1} = F_e`, ensuring every path through `T_{F_e}`
makes `e` halt. Compactness yields a common path `f` through all `T_{F_e}`, and `X'` decides
`e ∈ ({n | f n = true}.join X)'` directly by simulating the forcing construction.

## Main results

* `TauCeti.SecondOrderArithmetic.low_basis_theorem`: every infinite `X`-computable binary tree
  has an infinite path `f ∈ Descriptive.Tree.body T` with
  `({n | f n = true}.join X).jump ≤_T X.jump`.
* `TauCeti.SecondOrderArithmetic.low_basis_theorem_turingEquivalent`: strengthened to Turing
  equivalence `({n | f n = true}.join X).jump ≡_T X.jump`.
* `TauCeti.SecondOrderArithmetic.exists_low_join_path`: if `X` is low, every infinite
  `X`-computable binary tree has a path `f ∈ Descriptive.Tree.body T` such that
  `{n | f n = true}.join X` is low.
* `TauCeti.SecondOrderArithmetic.exists_low_path`: unrelativized Low Basis Theorem—every
  infinite computable binary tree has a low infinite path.

## References

* C. G. Jockusch and R. I. Soare, *Π⁰₁ classes and degrees of theories*, Trans. Amer. Math. Soc.
  173 (1972), 33–56, Theorem 2.1.
* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, Theorem VIII.2.16.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, Theorem 2.8.18.
-/

public section

namespace TauCeti.SecondOrderArithmetic

open TauCeti.Oracle.Single TauCeti.ArithmeticalHierarchy

/-- Whether program `e` halts on input `e` within fuel `w.length` against the partial parity join
of the binary prefix `w` with `X`. -/
private noncomputable def haltsAt (X : Set ℕ) (e : ℕ) (w : List Bool) : Bool :=
  (Code.evaln (Code.prefixJoinAnswers X w) w.length (Denumerable.ofNat Code e) e).isSome

private theorem haltsAt_of_isPrefix {X : Set ℕ} {e : ℕ} {u v : List Bool} (huv : u <+: v)
    (h : haltsAt X e u = true) : haltsAt X e v = true := by
  unfold haltsAt at h ⊢
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 h
  have hd' : Code.evaln (Code.prefixJoinAnswers X v) u.length (Denumerable.ofNat Code e) e =
      some d :=
    Code.evaln_eq_some_of_eqOn hd fun z hz => by
      have hzu : z < u.length := (Set.mem_Iio.1 hz).trans_le (Code.evaln_use_le hd)
      exact (Code.prefixJoinAnswers_of_prefix huv (by omega)).symm
  exact Option.isSome_iff_exists.2 ⟨d, Code.evaln_mono huv.length_le hd'⟩

private theorem mem_jump_join_iff_exists_haltsAt (X : Set ℕ) (f : ℕ → Bool) (e : ℕ) :
    e ∈ ({n | f n = true}.join X).jump ↔
      ∃ m : ℕ, haltsAt X e (Descriptive.Tree.initialSegment f m) = true := by
  have hanswers : ∀ z y, Code.setAnswers ({n | f n = true}.join X) z = some y ↔
      y ∈ ({n | f n = true}.join X).oracle z := fun z y => by
    rw [Code.setAnswers_apply, Set.oracle_apply, Option.some.injEq, Part.mem_some_iff, eq_comm]
  have hExt : ∀ m, ({n | f n = true} : Set ℕ).ExtendsBits
      (Descriptive.Tree.initialSegment f m) := fun m =>
    Set.extendsBits_iff_getElem.2 fun i _ => by simp [Descriptive.Tree.initialSegment_def]
  rw [Set.mem_jump, Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨k, d, hd, -⟩ := (Code.mem_eval_iff_exists_evaln hanswers).1 hy
    refine ⟨k, Option.isSome_iff_exists.2 ⟨d, ?_⟩⟩
    rw [Descriptive.Tree.length_initialSegment]
    exact Code.evaln_eq_some_of_eqOn hd fun z hz => by
      have hzk : z < k := (Set.mem_Iio.1 hz).trans_le (Code.evaln_use_le hd)
      exact Code.setAnswers_join_eq_prefixJoinAnswers_of_extendsBits (hExt k)
        (by rw [Descriptive.Tree.length_initialSegment]; omega)
  · rintro ⟨m, hm⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hm
    rw [Descriptive.Tree.length_initialSegment] at hd
    refine ⟨d.output, (Code.mem_eval_iff_exists_evaln hanswers).2 ⟨m, d, ?_, rfl⟩⟩
    exact Code.evaln_eq_some_of_eqOn hd fun z hz => by
      have hzm : z < m := (Set.mem_Iio.1 hz).trans_le (Code.evaln_use_le hd)
      exact (Code.setAnswers_join_eq_prefixJoinAnswers_of_extendsBits (hExt m)
        (by rw [Descriptive.Tree.length_initialSegment]; omega)).symm

private theorem computableIn₂_haltsAt (X : Set ℕ) : ComputableIn₂ {X.oracle} (haltsAt X) := by
  have hargs : ComputableIn {X.oracle} fun p : ℕ × List Bool =>
      (p.2, p.2.length, Denumerable.ofNat Code p.1, p.1) :=
    ComputableIn.snd.pair
      ((Primrec.list_length.computableIn.comp ComputableIn.snd).pair
        (((Primrec.ofNat Code).computableIn.comp ComputableIn.fst).pair ComputableIn.fst))
  exact Primrec.option_isSome.computableIn.comp
    ((Code.computableIn_evaln_option (Code.computableIn₂_prefixJoinAnswers X)).comp hargs)

/-- The subtree of `T` consisting of nodes at which no program `e ∈ F` halts within fuel `w.length`
against `Code.prefixJoinAnswers X w`. -/
private noncomputable def filteredTree (X : Set ℕ) (T : Descriptive.tree Bool) (F : Finset ℕ) :
    Descriptive.tree Bool :=
  ⟨{w ∈ (T : Set (List Bool)) | ∀ e ∈ F, haltsAt X e w = false}, fun w a ⟨hwT, hwF⟩ =>
    ⟨T.prop hwT, fun e he => by
      cases h : haltsAt X e w with
      | false => rfl
      | true =>
        have := haltsAt_of_isPrefix (List.prefix_append w [a]) h
        rw [hwF e he] at this
        cases this⟩⟩

private theorem mem_filteredTree {X : Set ℕ} {T : Descriptive.tree Bool} {F : Finset ℕ}
    {w : List Bool} : w ∈ filteredTree X T F ↔ w ∈ T ∧ ∀ e ∈ F, haltsAt X e w = false :=
  Iff.rfl

private theorem filteredTree_anti {X : Set ℕ} {T : Descriptive.tree Bool} {F₁ F₂ : Finset ℕ}
    (h : F₁ ⊆ F₂) : filteredTree X T F₂ ≤ filteredTree X T F₁ := fun _ hw =>
  mem_filteredTree.2 ⟨(mem_filteredTree.1 hw).1, fun e he => (mem_filteredTree.1 hw).2 e (h he)⟩

private theorem isSigma_zero_notMem_filteredTree {X : Set ℕ} {T : Descriptive.tree Bool}
    (hTc : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle) :
    IsSigma X 0 fun p : ℕ × List Bool =>
      p.2 ∉ filteredTree X T (Finset.equivBitIndices p.1) := by
  have hmemT : IsSigma X 0 (fun w : List Bool => w ∈ (T : Set (List Bool))) :=
    ((isSigma_zero_mem_iff_turingReducible.2 hTc).preimage Primrec.encode.computableIn).of_eq
      fun _ => Encodable.encode_injective.mem_set_image
  have htestBit : IsSigma X 0 fun r : (ℕ × List Bool) × ℕ =>
      r.2 ∈ Finset.equivBitIndices r.1.1 :=
    (isSigma_zero_empty_iff_computablePred.2
      (Primrec.mem_equivBitIndices.comp
        (Primrec.fst.comp Primrec.fst) Primrec.snd).computablePred).of_empty
  have hhalts₀ : IsSigma X 0 fun q : ℕ × List Bool => haltsAt X q.1 q.2 = false :=
    isSigma_zero_iff.2 ⟨fun q => !(haltsAt X q.1 q.2),
      ComputableIn.comp (f := Bool.not) (g := fun q : ℕ × List Bool => haltsAt X q.1 q.2)
        Primrec.not.computableIn (computableIn₂_haltsAt X),
      fun _ => by simp⟩
  have hhalts : IsSigma X 0 fun r : (ℕ × List Bool) × ℕ => haltsAt X r.2 r.1.2 = false :=
    hhalts₀.preimage (ComputableIn.snd.pair (ComputableIn.snd.comp ComputableIn.fst))
  have hF : IsSigma X 0 fun p : ℕ × List Bool =>
      ∀ e ∈ Finset.equivBitIndices p.1, haltsAt X e p.2 = false :=
    ((IsSigma.imp (isPi_zero_iff.2 htestBit) hhalts).forall_lt ComputableIn.fst).of_eq fun p =>
      ⟨fun h e he => h e (e.lt_two_pow_self.trans_le
          (Nat.ge_two_pow_of_testBit (by simpa using he))) he,
        fun h e _ he => h e he⟩
  exact (isSigma_not_iff.2 (isPi_zero_iff.2 ((hmemT.preimage ComputableIn.snd).and hF))).of_eq
    fun _ => not_congr mem_filteredTree.symm

private theorem isSigma_one_finite_filteredTree {X : Set ℕ} {T : Descriptive.tree Bool}
    (hTc : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle) :
    IsSigma X 1 fun code : ℕ =>
      (filteredTree X T (Finset.equivBitIndices code) : Set (List Bool)).Finite := by
  let words : ℕ → List (List Bool) := fun m => (List.replicate m [false, true]).sections
  have hwords : Primrec words :=
    Primrec.list_sections.comp
      (Primrec.list_replicate.comp Primrec.id (Primrec.const [false, true]))
  have hmem_words : ∀ m (w : List Bool), w ∈ words m ↔ w.length = m := fun m w => by
    simp [words, List.mem_sections_replicate]
  have hf : Primrec fun p : (ℕ × ℕ) × ℕ => (p.1.1, (words p.1.2).getD p.2 []) :=
    (Primrec.fst.comp Primrec.fst).pair
      ((Primrec.list_getD []).comp (hwords.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have hnotAt := IsSigma.preimage (isSigma_zero_notMem_filteredTree hTc)
    (hf.computableIn (O := {X.oracle}))
  have hlen : ComputableIn {X.oracle} fun p : ℕ × ℕ => (words p.2).length :=
    (Primrec.list_length.comp (hwords.comp Primrec.snd)).computableIn
  have hbound := IsSigma.forall_lt hnotAt hlen
  have hiff : ∀ p : ℕ × ℕ,
      (∀ i < (words p.2).length,
        (words p.2).getD i [] ∉ filteredTree X T (Finset.equivBitIndices p.1)) ↔
      (∀ w : List Bool, w.length = p.2 →
        w ∉ filteredTree X T (Finset.equivBitIndices p.1)) := by
    rintro ⟨c, m⟩
    refine ⟨fun h w hw => ?_, fun h i hi => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hmem_words m w).2 hw)
      simpa [List.getD_eq_getElem?_getD, hi] using h i hi
    · simpa [List.getD_eq_getElem?_getD, hi] using h _ ((hmem_words m _).1 (List.getElem_mem hi))
  have hlevel : IsPi X 0 fun p : ℕ × ℕ => ∀ w : List Bool, w.length = p.2 →
      w ∉ filteredTree X T (Finset.equivBitIndices p.1) :=
    (isPi_zero_iff (Z := X) (α := ℕ × ℕ)).2 (hbound.of_eq hiff)
  exact isSigma_succ_iff.2 ⟨_, hlevel, fun code =>
    Descriptive.Tree.finite_iff_exists_forall_length_notMem _⟩

/-- Binary finite-set code of the indices forced to diverge before stage `e`, given a decision
procedure `finDec` for finiteness of filtered subtrees. -/
private def forcingStageCode (finDec : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | e + 1 =>
    let c := forcingStageCode finDec e
    cond (finDec (c ||| 2 ^ e)) c (c ||| 2 ^ e)

private theorem computableIn_forcingStageCode {O : Set (ℕ →. ℕ)} {finDec : ℕ → Bool}
    (hfinDec : ComputableIn O finDec) : ComputableIn O (forcingStageCode finDec) := by
  let step : ℕ → ℕ → ℕ := fun e c => cond (finDec (c ||| 2 ^ e)) c (c ||| 2 ^ e)
  have hstep : ComputableIn₂ O fun (_ : ℕ) (p : ℕ × ℕ) => step p.1 p.2 := by
    have hlor : ComputableIn O fun q : ℕ × (ℕ × ℕ) => q.2.2 ||| 2 ^ q.2.1 :=
      (Primrec.nat_lor.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))).computableIn
    exact (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).computableIn.comp
        ((hfinDec.comp hlor).pair ((ComputableIn.snd.comp ComputableIn.snd).pair hlor))
  refine (ComputableIn.nat_rec (f := id) (g := fun _ : ℕ => 0)
    (h := fun (_ : ℕ) (p : ℕ × ℕ) => step p.1 p.2)
    ComputableIn.id (ComputableIn.const 0) hstep).of_eq fun e => congrArg Part.some ?_
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [id_eq] at ih ⊢
    rw [forcingStageCode, ← ih]

private theorem forcingStageCode_subset_succ (finDec : ℕ → Bool) (e : ℕ) :
    Finset.equivBitIndices (forcingStageCode finDec e) ⊆
      Finset.equivBitIndices (forcingStageCode finDec (e + 1)) := by
  simp only [forcingStageCode]
  cases finDec (forcingStageCode finDec e ||| 2 ^ e)
  · rw [Bool.cond_false, show Finset.equivBitIndices (forcingStageCode finDec e ||| 2 ^ e) =
        insert e (Finset.equivBitIndices (forcingStageCode finDec e)) by
      rw [← Finset.equivBitIndices.eq_symm_apply,
        Finset.equivBitIndices_symm_insert, Equiv.symm_apply_apply]]
    exact Finset.subset_insert _ _
  · rw [Bool.cond_true]

private theorem mem_forcingStageCode_succ_of_false {finDec : ℕ → Bool} {e : ℕ}
    (h : finDec (forcingStageCode finDec e ||| 2 ^ e) = false) :
    e ∈ Finset.equivBitIndices (forcingStageCode finDec (e + 1)) := by
  simp only [forcingStageCode, h, Bool.cond_false]
  rw [show Finset.equivBitIndices (forcingStageCode finDec e ||| 2 ^ e) =
      insert e (Finset.equivBitIndices (forcingStageCode finDec e)) by
    rw [← Finset.equivBitIndices.eq_symm_apply,
      Finset.equivBitIndices_symm_insert, Equiv.symm_apply_apply]]
  exact Finset.mem_insert_self _ _

private theorem infinite_filteredTree_forcingStageCode {X : Set ℕ} {T : Descriptive.tree Bool}
    (hinf : (T : Set (List Bool)).Infinite) {finDec : ℕ → Bool}
    (hiff : ∀ code, finDec code = true ↔
      (filteredTree X T (Finset.equivBitIndices code) : Set (List Bool)).Finite) (e : ℕ) :
    (filteredTree X T (Finset.equivBitIndices (forcingStageCode finDec e)) :
      Set (List Bool)).Infinite := by
  induction e with
  | zero =>
    have h0 : Finset.equivBitIndices (forcingStageCode finDec 0) = ∅ := by
      ext x; simp [forcingStageCode]
    rw [h0]
    have htop : (filteredTree X T ∅ : Set (List Bool)) = (T : Set (List Bool)) := by
      ext w
      exact (mem_filteredTree (F := ∅)).trans (by simp)
    rwa [htop]
  | succ e ih =>
    simp only [forcingStageCode]
    cases h : finDec (forcingStageCode finDec e ||| 2 ^ e) with
    | true => rw [Bool.cond_true]; exact ih
    | false =>
      rw [Bool.cond_false]
      intro hfin
      have htrue := (hiff _).2 hfin
      rw [h] at htrue
      cases htrue

/-- **Relativized Low Basis Theorem** (Jockusch–Soare): every infinite `X`-computable binary tree
has an infinite path `f ∈ Descriptive.Tree.body T` such that
`({n | f n = true}.join X).jump ≤_T X.jump`. -/
theorem low_basis_theorem (X : Set ℕ) (T : Descriptive.tree Bool)
    (hinf : (T : Set (List Bool)).Infinite)
    (hTc : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle) :
    ∃ f ∈ Descriptive.Tree.body T,
      TuringReducible ({n | f n = true}.join X).jump.oracle X.jump.oracle := by
  obtain ⟨finDec, hfinDec, hfinDec_iff⟩ :=
    isSigma_zero_iff.1 (isDelta_two_iff_isSigma_zero_jump.1
      (isSigma_one_finite_filteredTree hTc).delta_succ)
  let stageCode : ℕ → ℕ := forcingStageCode finDec
  let dec : ℕ → Bool := fun e => finDec (stageCode e ||| 2 ^ e)
  have hdec_comp : ComputableIn {X.jump.oracle} dec :=
    hfinDec.comp <| Primrec.nat_lor.computableIn.comp
      ((computableIn_forcingStageCode hfinDec).pair (Primrec.nat_pow.computableIn.comp
        ((ComputableIn.const 2).pair ComputableIn.id)))
  have hmono_F : Monotone fun e => Finset.equivBitIndices (stageCode e) :=
    monotone_nat_of_le_succ (forcingStageCode_subset_succ finDec)
  let subTree : ℕ → Descriptive.tree Bool := fun e =>
    filteredTree X T (Finset.equivBitIndices (stageCode e))
  have hanti : Antitone subTree := fun _ _ h => filteredTree_anti (hmono_F h)
  obtain ⟨f, hf⟩ := Descriptive.Tree.nonempty_iInter_body_of_antitone_infinite hanti
    (infinite_filteredTree_forcingStageCode hinf hfinDec_iff)
  refine ⟨f, Descriptive.Tree.body_mono (fun _ hw => (mem_filteredTree.1 hw).1)
    (Set.mem_iInter.1 hf 0), ?_⟩
  refine (isSigma_zero_mem_iff_turingReducible (Z := X.jump)
    (C := ({n | f n = true}.join X).jump)).1 (isSigma_zero_iff.2 ⟨dec, hdec_comp, fun e => ?_⟩)
  constructor
  · intro htrue
    have hfin := (hfinDec_iff _).1 htrue
    rw [show Finset.equivBitIndices (stageCode e ||| 2 ^ e) =
        insert e (Finset.equivBitIndices (stageCode e)) by
      rw [← Finset.equivBitIndices.eq_symm_apply,
        Finset.equivBitIndices_symm_insert, Equiv.symm_apply_apply]] at hfin
    obtain ⟨m, hm⟩ := (Descriptive.Tree.finite_iff_exists_forall_length_notMem _).1 hfin
    have hnot := hm (Descriptive.Tree.initialSegment f m)
      (Descriptive.Tree.length_initialSegment f m)
    have hmem := mem_filteredTree.1 (Descriptive.Tree.mem_body.1 (Set.mem_iInter.1 hf e) m)
    have hhalt : haltsAt X e (Descriptive.Tree.initialSegment f m) = true := by
      by_contra hne
      have hf' := Bool.eq_false_iff.2 hne
      exact hnot (mem_filteredTree.2 ⟨hmem.1, fun e' he' =>
        (Finset.mem_insert.1 he').elim (fun h => h ▸ hf') (hmem.2 e')⟩)
    exact (mem_jump_join_iff_exists_haltsAt X f e).2 ⟨m, hhalt⟩
  · intro he
    obtain ⟨m, hm⟩ := (mem_jump_join_iff_exists_haltsAt X f e).1 he
    by_contra hne
    have hmem := (mem_filteredTree.1
      (Descriptive.Tree.mem_body.1 (Set.mem_iInter.1 hf (e + 1)) m)).2 e
      (mem_forcingStageCode_succ_of_false (Bool.eq_false_iff.2 hne))
    rw [hm] at hmem
    cases hmem

/-- **Relativized Low Basis Theorem** in Turing-equivalence form: every infinite `X`-computable
binary tree has an infinite path `f ∈ Descriptive.Tree.body T` with
`({n | f n = true}.join X).jump ≡_T X.jump`. -/
theorem low_basis_theorem_turingEquivalent (X : Set ℕ) (T : Descriptive.tree Bool)
    (hinf : (T : Set (List Bool)).Infinite)
    (hTc : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle) :
    ∃ f ∈ Descriptive.Tree.body T,
      TuringEquivalent ({n | f n = true}.join X).jump.oracle X.jump.oracle := by
  obtain ⟨f, hf, hred⟩ := low_basis_theorem X T hinf hTc
  exact ⟨f, hf, hred, Set.turingReducible_jump_jump Set.turingReducible_join_right⟩

/-- If `X` is low, then every infinite `X`-computable binary tree has an infinite path
`f ∈ Descriptive.Tree.body T` such that `{n | f n = true}.join X` is low. -/
theorem exists_low_join_path {X : Set ℕ} (hX : X.Low) (T : Descriptive.tree Bool)
    (hinf : (T : Set (List Bool)).Infinite)
    (hTc : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle) :
    ∃ f ∈ Descriptive.Tree.body T, ({n | f n = true}.join X).Low := by
  obtain ⟨f, hf, hred⟩ := low_basis_theorem X T hinf hTc
  exact ⟨f, hf, Set.low_iff_jump_turingReducible.2
    (hred.trans (Set.low_iff_jump_turingReducible.1 hX))⟩

/-- **Low Basis Theorem** (unrelativized): every infinite computable binary tree has an infinite
low path. -/
theorem exists_low_path (T : Descriptive.tree Bool) (hinf : (T : Set (List Bool)).Infinite)
    (hTc : ComputablePred (· ∈ Encodable.encode '' (T : Set (List Bool)))) :
    ∃ f ∈ Descriptive.Tree.body T, ({n | f n = true} : Set ℕ).Low := by
  obtain ⟨f, hf, hlow⟩ := exists_low_join_path Set.low_empty T hinf
    ((Set.turingReducible_empty_iff _).2 hTc)
  exact ⟨f, hf, hlow.of_turingReducible Set.turingReducible_join_left⟩

end TauCeti.SecondOrderArithmetic
