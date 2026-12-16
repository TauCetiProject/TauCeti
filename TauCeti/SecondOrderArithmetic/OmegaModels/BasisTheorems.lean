/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Join
public import TauCeti.Computability.Jump.Low
public import TauCeti.SetTheory.Descriptive.WellFoundedTree
import TauCeti.Computability.Hierarchy.Post
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.BitString
import TauCeti.Computability.SingleOracle.Relative

/-!
# Relativized low and cone-avoidance basis theorems for binary trees

This file proves the Jockusch–Soare **relativized low basis theorem** and **relativized simultaneous
cone avoidance basis theorem** for infinite `X`-computable binary trees `T : Descriptive.tree Bool`.

Given an oracle `X : Set ℕ` and an infinite binary tree `T` whose encoded set of nodes is Turing
reducible to `X`, each theorem constructs an infinite branch `f : ℕ → Bool` of `T` as a branch of
a shrinking sequence of `X`-computable infinite subtrees `T = T₀ ≥ T₁ ≥ ⋯`:

* `TauCeti.SecondOrderArithmetic.low_basis_theorem`: using `X.jump` as an oracle to test whether
  forcing divergence of program `e` on `e` keeps the subtree infinite, the branch `f` satisfies
  `(({n | f n = true}).join X).jump ≤_T X.jump` (and in particular for `X = ∅`, `{n | f n = true}`
  is low).
* `TauCeti.SecondOrderArithmetic.cone_avoidance_basis_theorem`: given a countable family
  `C : ℕ → Set ℕ` with `∀ n, C n ≰_T X`, at each step `(n, c)` either some finite `b`-avoiding
  subtree remains infinite or `C n` would be `Δ⁰₁(X)` and hence reducible to `X`, yielding a
  branch `f` with `∀ n, C n ≰_T ({m | f m = true}).join X`.

## Main results

* `TauCeti.SecondOrderArithmetic.low_basis_theorem`,
  `TauCeti.SecondOrderArithmetic.low_basis_theorem_empty`: the relativized and unrelativized low
  basis theorems.
* `TauCeti.SecondOrderArithmetic.cone_avoidance_basis_theorem`,
  `TauCeti.SecondOrderArithmetic.cone_avoidance_basis_theorem_single`: the relativized
  simultaneous and single-oracle cone avoidance basis theorems.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press,
  2009, §VIII.2.16.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §§2.8.18, 2.8.23–2.8.24.
-/

public section

open Encodable Denumerable TauCeti.ArithmeticalHierarchy TauCeti.Oracle.Single

namespace TauCeti.SecondOrderArithmetic

/-! ### Bounded existential quantification over fixed-length binary strings -/

private def binStrings (n : ℕ) : List (List Bool) :=
  (List.replicate n [false, true]).sections

private theorem primrec_binStrings : Primrec binStrings :=
  Primrec.list_sections.comp
    (Primrec.list_replicate.comp Primrec.id (Primrec.const [false, true]))

private theorem mem_binStrings_iff {n : ℕ} {σ : List Bool} :
    σ ∈ binStrings n ↔ σ.length = n := by
  rw [binStrings, List.mem_sections]
  constructor
  · intro h
    simpa using h.length_eq
  · rintro rfl
    induction σ with
    | nil => exact List.Forall₂.nil
    | cons b σ ih =>
      rw [List.length_cons, List.replicate_succ]
      exact List.Forall₂.cons (by cases b <;> simp) ih

/-- Existential quantification over binary lists of a given length preserves `Σ⁰₀(X)`. -/
theorem isSigma_zero_exists_boolList_length {X : Set ℕ} {α : Type*} [Primcodable α]
    {P : α × List Bool → Prop} (hP : IsSigma X 0 P) :
    IsSigma X 0 fun q : α × ℕ => ∃ σ : List Bool, σ.length = q.2 ∧ P (q.1, σ) := by
  have hmem : IsSigma X 0 fun p : (α × ℕ) × ℕ =>
      P (p.1.1, (binStrings p.1.2)[p.2]?.getD []) :=
    hP.preimage ((ComputableIn.fst.comp ComputableIn.fst).pair
      ((Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (primrec_binStrings.comp (Primrec.snd.comp Primrec.fst))
          Primrec.snd)
        (Primrec.const ([] : List Bool))).computableIn))
  refine (hmem.exists_lt
    (Primrec.list_length.comp (primrec_binStrings.comp Primrec.snd)).computableIn).of_eq
    fun q => ?_
  constructor
  · rintro ⟨i, hi, hqi⟩
    refine ⟨(binStrings q.2)[i], mem_binStrings_iff.1 (List.getElem_mem hi), ?_⟩
    simpa [List.getElem?_eq_getElem hi] using hqi
  · rintro ⟨σ, hlen, hqσ⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (mem_binStrings_iff.2 hlen)
    exact ⟨i, hi, by simpa [List.getElem?_eq_getElem hi] using hqσ⟩

/-! ### Partial oracle answers for `A.join X` from finite binary prefixes -/

private noncomputable def joinPrefixAnswers (X : Set ℕ) (σ : List Bool) (z : ℕ) : Option ℕ :=
  if z / 2 < σ.length then
    if z % 2 = 0 then Code.bitAnswers σ (z / 2) else some (X.indicator 1 (z / 2))
  else none

private theorem computableIn₂_joinPrefixAnswers (X : Set ℕ) :
    ComputableIn₂ {X.oracle} (joinPrefixAnswers X) := by
  let sel : (Bool × Bool) × (Option ℕ × Option ℕ) → Option ℕ :=
    fun p => if p.1.1 = true then (if p.1.2 = true then p.2.1 else p.2.2) else none
  have hsel : Primrec sel :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const true))
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const true))
        (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.const none)
  have hlt : Primrec fun p : List Bool × ℕ => decide (p.2 / 2 < p.1.length) :=
    Primrec.nat_lt.decide.comp
      (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)) (Primrec.list_length.comp Primrec.fst)
  have heven : Primrec fun p : List Bool × ℕ => decide (p.2 % 2 = 0) :=
    Primrec.eq.decide.comp
      (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)
  have hbit : Primrec fun p : List Bool × ℕ => Code.bitAnswers p.1 (p.2 / 2) :=
    Code.primrec₂_bitAnswers.comp
      Primrec.fst (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))
  have hX : ComputableIn {X.oracle} fun p : List Bool × ℕ => some (X.indicator 1 (p.2 / 2)) :=
    Primrec.option_some.computableIn.comp (X.computableIn_indicator.comp
      (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)).computableIn)
  have hcomp := hsel.computableIn.comp
    ((hlt.computableIn.pair heven.computableIn).pair (hbit.computableIn.pair hX))
  exact hcomp.of_eq fun p => by
    dsimp [sel, joinPrefixAnswers]
    by_cases h1 : p.2 / 2 < p.1.length <;> by_cases h2 : p.2 % 2 = 0 <;> simp [h1, h2]

private theorem computableIn_evaln_joinPrefixAnswers (X : Set ℕ) :
    ComputableIn {X.oracle} fun p : List Bool × ℕ × Code × ℕ =>
      Code.evaln (joinPrefixAnswers X p.1) p.2.1 p.2.2.1 p.2.2.2 :=
  Code.computableIn_evaln_option (computableIn₂_joinPrefixAnswers X)

private theorem evaln_joinPrefixAnswers_use_le {X : Set ℕ} {σ : List Bool} {k : ℕ} {c : Code}
    {n : ℕ} {d : Code.Halt} (h : Code.evaln (joinPrefixAnswers X σ) k c n = some d) :
    d.use ≤ 2 * σ.length :=
  Code.evaln_use_le_of_forall_eq_none
    (fun z hz => by simp [joinPrefixAnswers, show ¬z / 2 < σ.length by omega]) h

private theorem evaln_joinPrefixAnswers_of_prefix {X : Set ℕ} {σ τ : List Bool} (hστ : σ <+: τ)
    {k : ℕ} {c : Code} {n : ℕ} {d : Code.Halt}
    (h : Code.evaln (joinPrefixAnswers X σ) k c n = some d) :
    Code.evaln (joinPrefixAnswers X τ) k c n = some d := by
  refine Code.evaln_eq_some_of_eqOn h fun z hz => ?_
  have hdiv : z / 2 < σ.length := by
    have := (Set.mem_Iio.1 hz).trans_le (evaln_joinPrefixAnswers_use_le h)
    omega
  have hdiv' : z / 2 < τ.length := hdiv.trans_le hστ.length_le
  simp only [joinPrefixAnswers, ite_eq_left hdiv, ite_eq_left hdiv',
    Code.bitAnswers_of_prefix hστ hdiv]

private theorem setAnswers_join_eq_joinPrefixAnswers {A X : Set ℕ} {σ : List Bool}
    (hA : A.ExtendsBits σ) {z : ℕ} (hz : z < 2 * σ.length) :
    Code.setAnswers (A.join X) z = joinPrefixAnswers X σ z := by
  have hdiv : z / 2 < σ.length := by omega
  rw [Code.setAnswers_apply, joinPrefixAnswers, ite_eq_left hdiv]
  rcases Nat.mod_two_eq_zero_or_one z with hmod | hmod
  · rw [ite_eq_left hmod, Code.bitAnswers_of_lt hdiv]
    have heq : A.indicator 1 (z / 2) = σ[z / 2].toNat :=
      hA.indicator_eq_toNat (List.getElem?_eq_getElem hdiv)
    by_cases hmem : z / 2 ∈ A <;> simp [Set.mem_join, hmod, hmem] at heq ⊢ <;> omega
  · rw [ite_eq_right (by omega)]
    by_cases hmem : z / 2 ∈ X <;> simp [Set.mem_join, hmod, hmem]

private theorem mem_eval_join_of_evaln_joinPrefixAnswers {A X : Set ℕ} {σ : List Bool}
    (hA : A.ExtendsBits σ) {k : ℕ} {c : Code} {n : ℕ} {d : Code.Halt}
    (h : Code.evaln (joinPrefixAnswers X σ) k c n = some d) :
    d.output ∈ Code.eval (A.join X).oracle c n := by
  refine Code.evaln_sound h fun z hz y hy => ?_
  have hlt : z < 2 * σ.length := (Set.mem_Iio.1 hz).trans_le (evaln_joinPrefixAnswers_use_le h)
  rw [← setAnswers_join_eq_joinPrefixAnswers hA hlt, Code.setAnswers_apply] at hy
  simp [Option.some.inj hy]

private theorem extendsBits_initialSegment (f : ℕ → Bool) (m : ℕ) :
    ({n | f n = true}).ExtendsBits (Descriptive.Tree.initialSegment f m) := by
  rw [Set.extendsBits_iff_getElem]
  intro z hz
  have _hzm : z < m := by simpa [Descriptive.Tree.length_initialSegment] using hz
  simp [Descriptive.Tree.initialSegment_def]

private theorem exists_evaln_joinPrefixAnswers_of_mem_eval_join {X : Set ℕ} {f : ℕ → Bool}
    {c : Code} {n y : ℕ} (hy : y ∈ Code.eval (({m | f m = true}).join X).oracle c n) :
    ∃ (k : ℕ) (d : Code.Halt),
      Code.evaln (joinPrefixAnswers X (Descriptive.Tree.initialSegment f k)) k c n = some d ∧
      d.output = y := by
  obtain ⟨k, d, hd, rfl⟩ :=
    Code.exists_evaln_eq_some_of_mem_eval (σ := Code.setAnswers (({m | f m = true}).join X))
      (by simp) hy
  refine ⟨k, d, Code.evaln_eq_some_of_eqOn hd fun z hz => ?_, rfl⟩
  have hlt : z < 2 * (Descriptive.Tree.initialSegment f k).length := by
    have huse := Code.evaln_use_le hd
    rw [Descriptive.Tree.length_initialSegment]
    exact (Set.mem_Iio.1 hz).trans_le (huse.trans (by omega))
  exact setAnswers_join_eq_joinPrefixAnswers (extendsBits_initialSegment f k) hlt

/-! ### Relativized Low Basis Theorem -/

private def lowForcingTree (X : Set ℕ) (T : Descriptive.tree Bool) (L : List ℕ) :
    Descriptive.tree Bool where
  val := {σ : List Bool | σ ∈ T ∧
    ∀ e ∈ L, ∀ k ≤ σ.length, Code.evaln (joinPrefixAnswers X σ) k (ofNat Code e) e = none}
  property := by
    rintro σ a ⟨hmem, hnone⟩
    refine ⟨T.prop hmem, fun e he k hk => ?_⟩
    cases hrun : Code.evaln (joinPrefixAnswers X σ) k (ofNat Code e) e with
    | none => rfl
    | some d =>
      have hrun' := evaln_joinPrefixAnswers_of_prefix (List.prefix_append σ [a]) hrun
      exact absurd (hnone e he k (hk.trans (by simp)) |>.symm.trans hrun') (by simp)

private theorem isSigma_zero_mem_lowForcingTree {X : Set ℕ} {T : Descriptive.tree Bool}
    (hT : IsSigma X 0 (· ∈ (T : Set (List Bool)))) :
    IsSigma X 0 fun p : List ℕ × List Bool => p.2 ∈ lowForcingTree X T p.1 := by
  have hT' : IsSigma X 0 fun p : List ℕ × List Bool => p.2 ∈ T := hT.preimage ComputableIn.snd
  have hrun : IsSigma X 0 fun q : (((List ℕ × List Bool) × ℕ) × ℕ) =>
      Code.evaln (joinPrefixAnswers X q.1.1.2) q.2 (ofNat Code (q.1.1.1[q.1.2]?.getD 0))
        (q.1.1.1[q.1.2]?.getD 0) = none := by
    have hidx : ComputableIn {X.oracle} fun q : (((List ℕ × List Bool) × ℕ) × ℕ) =>
        q.1.1.1[q.1.2]?.getD 0 :=
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst))
        (Primrec.const 0)).computableIn
    have hargs : ComputableIn {X.oracle} fun q : (((List ℕ × List Bool) × ℕ) × ℕ) =>
        (q.1.1.2, q.2, ofNat Code (q.1.1.1[q.1.2]?.getD 0), q.1.1.1[q.1.2]?.getD 0) :=
      (ComputableIn.snd.comp (ComputableIn.fst.comp ComputableIn.fst)).pair
        (ComputableIn.snd.pair
          (((Primrec.ofNat Code).computableIn.comp hidx).pair hidx))
    exact isSigma_zero_iff.2 ⟨_,
      (Primrec.not.comp Primrec.option_isSome).computableIn.comp
        ((computableIn_evaln_joinPrefixAnswers X).comp hargs),
      fun _ => by simp [Option.eq_none_iff_forall_ne_some]⟩
  have hk : IsSigma X 0 fun q : (List ℕ × List Bool) × ℕ =>
      ∀ k ≤ q.1.2.length, Code.evaln (joinPrefixAnswers X q.1.2) k
        (ofNat Code (q.1.1[q.2]?.getD 0)) (q.1.1[q.2]?.getD 0) = none :=
    hrun.forall_le (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)).computableIn
  have hi : IsSigma X 0 fun p : List ℕ × List Bool =>
      ∀ i < p.1.length, ∀ k ≤ p.2.length, Code.evaln (joinPrefixAnswers X p.2) k
        (ofNat Code (p.1[i]?.getD 0)) (p.1[i]?.getD 0) = none :=
    hk.forall_lt (Primrec.list_length.comp Primrec.fst).computableIn
  refine (hT'.and hi).of_eq fun p => and_congr_right fun _ => ?_
  refine ⟨fun h e he k hk => ?_, fun h i hi k hk => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    simpa [List.getElem?_eq_getElem hi] using h i hi k hk
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]
    exact h _ (List.getElem_mem hi) k hk

private theorem isSigma_zero_jump_infinite_lowForcingTree {X : Set ℕ} {T : Descriptive.tree Bool}
    (hT : IsSigma X 0 (· ∈ (T : Set (List Bool)))) :
    IsSigma X.jump 0 fun L : List ℕ => (lowForcingTree X T L : Set (List Bool)).Infinite := by
  have hlen :=
    isSigma_zero_exists_boolList_length (α := List ℕ) (isSigma_zero_mem_lowForcingTree hT)
  have hpi : IsPi X 1 fun L : List ℕ => (lowForcingTree X T L : Set (List Bool)).Infinite :=
    isPi_succ_iff.2 ⟨fun q : List ℕ × ℕ =>
        ∃ σ : List Bool, σ.length = q.2 ∧ σ ∈ lowForcingTree X T q.1, hlen, fun L => by
      rw [Descriptive.Tree.infinite_iff_forall_exists_length]
      exact forall_congr' fun _ => exists_congr fun _ => by simp [and_comm]⟩
  exact isDelta_two_iff_isSigma_zero_jump.1 hpi.delta_succ

private theorem lowForcingTree_jump_iff {X : Set ℕ} {T : Descriptive.tree Bool}
    {decInf : List ℕ → Bool}
    (hdec : ∀ L, decInf L = true ↔ (lowForcingTree X T L : Set (List Bool)).Infinite)
    (L : ℕ → List ℕ) (hL_step : ∀ e, L (e + 1) = cond (decInf (e :: L e)) (e :: L e) (L e))
    {f : ℕ → Bool} (hf : Descriptive.Tree.IsBranch (⨅ e, lowForcingTree X T (L e)) f) (e : ℕ) :
    e ∈ (({n | f n = true}).join X).jump ↔ !decInf (e :: L e) = true := by
  constructor
  · intro he
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 (Set.mem_jump.1 he)
    obtain ⟨k, d, hd, _⟩ := exists_evaln_joinPrefixAnswers_of_mem_eval_join hy
    by_contra hfalse
    have htrue : decInf (e :: L e) = true := by simpa using hfalse
    have hemem : e ∈ L (e + 1) := by simp [hL_step e, htrue]
    have hnode := (CompleteSublattice.mem_iInf.1
      (Descriptive.Tree.isBranch_iff.1 hf k) (e + 1)).2 e hemem k (by simp)
    exact absurd (hnode.symm.trans hd) (by simp)
  · intro hnot
    have hfalse : decInf (e :: L e) = false := by simpa using hnot
    have hnotinf : ¬ (lowForcingTree X T (e :: L e) : Set (List Bool)).Infinite := by
      simpa [hfalse] using (hdec (e :: L e)).not
    by_contra hdom
    apply hnotinf
    rw [Descriptive.Tree.infinite_iff_forall_exists_length]
    intro m
    refine ⟨Descriptive.Tree.initialSegment f m, ?_, Descriptive.Tree.length_initialSegment f m⟩
    have hm := CompleteSublattice.mem_iInf.1 (Descriptive.Tree.isBranch_iff.1 hf m) e
    refine ⟨hm.1, fun e' he' k hk => ?_⟩
    rcases List.mem_cons.1 he' with rfl | heL
    · cases hrun : Code.evaln (joinPrefixAnswers X (Descriptive.Tree.initialSegment f m)) k
          (ofNat Code e') e' with
      | none => rfl
      | some d =>
        exact False.elim (hdom (Set.mem_jump.2 (Part.dom_iff_mem.2
          ⟨d.output, mem_eval_join_of_evaln_joinPrefixAnswers
            (extendsBits_initialSegment f m) hrun⟩)))
    · exact hm.2 e' heL k hk

/-- **Relativized Low Basis Theorem** (Jockusch–Soare): every infinite `X`-computable binary
tree has an infinite branch `f` satisfying `(({n | f n = true}).join X).jump ≤_T X.jump`
[S, VIII.2.16; DM, 2.8.18]. -/
theorem low_basis_theorem (X : Set ℕ) (T : Descriptive.tree Bool)
    (hT : (T : Set (List Bool)).Infinite)
    (hTX : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle) :
    ∃ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ∧
      TuringReducible (({n | f n = true}).join X).jump.oracle X.jump.oracle := by
  have hTσ : IsSigma X 0 (· ∈ (T : Set (List Bool))) :=
    isSigma_zero_mem_iff_turingReducible_encode_image.2 hTX
  obtain ⟨decInf, hdecInf_comp, hdecInf⟩ :=
    isSigma_zero_iff.1 (isSigma_zero_jump_infinite_lowForcingTree hTσ)
  let L : ℕ → List ℕ := Nat.rec [] fun e l => cond (decInf (e :: l)) (e :: l) l
  have hstep_comp : ComputableIn {X.jump.oracle}
      (fun q : ℕ × List ℕ => cond (decInf (q.1 :: q.2)) (q.1 :: q.2) q.2) :=
    (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).computableIn.comp
      ((hdecInf_comp.comp (Primrec.list_cons.comp Primrec.fst Primrec.snd).computableIn).pair
        ((Primrec.list_cons.comp Primrec.fst Primrec.snd).computableIn.pair ComputableIn.snd))
  have hL_comp : ComputableIn {X.jump.oracle} L :=
    ComputableIn.nat_rec (h := fun (_ : ℕ) (q : ℕ × List ℕ) =>
        cond (decInf (q.1 :: q.2)) (q.1 :: q.2) q.2)
      ComputableIn.id (ComputableIn.const []) (hstep_comp.comp ComputableIn.snd)
  have hL_sub : ∀ e, L e ⊆ L (e + 1) := fun e x hx => by
    dsimp [L]
    cases h : decInf (e :: L e)
    · simpa [L, h] using hx
    · exact List.mem_cons_of_mem _ (by simpa [L] using hx)
  have hanti : Antitone fun e => lowForcingTree X T (L e) :=
    antitone_nat_of_succ_le fun e σ hσ => ⟨hσ.1, fun e' he' => hσ.2 e' (hL_sub e he')⟩
  have hinf : ∀ e, (lowForcingTree X T (L e) : Set (List Bool)).Infinite := by
    intro e
    induction e with
    | zero => simpa [L, lowForcingTree] using hT
    | succ e ih =>
      dsimp [L]
      cases h : decInf (e :: L e)
      · exact ih
      · exact (hdecInf (e :: L e)).1 h
  obtain ⟨f, hf⟩ := Descriptive.Tree.body_nonempty_of_infinite
    (Descriptive.Tree.infinite_iInf_of_antitone hanti hinf)
  refine ⟨f, Descriptive.Tree.isBranch_iff.2 fun n =>
    (CompleteSublattice.mem_iInf.1 (Descriptive.Tree.mem_body.1 hf n) 0).1, ?_⟩
  rw [← isSigma_zero_mem_iff_turingReducible, isSigma_zero_iff]
  refine ⟨fun e => !decInf (e :: L e), Primrec.not.computableIn.comp (hdecInf_comp.comp
      (Primrec.list_cons.computableIn.comp (ComputableIn.id.pair hL_comp))),
    fun e => (lowForcingTree_jump_iff hdecInf L (fun _ => rfl)
      (Descriptive.Tree.isBranch_iff.2 (Descriptive.Tree.mem_body.1 hf)) e).symm⟩

/-- **Unrelativized Low Basis Theorem**: every infinite computable binary tree has an infinite
branch `f` whose coded set `{n | f n = true}` is low [S, VIII.2.16; DM, 2.8.18]. -/
theorem low_basis_theorem_empty (T : Descriptive.tree Bool) (hT : (T : Set (List Bool)).Infinite)
    (hT0 : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle (∅ : Set ℕ).oracle) :
    ∃ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ∧ ({n | f n = true}).Low := by
  obtain ⟨f, hfT, hfj⟩ := low_basis_theorem ∅ T hT hT0
  refine ⟨f, hfT, Set.low_iff_jump_turingReducible.2 ?_⟩
  exact (Set.turingReducible_jump_jump Set.turingReducible_join_left).trans hfj

/-! ### Relativized Simultaneous Cone Avoidance Basis Theorem -/

private def avoidOutputTree (X : Set ℕ) (U : Descriptive.tree Bool) (c : Code) (x : ℕ) (b : Bool) :
    Descriptive.tree Bool where
  val := {σ : List Bool | σ ∈ U ∧ ∀ k ≤ σ.length, ∀ d : Code.Halt,
    Code.evaln (joinPrefixAnswers X σ) k c x = some d → d.output ≠ b.toNat}
  property := by
    rintro σ a ⟨hmem, hnone⟩
    refine ⟨U.prop hmem, fun k hk d hd => ?_⟩
    exact hnone k (hk.trans (by simp)) d
      (evaln_joinPrefixAnswers_of_prefix (List.prefix_append σ [a]) hd)

private theorem mem_avoidOutputTree_iff {X : Set ℕ} {U : Descriptive.tree Bool} {c : Code}
    {x : ℕ} {b : Bool} {σ : List Bool} :
    σ ∈ avoidOutputTree X U c x b ↔ σ ∈ U ∧ ∀ k ≤ σ.length, ∀ d : Code.Halt,
      Code.evaln (joinPrefixAnswers X σ) k c x = some d → d.output ≠ b.toNat :=
  Iff.rfl

private theorem isSigma_zero_mem_avoidOutputTree {X : Set ℕ} {U : Descriptive.tree Bool} {c : Code}
    (hU : IsSigma X 0 (· ∈ (U : Set (List Bool)))) :
    IsSigma X 0 fun p : (ℕ × Bool) × List Bool => p.2 ∈ avoidOutputTree X U c p.1.1 p.1.2 := by
  have hU' : IsSigma X 0 fun p : (ℕ × Bool) × List Bool => p.2 ∈ U :=
    hU.preimage ComputableIn.snd
  let check : Option Code.Halt × Bool → Bool := fun p =>
    Option.casesOn p.1 true fun d => !(d.output == bif p.2 then 1 else 0)
  have hcheck : Primrec check :=
    Primrec.option_casesOn Primrec.fst (Primrec.const true)
      (Primrec₂.mk (Primrec.not.comp (Primrec.beq.comp
        (Code.Halt.primrec_output.comp Primrec.snd)
        (Primrec.cond (Primrec.snd.comp Primrec.fst) (Primrec.const 1) (Primrec.const 0)))))
  have hrun : IsSigma X 0 fun q : ((ℕ × Bool) × List Bool) × ℕ =>
      ∀ d : Code.Halt, Code.evaln (joinPrefixAnswers X q.1.2) q.2 c q.1.1.1 = some d →
        d.output ≠ q.1.1.2.toNat := by
    have hargs : ComputableIn {X.oracle} fun q : ((ℕ × Bool) × List Bool) × ℕ =>
        (q.1.2, q.2, c, q.1.1.1) :=
      (ComputableIn.snd.comp ComputableIn.fst).pair
        (ComputableIn.snd.pair ((ComputableIn.const c).pair
          (ComputableIn.fst.comp (ComputableIn.fst.comp ComputableIn.fst))))
    have hev := (computableIn_evaln_joinPrefixAnswers X).comp hargs
    refine isSigma_zero_iff.2 ⟨_, hcheck.computableIn.comp
      (hev.pair (ComputableIn.snd.comp (ComputableIn.fst.comp ComputableIn.fst))), fun q => ?_⟩
    cases Code.evaln (joinPrefixAnswers X q.1.2) q.2 c q.1.1.1 <;>
      cases q.1.1.2 <;> simp [check]
  have hk := hrun.forall_le (Primrec.list_length.comp Primrec.snd).computableIn
  exact (hU'.and hk).of_eq fun _ => Iff.rfl

private theorem isSigma_one_finite_avoidOutputTree {X : Set ℕ} {U : Descriptive.tree Bool}
    {c : Code} (hU : IsSigma X 0 (· ∈ (U : Set (List Bool)))) (b : Bool) :
    IsSigma X 1 fun x : ℕ => (avoidOutputTree X U c x b : Set (List Bool)).Finite := by
  have hmem : IsSigma X 0 fun p : ℕ × List Bool => p.2 ∈ avoidOutputTree X U c p.1 b :=
    (isSigma_zero_mem_avoidOutputTree hU).preimage
      ((ComputableIn.fst.pair (ComputableIn.const b)).pair ComputableIn.snd)
  have hlen := isSigma_zero_exists_boolList_length (α := ℕ) hmem
  have hnot : IsPi X 0 fun q : ℕ × ℕ =>
      ¬ ∃ σ : List Bool, σ.length = q.2 ∧ σ ∈ avoidOutputTree X U c q.1 b :=
    isPi_zero_iff.2 (isSigma_not_iff.2 (isPi_zero_iff.2 hlen))
  have hneg : IsSigma X 1 fun x : ℕ =>
      ∃ n : ℕ, ¬ ∃ σ : List Bool, σ.length = n ∧ σ ∈ avoidOutputTree X U c x b :=
    isSigma_succ_iff.2 ⟨fun q : ℕ × ℕ =>
        ¬ ∃ σ : List Bool, σ.length = q.2 ∧ σ ∈ avoidOutputTree X U c q.1 b, hnot, fun _ => Iff.rfl⟩
  refine hneg.of_eq fun x => ?_
  rw [← Set.not_infinite, Descriptive.Tree.infinite_iff_forall_exists_length, not_forall]
  exact exists_congr fun _ => not_congr (exists_congr fun _ => by simp [and_comm])

private theorem exists_infinite_avoidOutputTree_bool {X : Set ℕ} {U : Descriptive.tree Bool}
    (hU : (U : Set (List Bool)).Infinite) (c : Code) (x : ℕ) :
    (avoidOutputTree X U c x false : Set (List Bool)).Infinite ∨
      (avoidOutputTree X U c x true : Set (List Bool)).Infinite := by
  by_contra! hfin
  obtain ⟨hf0, hf1⟩ := hfin
  have hf0' : ¬ (avoidOutputTree X U c x false : Set (List Bool)).Infinite :=
    Set.not_infinite.2 hf0
  have hf1' : ¬ (avoidOutputTree X U c x true : Set (List Bool)).Infinite :=
    Set.not_infinite.2 hf1
  rw [Descriptive.Tree.infinite_iff_forall_exists_length] at hf0' hf1'
  push Not at hf0' hf1'
  obtain ⟨n0, hn0⟩ := hf0'
  obtain ⟨n1, hn1⟩ := hf1'
  obtain ⟨σ, hσU, hσlen⟩ := Descriptive.Tree.infinite_iff_forall_exists_length.1 hU (max n0 n1)
  have hσ0 : σ.take n0 ∉ avoidOutputTree X U c x false :=
    fun h => hn0 (σ.take n0) h (List.length_take_of_le (hσlen ▸ le_max_left n0 n1))
  have hσ1 : σ.take n1 ∉ avoidOutputTree X U c x true :=
    fun h => hn1 (σ.take n1) h (List.length_take_of_le (hσlen ▸ le_max_right n0 n1))
  have htake0 : σ.take n0 ∈ U := Descriptive.Tree.mem_of_prefix (σ.take_prefix n0) hσU
  have htake1 : σ.take n1 ∈ U := Descriptive.Tree.mem_of_prefix (σ.take_prefix n1) hσU
  rw [mem_avoidOutputTree_iff] at hσ0 hσ1
  simp only [htake0, htake1, true_and, not_forall, not_not] at hσ0 hσ1
  obtain ⟨k0, _hk0, d0, hd0, h0⟩ := hσ0
  obtain ⟨k1, _hk1, d1, hd1, h1⟩ := hσ1
  have hd0' := evaln_joinPrefixAnswers_of_prefix (σ.take_prefix n0) hd0
  have hd1' := evaln_joinPrefixAnswers_of_prefix (σ.take_prefix n1) hd1
  have hdeq : d0 = d1 := Code.evaln_unique hd0' hd1'
  rw [hdeq] at h0
  simp only [Bool.toNat_false, Bool.toNat_true] at h0 h1
  exact absurd (h0.symm.trans h1) (by decide)

private theorem exists_avoidance_subtree {X A : Set ℕ} (hAX : ¬ TuringReducible A.oracle X.oracle)
    {U : Descriptive.tree Bool} (hU : (U : Set (List Bool)).Infinite)
    (hUσ : IsSigma X 0 (· ∈ (U : Set (List Bool)))) (c : Code) :
    ∃ U' ≤ U, (U' : Set (List Bool)).Infinite ∧ IsSigma X 0 (· ∈ (U' : Set (List Bool))) ∧
      ∀ f : ℕ → Bool, Descriptive.Tree.IsBranch U' f →
        Code.eval (({m | f m = true}).join X).oracle c ≠ A.oracle := by
  classical
  by_cases hcase : ∃ x : ℕ, (avoidOutputTree X U c x (decide (x ∈ A)) : Set (List Bool)).Infinite
  · obtain ⟨x, hx⟩ := hcase
    refine ⟨avoidOutputTree X U c x (decide (x ∈ A)), fun _ h => h.1, hx, ?_, fun f hf hfun => ?_⟩
    · exact (isSigma_zero_mem_avoidOutputTree hUσ).preimage
        ((ComputableIn.const (x, decide (x ∈ A))).pair ComputableIn.id)
    · have hval : A.indicator 1 x ∈ Code.eval (({m | f m = true}).join X).oracle c x := by
        rw [hfun]
        simp
      obtain ⟨k, d, hd, hdout⟩ := exists_evaln_joinPrefixAnswers_of_mem_eval_join hval
      have hmem := (Descriptive.Tree.isBranch_iff.1 hf k).2 k (by simp) d hd
      by_cases hxA : x ∈ A
      · simp only [hxA, Set.indicator_of_mem, Pi.one_apply, decide_true, Bool.toNat_true,
          ne_eq] at hdout hmem
        exact hmem hdout
      · simp only [hxA, not_false_eq_true, Set.indicator_of_notMem, decide_false,
          Bool.toNat_false, ne_eq] at hdout hmem
        exact hmem hdout
  · exfalso
    push Not at hcase
    have hinf_neg (x : ℕ) :
        (avoidOutputTree X U c x (!decide (x ∈ A)) : Set (List Bool)).Infinite := by
      rcases exists_infinite_avoidOutputTree_bool (X := X) hU c x with h0 | h1 <;>
        cases h : decide (x ∈ A)
      · exact absurd (h ▸ hcase x) h0
      · exact h0
      · exact h1
      · exact absurd (h ▸ hcase x) h1
    have hfin_iff (b : Bool) (x : ℕ) :
        (decide (x ∈ A) = b) ↔ (avoidOutputTree X U c x b : Set (List Bool)).Finite :=
      ⟨fun hb => hb ▸ hcase x, fun hfin => by
        by_contra hne
        have hnot : b = !decide (x ∈ A) := by
          cases hb : decide (x ∈ A) <;> cases b <;> simp_all
        exact hinf_neg x (hnot ▸ hfin)⟩
    have hS : IsSigma X 1 (· ∈ A) :=
      (isSigma_one_finite_avoidOutputTree hUσ true).of_eq fun x => by
        simpa using (hfin_iff true x).symm
    have hP : IsPi X 1 (· ∈ A) :=
      isSigma_not_iff.1 ((isSigma_one_finite_avoidOutputTree hUσ false).of_eq fun x => by
        simpa using (hfin_iff false x).symm)
    exact hAX (isDelta_one_mem_iff_turingReducible.1 (isDelta_iff.2 ⟨hS, hP⟩))

/-- **Relativized Simultaneous Cone Avoidance Basis Theorem**: given an oracle `X` and a countable
family `C : ℕ → Set ℕ` with `∀ n, C n ≰_T X`, every infinite `X`-computable binary tree admits an
infinite branch `f` avoiding all cones `C n` relative to `X` [DM, Thm. 2.8.23, Cor. 2.8.24]. -/
theorem cone_avoidance_basis_theorem (X : Set ℕ) (C : ℕ → Set ℕ)
    (hCX : ∀ n : ℕ, ¬ TuringReducible (C n).oracle X.oracle) (T : Descriptive.tree Bool)
    (hT : (T : Set (List Bool)).Infinite)
    (hTX : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle) :
    ∃ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ∧
      ∀ n : ℕ, ¬ TuringReducible (C n).oracle (({m | f m = true}).join X).oracle := by
  let S := {U : Descriptive.tree Bool //
    (U : Set (List Bool)).Infinite ∧ IsSigma X 0 (· ∈ (U : Set (List Bool)))}
  have hTσ : IsSigma X 0 (· ∈ (T : Set (List Bool))) :=
    isSigma_zero_mem_iff_turingReducible_encode_image.2 hTX
  let U : ℕ → S := Nat.rec ⟨T, hT, hTσ⟩ fun s u =>
    let ex := exists_avoidance_subtree (hCX s.unpair.1) u.property.1 u.property.2
      (ofNat Code s.unpair.2)
    ⟨ex.choose, ex.choose_spec.2.1, ex.choose_spec.2.2.1⟩
  have hanti : Antitone fun s => (U s).val :=
    antitone_nat_of_succ_le fun s =>
      (exists_avoidance_subtree (hCX s.unpair.1) (U s).property.1 (U s).property.2
        (ofNat Code s.unpair.2)).choose_spec.1
  obtain ⟨f, hf⟩ := Descriptive.Tree.body_nonempty_of_infinite
    (Descriptive.Tree.infinite_iInf_of_antitone hanti fun s => (U s).property.1)
  refine ⟨f, Descriptive.Tree.isBranch_iff.2 fun m =>
    CompleteSublattice.mem_iInf.1 (Descriptive.Tree.mem_body.1 hf m) 0, fun n hred => ?_⟩
  obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.1 hred
  let s := Nat.pair n (encode c)
  have hbranch : Descriptive.Tree.IsBranch (U (s + 1)).val f :=
    Descriptive.Tree.isBranch_iff.2 fun m =>
      CompleteSublattice.mem_iInf.1 (Descriptive.Tree.mem_body.1 hf m) (s + 1)
  have hspec := (exists_avoidance_subtree (hCX s.unpair.1) (U s).property.1 (U s).property.2
    (ofNat Code s.unpair.2)).choose_spec.2.2.2 f hbranch
  simp only [s, Nat.unpair_pair, ofNat_encode] at hspec
  exact hspec hc

/-- Single-set specialization of `cone_avoidance_basis_theorem`: if `A ≰_T X`, every infinite
`X`-computable binary tree has an infinite branch `f` with `A ≰_T ({m | f m = true}).join X`. -/
theorem cone_avoidance_basis_theorem_single (X A : Set ℕ)
    (hAX : ¬ TuringReducible A.oracle X.oracle) (T : Descriptive.tree Bool)
    (hT : (T : Set (List Bool)).Infinite)
    (hTX : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle) :
    ∃ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ∧
      ¬ TuringReducible A.oracle (({m | f m = true}).join X).oracle := by
  obtain ⟨f, hfT, hfA⟩ := cone_avoidance_basis_theorem X (fun _ => A) (fun _ => hAX) T hT hTX
  exact ⟨f, hfT, hfA 0⟩

end TauCeti.SecondOrderArithmetic
