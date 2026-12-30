/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Colex
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Join
public import TauCeti.Computability.SingleOracle.Agreement
public import TauCeti.Computability.SingleOracle.BitString
public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.SetTheory.Descriptive.WellFoundedTree
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Ideal
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.List
import TauCeti.Data.List.Sections
import TauCeti.Data.Nat.Bit.Indices

/-!
# The Relativized Simultaneous Cone Avoidance Basis Theorem

This file proves the **Relativized Simultaneous Cone Avoidance Basis Theorem**: given an oracle
`X : Set ℕ`, a countable family `C : ι → Set ℕ` of sets with `∀ i, ¬ (C i ≤_T X)`, and an
infinite `X`-computable binary tree `T : Descriptive.tree Bool`, there is an infinite branch
`f ∈ Descriptive.Tree.body T` such that `∀ i, ¬ (C i ≤_T ({k | f k = true} ⊕ X))`.

The forcing step (`exists_infinite_subtree_avoiding_code`) passes from an infinite `X`-computable
binary tree `T` to an infinite `X`-computable subtree `T' ≤ T` and an input `k : ℕ` on which a
given oracle program `e` fails to output `C.indicator 1 k` along every branch of `T'`. It works by
forming avoidance subtrees `avoidTree X T e k v` that remove nodes on which `e` agrees with `v` on
`k` within fuel `w.length` against `X.joinBits w`; if every avoidance subtree for
`C.indicator 1 k` were finite, its node lengths would be bounded, giving a `Δ⁰₁(X)` definition of
`C` and contradicting `¬ (C ≤_T X)`. Iterating this step via `Order.sequenceOfCofinals` yields a
decreasing sequence of infinite `X`-computable subtrees, and compactness
(`Descriptive.Tree.nonempty_iInter_body_of_antitone_infinite`) extracts a common infinite branch
avoiding every cone `C i` simultaneously.

## Main results

* `TauCeti.SecondOrderArithmetic.isSigma_zero_agreesAt_joinBits`,
  `TauCeti.SecondOrderArithmetic.codeBits`,
  `TauCeti.SecondOrderArithmetic.exists_agreesAt_joinBits_codeBits_of_mem_eval`,
  `TauCeti.SecondOrderArithmetic.turingReducible_of_isSigma_one_indicator`: shared
  bounded-agreement, bit-prefix, finite-stem witness, and `Σ⁰₁`/`Π⁰₁` forcing helpers.
* `TauCeti.SecondOrderArithmetic.exists_infinite_subtree_avoiding_code`: a single forcing step
  passing to an infinite `X`-computable subtree on which one program fails at some input against a
  non-`X`-computable set `C`.
* `TauCeti.SecondOrderArithmetic.exists_path_forall_not_turingReducible_join`: the Relativized
  Simultaneous Cone Avoidance Basis Theorem for any countable family of non-`X`-computable sets.
* `TauCeti.SecondOrderArithmetic.exists_path_not_turingReducible_join`: the relativization of
  Dzhafarov–Mummert Theorem 2.8.23 (relativized single-cone avoidance).
* `TauCeti.SecondOrderArithmetic.exists_path_forall_not_turingReducible`: the unrelativized
  simultaneous cone avoidance corollary.
* `TauCeti.SecondOrderArithmetic.exists_path_not_turingReducible`: the unrelativized single-cone
  avoidance corollary (Dzhafarov–Mummert Theorem 2.8.23).

## References

* C. G. Jockusch and R. I. Soare, *Π⁰₁ classes and degrees of theories*, Trans. Amer. Math. Soc.
  173 (1972), 33–56, Theorem 2.5.
* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, Lemma VIII.2.23 (Gandy–Kreisel–Tait basis argument) and
  Theorem VIII.2.24 (its countable coded `ω`-model omission application).
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, Theorem 2.8.23 (unrelativized single-cone avoidance).
-/

public section

namespace TauCeti.SecondOrderArithmetic

open TauCeti.Oracle.Single TauCeti.ArithmeticalHierarchy

/-! ### Bounded agreement against partial joins and avoidance subtrees -/

/-- Bounded agreement of an oracle program `e` against the interleaved join prefix `X.joinBits w`
is `Σ⁰₀` relative to `X`. -/
theorem isSigma_zero_agreesAt_joinBits (X : Set ℕ) (e : Code) :
    IsSigma X 0 (fun p : List Bool × ℕ × ℕ × ℕ =>
      Code.AgreesAt (Code.bitAnswers (X.joinBits p.1)) p.2.1 e (fun _ => p.2.2.2) p.2.2.1) := by
  have hprim : PrimrecPred fun q : ((List Bool × ℕ) × ℕ × Code) × ℕ =>
      Code.AgreesAt (Code.bitAnswers q.1.1.1) q.1.2.1 q.1.2.2 (fun _ => q.1.1.2) q.2 :=
    Code.primrecPred_agreesAt (Code.primrec₂_bitAnswers.comp (Primrec.fst.comp Primrec.fst)
      Primrec.snd).to₂ (Primrec.snd.comp Primrec.fst).to₂
  have hdec := hprim.decide
  have hargs : ComputableIn {X.oracle}
      (fun p : List Bool × ℕ × ℕ × ℕ =>
        (((X.joinBits p.1, p.2.2.2), p.2.1, e), p.2.2.1)) :=
    (((X.computableIn_joinBits.comp ComputableIn.fst).pair
      (ComputableIn.snd.comp (ComputableIn.snd.comp ComputableIn.snd))).pair
        ((ComputableIn.fst.comp ComputableIn.snd).pair (ComputableIn.const e))).pair
      (ComputableIn.fst.comp (ComputableIn.snd.comp ComputableIn.snd))
  exact isSigma_zero_iff.2 ⟨_, hdec.computableIn.comp hargs, fun _ => decide_eq_true_iff⟩

/-! ### Shared finite-stem and forcing helpers -/

/-- The length-`n` binary prefix encoding the membership bits of `Finset.equivBitIndices d`. -/
def codeBits (d n : ℕ) : List Bool :=
  (List.range n).map d.testBit

/-- Unfolding `codeBits`. -/
theorem codeBits_def (d n : ℕ) : codeBits d n = (List.range n).map d.testBit :=
  (rfl)

/-- `codeBits` is primitive recursive in the finite-set code and prefix length. -/
theorem primrec₂_codeBits : Primrec₂ codeBits :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    (Primrec.nat_testBit.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂

/-- The length of `codeBits d n` is `n`. -/
@[simp]
theorem length_codeBits (d n : ℕ) : (codeBits d n).length = n := by
  simp [codeBits]

/-- Extending `codeBits d n` means agreeing with `Finset.equivBitIndices d` below `n`. -/
theorem extendsBits_codeBits_iff {G : Set ℕ} {d n : ℕ} :
    G.ExtendsBits (codeBits d n) ↔ ∀ x < n, x ∈ G ↔ x ∈ Finset.equivBitIndices d := by
  rw [Set.extendsBits_iff_getElem]
  simp [codeBits]

/-- If `F ⊆ G ⊆ F ∪ [m, ∞)`, then `G` extends the length-`m` bit prefix coding `F`. -/
theorem extendsBits_codeBits_of_subset_union_Ici {F : Finset ℕ} {G : Set ℕ} {m : ℕ}
    (hsub₁ : (F : Set ℕ) ⊆ G) (hsub₂ : G ⊆ (F : Set ℕ) ∪ Set.Ici m) :
    G.ExtendsBits (codeBits (Finset.equivBitIndices.symm F) m) := by
  rw [extendsBits_codeBits_iff]
  intro x hx
  simp only [Equiv.apply_symm_apply]
  refine ⟨fun hxG => ?_, fun hxF => hsub₁ hxF⟩
  rcases hsub₂ hxG with h | hge
  · exact h
  · exact absurd (hx.trans_le hge) (lt_irrefl x)

/-- If `e` agrees with `1 - C.indicator 1 k` on `k` against `A.joinBits w`, then it cannot output
`C.indicator 1 k` on `k` relative to `G ⊕ A` for any `G` extending `w`. -/
theorem not_mem_eval_indicator_of_agreesAt_compl {A C G : Set ℕ} {w : List Bool} {e : Code}
    {k fuel : ℕ} (hbits : G.ExtendsBits w)
    (hag : Code.AgreesAt (Code.bitAnswers (A.joinBits w)) fuel e
      (fun _ => 1 - C.indicator 1 k) k) :
    C.indicator 1 k ∉ Code.eval (G.join A).oracle e k := by
  intro hmem
  obtain ⟨dH, hdH, hout⟩ := Code.agreesAt_iff.1 hag
  have hwrong : 1 - C.indicator 1 k ∈ Code.eval (G.join A).oracle e k :=
    hout ▸ Code.mem_eval_oracle_of_evaln_bitAnswers hbits.join_joinBits hdH
  have heq := Part.mem_unique hwrong hmem
  by_cases hk : k ∈ C <;> simp [hk] at heq

/-- Bounded agreement of `e` against `A.joinBits (codeBits (c₀ ||| d) M)` with fuel `M` and
constant target `v` on input `k` is `Σ⁰₀` relative to `A` in `((k, M), d)`. -/
theorem isSigma_zero_agreesAt_joinBits_codeBits_lor (A : Set ℕ) (c₀ : ℕ) (e : Code) (v : ℕ) :
    IsSigma A 0 fun p : (ℕ × ℕ) × ℕ =>
      Code.AgreesAt (Code.bitAnswers (A.joinBits (codeBits (c₀ ||| p.2) p.1.2)))
        p.1.2 e (fun _ => v) p.1.1 := by
  have hlor : Primrec fun p : (ℕ × ℕ) × ℕ => c₀ ||| p.2 :=
    (Primrec.nat_lor.comp (Primrec.const c₀) Primrec.snd).of_eq fun _ => by rw [Nat.lor_eq]
  have hbits : Primrec fun p : (ℕ × ℕ) × ℕ =>
      (codeBits (c₀ ||| p.2) p.1.2, p.1.2, p.1.1, v) :=
    (primrec₂_codeBits.comp hlor (Primrec.snd.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair ((Primrec.fst.comp Primrec.fst).pair (Primrec.const v)))
  exact (isSigma_zero_agreesAt_joinBits A e).preimage hbits.computableIn

/-- Union of a monotone sequence of stems stays inside `F s ∪ R s` when new elements added after
stage `s` lie in `R s`. -/
theorem subset_iUnion_and_iUnion_subset_union {α : Type*} {F R : ℕ → Set α}
    (hmono : Monotone F) (hnew : ∀ ⦃s t⦄, s ≤ t → ∀ x ∈ F t, x ∉ F s → x ∈ R s) (s : ℕ) :
    F s ⊆ ⋃ t, F t ∧ (⋃ t, F t) ⊆ F s ∪ R s := by
  refine ⟨fun _ hx => Set.mem_iUnion.2 ⟨s, hx⟩, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hx
  by_cases hs : x ∈ F s
  · exact Or.inl hs
  · rcases le_total s t with hst | hts
    · exact Or.inr (hnew hst x ht hs)
    · exact absurd (hmono hts ht) hs

/-- Extract a finite oracle witness from a convergent run of `e` on `G ⊕ A`, where `F ⊆ G ⊆ F ∪ L`
separates a finite stem `F` below `m` from an admissible tail `L` at or above `m`. -/
theorem exists_agreesAt_joinBits_codeBits_of_mem_eval {A L G : Set ℕ} {F : Finset ℕ}
    {e : Code} {k v m : ℕ} (hF_lt : ∀ x ∈ F, x < m) (hL_ge : ∀ x ∈ L, m ≤ x)
    (hsub₁ : (F : Set ℕ) ⊆ G) (hsub₂ : G ⊆ (F : Set ℕ) ∪ L)
    (hmem : v ∈ Code.eval (G.join A).oracle e k) :
    ∃ M : ℕ, m ≤ M ∧ ∃ d < 2 ^ M,
      (∀ x ∈ Finset.equivBitIndices d, m ≤ x ∧ x < M ∧ x ∈ L) ∧
      Code.AgreesAt
        (Code.bitAnswers (A.joinBits (codeBits (Finset.equivBitIndices.symm F ||| d) M)))
        M e (fun _ => v) k := by
  classical
  obtain ⟨δ, fuel, dH, hδ, hdH, hout⟩ :=
    Code.exists_append_evaln_bitAnswers_of_mem_eval_oracle (Set.extendsBits_nil _) hmem
  rw [List.nil_append] at hδ hdH
  let M := max (max m fuel) δ.length
  let E := (Finset.range M).filter fun x => m ≤ x ∧ x ∈ G
  let d := Finset.equivBitIndices.symm E
  refine ⟨M, (le_max_left m fuel).trans (le_max_left _ _), d, ?_, fun x hx => ?_, ?_⟩
  · simpa [d, Finset.equivBitIndices_symm_apply] using
      Nat.geomSum_lt (m := 2) le_rfl (s := E) fun x hx =>
        Finset.mem_range.1 (Finset.mem_filter.1 hx).1
  · rw [Equiv.apply_symm_apply, Finset.mem_filter, Finset.mem_range] at hx
    have hxL : x ∈ L := (hsub₂ hx.2.2).resolve_left fun hF => not_lt_of_ge hx.2.1 (hF_lt x hF)
    exact ⟨hx.2.1, hx.1, hxL⟩
  · have hbits : G.ExtendsBits (codeBits (Finset.equivBitIndices.symm F ||| d) M) := by
      rw [extendsBits_codeBits_iff]
      intro x hx
      rw [Finset.equivBitIndices_lor, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hxG
        by_cases hlt : x < m
        · exact Or.inl ((hsub₂ hxG).resolve_right fun h => not_lt_of_ge (hL_ge x h) hlt)
        · exact Or.inr ⟨hx, Nat.le_of_not_lt hlt, hxG⟩
      · rintro (hxF | ⟨-, -, hxG⟩)
        · exact hsub₁ hxF
        · exact hxG
    have hpre : δ <+: A.joinBits (codeBits (Finset.equivBitIndices.symm F ||| d) M) :=
      hδ.prefix_of_length_le hbits.join_joinBits (by simp [M]; omega)
    exact Code.agreesAt_bitAnswers_of_prefix_of_le hpre
      ((le_max_right m fuel).trans (le_max_left _ _))
      ((Code.agreesAt_iff_of_evaln_eq_some hdH).2 hout)

/-- A `Σ⁰₁(X)` forcing predicate separating `C.indicator 1 k` from `1 - C.indicator 1 k` computes
`C` from `X`. -/
theorem turingReducible_of_isSigma_one_indicator {X C : Set ℕ} {R : ℕ → ℕ → Prop}
    (h1 : IsSigma X 1 fun k => R k 1) (h0 : IsSigma X 1 fun k => R k 0)
    (htrue : ∀ k, R k (C.indicator 1 k)) (hfalse : ∀ k, ¬ R k (1 - C.indicator 1 k)) :
    TuringReducible C.oracle X.oracle := by
  have hS : IsSigma X 1 (· ∈ C) := h1.of_eq fun k => by
    by_cases hk : k ∈ C
    · simp only [hk, iff_true]; simpa [hk] using htrue k
    · simp only [hk, iff_false]; simpa [hk] using hfalse k
  have hP : IsPi X 1 (· ∈ C) := isSigma_not_iff.1 <| h0.of_eq fun k => by
    by_cases hk : k ∈ C
    · simp only [hk, not_true_eq_false, iff_false]; simpa [hk] using hfalse k
    · simp only [hk, not_false_eq_true, iff_true]; simpa [hk] using htrue k
  exact isDelta_one_mem_iff_turingReducible.1 (isDelta_iff.2 ⟨hS, hP⟩)

/-- The avoidance subtree of `T` removing nodes `w` where `e` agrees with output `v` on input `k`
within fuel `w.length` against `X.joinBits w`. -/
private noncomputable def avoidTree (X : Set ℕ) (T : Descriptive.tree Bool)
    (e : Code) (k v : ℕ) : Descriptive.tree Bool :=
  ⟨{w | w ∈ T ∧ ¬ Code.AgreesAt (Code.bitAnswers (X.joinBits w)) w.length e (fun _ => v) k}, by
    rintro w a ⟨hwT, hnot⟩
    have hpre : w <+: w ++ [a] := List.prefix_append w [a]
    exact ⟨Descriptive.Tree.mem_of_prefix hpre hwT,
      fun hev => hnot
        (Code.agreesAt_bitAnswers_of_prefix_of_le
          (Set.joinBits_prefix_joinBits hpre) (by simp) hev)⟩⟩

private theorem mem_avoidTree {X : Set ℕ} {T : Descriptive.tree Bool} {e : Code} {k v : ℕ}
    {w : List Bool} :
    w ∈ avoidTree X T e k v ↔
      w ∈ T ∧ ¬ Code.AgreesAt (Code.bitAnswers (X.joinBits w)) w.length e (fun _ => v) k :=
  Iff.rfl

-- Adapts `Code.exists_append_evaln_bitAnswers_of_mem_eval_oracle` to interleaved parity joins.
private theorem not_mem_eval_of_branch_avoidTree {X : Set ℕ} {T : Descriptive.tree Bool}
    {e : Code} {k v : ℕ} {f : ℕ → Bool}
    (hf : f ∈ Descriptive.Tree.body (avoidTree X T e k v)) :
    v ∉ Code.eval ({n | f n = true}.join X).oracle e k := by
  intro hv
  let A : Set ℕ := {n | f n = true}
  obtain ⟨δ, fuel, d, hδ, hd, hout⟩ :=
    Code.exists_append_evaln_bitAnswers_of_mem_eval_oracle (A := A.join X) (σ := [])
      (Set.extendsBits_nil _) hv
  rw [List.nil_append] at hδ hd
  let m := max fuel δ.length
  let w := Descriptive.Tree.initialSegment f m
  have hw : A.ExtendsBits w := by
    rw [Set.extendsBits_iff_getElem]
    intro i hi
    simp [A, w, Descriptive.Tree.initialSegment_def]
  have hpre : δ <+: X.joinBits w :=
    hδ.prefix_of_length_le hw.join_joinBits (by simp [w, m]; omega)
  have hagree : Code.AgreesAt (Code.bitAnswers (X.joinBits w)) w.length e (fun _ => v) k :=
    Code.agreesAt_bitAnswers_of_prefix_of_le hpre (by simp [w, m])
      ((Code.agreesAt_iff_of_evaln_eq_some hd).2 hout)
  exact (mem_avoidTree.1 (Descriptive.Tree.mem_body.1 hf m)).2 hagree

private theorem turingReducible_encode_avoidTree {X : Set ℕ} {T : Descriptive.tree Bool}
    (hTc : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle)
    (e : Code) (k v : ℕ) :
    TuringReducible (Encodable.encode '' (avoidTree X T e k v : Set (List Bool))).oracle
      X.oracle := by
  have hmemT : IsSigma X 0 (fun w : List Bool => w ∈ T) :=
    isSigma_zero_mem_iff_turingReducible_image_encode.2 hTc
  have hev : IsSigma X 0 (fun w : List Bool =>
      Code.AgreesAt (Code.bitAnswers (X.joinBits w)) w.length e (fun _ => v) k) :=
    (isSigma_zero_agreesAt_joinBits X e).preimage
      (ComputableIn.id.pair (Primrec.list_length.computableIn.pair
        ((ComputableIn.const k).pair (ComputableIn.const v))))
  have hnot : IsSigma X 0 (fun w : List Bool =>
      ¬ Code.AgreesAt (Code.bitAnswers (X.joinBits w)) w.length e (fun _ => v) k) :=
    isSigma_not_iff.2 (isPi_zero_iff.2 hev)
  exact isSigma_zero_mem_iff_turingReducible_image_encode.1
    ((hmemT.and hnot).of_eq fun _ => mem_avoidTree.symm)

/-! ### Level forcing and the `Δ⁰₁(X)` dichotomy -/

/-- Every node of `T` of length `L` forces program `e` on input `k` to output `v` within fuel
`L`. -/
private def levelForces (X : Set ℕ) (T : Descriptive.tree Bool) (e : Code) (k v L : ℕ) : Prop :=
  ∀ w : List Bool, w.length = L → w ∈ T →
    Code.AgreesAt (Code.bitAnswers (X.joinBits w)) L e (fun _ => v) k

private theorem exists_levelForces_of_finite_avoidTree {X : Set ℕ} {T : Descriptive.tree Bool}
    {e : Code} {k v : ℕ} (hfin : (avoidTree X T e k v : Set (List Bool)).Finite) :
    ∃ L : ℕ, levelForces X T e k v L := by
  obtain ⟨M, hM⟩ := (hfin.image List.length).bddAbove
  refine ⟨M + 1, fun w hlen hwT => ?_⟩
  by_contra hnot
  have hle : w.length ≤ M := hM ⟨w, mem_avoidTree.2 ⟨hwT, hlen ▸ hnot⟩, rfl⟩
  omega

private theorem eq_of_levelForces {X : Set ℕ} {T : Descriptive.tree Bool}
    (hinf : (T : Set (List Bool)).Infinite) {e : Code} {k v₀ v₁ L₀ L₁ : ℕ}
    (h0 : levelForces X T e k v₀ L₀) (h1 : levelForces X T e k v₁ L₁) : v₀ = v₁ := by
  let L := max L₀ L₁
  obtain ⟨w, hwT, hwlen⟩ := (hinf.sdiff (List.finite_length_lt Bool L)).nonempty
  have hL : L ≤ w.length := Nat.le_of_not_lt hwlen
  have hev₀ := h0 (w.take L₀) (List.length_take_of_le ((le_max_left L₀ L₁).trans hL))
    (Descriptive.Tree.mem_of_prefix (w.take_prefix L₀) hwT)
  have hev₁ := h1 (w.take L₁) (List.length_take_of_le ((le_max_right L₀ L₁).trans hL))
    (Descriptive.Tree.mem_of_prefix (w.take_prefix L₁) hwT)
  obtain ⟨d₀, hd₀, hout₀⟩ := Code.agreesAt_iff.1
    (Code.agreesAt_bitAnswers_of_prefix_of_le
      (Set.joinBits_prefix_joinBits (List.take_prefix_take_left (le_max_left L₀ L₁)))
      (le_max_left L₀ L₁) hev₀)
  obtain ⟨d₁, hd₁, hout₁⟩ := Code.agreesAt_iff.1
    (Code.agreesAt_bitAnswers_of_prefix_of_le
      (Set.joinBits_prefix_joinBits (List.take_prefix_take_left (le_max_right L₀ L₁)))
      (le_max_right L₀ L₁) hev₁)
  have hout := congrArg Code.Halt.output (Option.some.inj (hd₀.symm.trans hd₁))
  exact hout₀.symm.trans (hout.trans hout₁)

private theorem isSigma_one_exists_levelForces {X : Set ℕ} {T : Descriptive.tree Bool}
    (hTc : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle)
    (e : Code) (v : ℕ) :
    IsSigma X 1 (fun k : ℕ => ∃ L : ℕ, levelForces X T e k v L) := by
  let words (L : ℕ) : List (List Bool) := (List.replicate L [false, true]).sections
  have hwords : Primrec words :=
    Primrec.list_sections.comp
      (Primrec.list_replicate.comp Primrec.id (Primrec.const [false, true]))
  have hget : ComputableIn {X.oracle} fun p : (ℕ × ℕ) × ℕ => (words p.1.2).getD p.2 [] :=
    ((Primrec.list_getD ([] : List Bool)).comp
      (hwords.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).computableIn
  have hmemT : IsSigma X 0 (fun p : (ℕ × ℕ) × ℕ => (words p.1.2).getD p.2 [] ∈ T) :=
    (isSigma_zero_mem_iff_turingReducible_image_encode.2 hTc).preimage hget
  have hev : IsSigma X 0 (fun p : (ℕ × ℕ) × ℕ =>
      Code.AgreesAt (Code.bitAnswers (X.joinBits ((words p.1.2).getD p.2 [])))
        p.1.2 e (fun _ => v) p.1.1) :=
    (isSigma_zero_agreesAt_joinBits X e).preimage
      (hget.pair ((ComputableIn.snd.comp ComputableIn.fst).pair
        ((ComputableIn.fst.comp ComputableIn.fst).pair (ComputableIn.const v))))
  have hbound : ComputableIn {X.oracle} (fun p : ℕ × ℕ => (words p.2).length) :=
    (Primrec.list_length.comp (hwords.comp Primrec.snd)).computableIn
  have hbody : IsSigma X 0 (fun p : ℕ × ℕ =>
      ∀ i < (words p.2).length, (words p.2).getD i [] ∈ T →
        Code.AgreesAt (Code.bitAnswers (X.joinBits ((words p.2).getD i [])))
          p.2 e (fun _ => v) p.1) :=
    (IsSigma.imp (isPi_zero_iff.2 hmemT) hev).forall_lt hbound
  refine (hbody.one_of_zero.exists_nat).of_eq fun k => exists_congr fun L => ?_
  constructor
  · intro hall w hlen hwT
    have hwmem : w ∈ words L :=
      List.mem_sections_replicate.2 ⟨hlen, fun b _ => by cases b <;> simp⟩
    obtain ⟨i, hi, hget_eq⟩ := List.getElem_of_mem hwmem
    have hd : (words L).getD i [] = w := by simp [List.getD, hi, hget_eq]
    have h := hall i hi (hd.symm ▸ hwT)
    rwa [hd] at h
  · intro hlev i hi hwT
    have hmem : (words L)[i] ∈ words L := List.getElem_mem hi
    have hlen : ((words L).getD i []).length = L := by
      simpa [List.getD, hi] using (List.mem_sections_replicate.1 hmem).1
    exact hlev _ hlen hwT

/-! ### Cone avoidance basis theorems -/

/-- **Single forcing step for cone avoidance.** If `C` is not Turing reducible to `X`, then for
every infinite `X`-computable binary tree `T` and every oracle program `e`, there is an infinite
`X`-computable subtree `T' ≤ T` and an input `k : ℕ` such that for every branch
`f ∈ Descriptive.Tree.body T'`, program `e` does not output `C.indicator 1 k` on input `k` relative
to `{n | f n = true}.join X`. -/
theorem exists_infinite_subtree_avoiding_code {X C : Set ℕ}
    (hCX : ¬ TuringReducible C.oracle X.oracle) {T : Descriptive.tree Bool}
    (hinf : (T : Set (List Bool)).Infinite)
    (hTc : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle) (e : Code) :
    ∃ T' : Descriptive.tree Bool, T' ≤ T ∧ (T' : Set (List Bool)).Infinite ∧
      TuringReducible (Encodable.encode '' (T' : Set (List Bool))).oracle X.oracle ∧
      ∃ k : ℕ, ∀ f ∈ Descriptive.Tree.body T',
        C.indicator 1 k ∉ Code.eval ({n | f n = true}.join X).oracle e k := by
  by_contra hnone
  have hfin : ∀ k : ℕ, (avoidTree X T e k (C.indicator 1 k) : Set (List Bool)).Finite := by
    intro k
    by_contra hinfk
    exact hnone ⟨avoidTree X T e k (C.indicator 1 k), fun _ hw => (mem_avoidTree.1 hw).1, hinfk,
      turingReducible_encode_avoidTree hTc e k (C.indicator 1 k), k,
      fun _ hf => not_mem_eval_of_branch_avoidTree hf⟩
  exact hCX (turingReducible_of_isSigma_one_indicator
    (R := fun k v => ∃ L : ℕ, levelForces X T e k v L)
    (isSigma_one_exists_levelForces hTc e 1) (isSigma_one_exists_levelForces hTc e 0)
    (fun k => let ⟨L, hL⟩ := exists_levelForces_of_finite_avoidTree (hfin k); ⟨L, hL⟩)
    (fun k ⟨_, hLv⟩ => by
      obtain ⟨L, hL⟩ := exists_levelForces_of_finite_avoidTree (hfin k)
      have heq := eq_of_levelForces hinf hL hLv
      by_cases hk : k ∈ C <;> simp [hk] at heq))

/-- **Relativized Simultaneous Cone Avoidance Basis Theorem** (Jockusch–Soare; related to the
Gandy–Kreisel–Tait basis argument in Simpson Lemma VIII.2.23, from which Theorem VIII.2.24 derives
countable coded `ω`-model omission): given an oracle `X` and a countable family `C : ι → Set ℕ`
with `∀ i, ¬ TuringReducible (C i).oracle X.oracle`, every infinite `X`-computable binary tree `T`
has an infinite branch `f ∈ Descriptive.Tree.body T` such that no `C i` is Turing reducible to
`{k | f k = true}.join X`. -/
theorem exists_path_forall_not_turingReducible_join {ι : Type*} [Countable ι] (X : Set ℕ)
    (C : ι → Set ℕ) (hCX : ∀ i : ι, ¬ TuringReducible (C i).oracle X.oracle)
    (T : Descriptive.tree Bool) (hinf : (T : Set (List Bool)).Infinite)
    (hTc : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle) :
    ∃ f ∈ Descriptive.Tree.body T,
      ∀ i : ι, ¬ TuringReducible (C i).oracle ({k | f k = true}.join X).oracle := by
  let P := {S : Descriptive.tree Bool // (S : Set (List Bool)).Infinite ∧
    TuringReducible (Encodable.encode '' (S : Set (List Bool))).oracle X.oracle}
  let : Encodable (ι × Code) := Encodable.ofCountable (ι × Code)
  let 𝒟 : ι × Code → Order.Cofinal Pᵒᵈ := fun p =>
    { carrier := {S | ∃ k : ℕ, ∀ f ∈ Descriptive.Tree.body (OrderDual.ofDual S).val,
        (C p.1).indicator 1 k ∉ Code.eval ({n | f n = true}.join X).oracle p.2 k}
      isCofinal := fun S => by
        obtain ⟨T', hle, hinf', hTc', hk⟩ := exists_infinite_subtree_avoiding_code (hCX p.1)
          (OrderDual.ofDual S).property.1 (OrderDual.ofDual S).property.2 p.2
        exact ⟨OrderDual.toDual ⟨T', hinf', hTc'⟩, hk, hle⟩ }
  let seq : ℕ → Pᵒᵈ := Order.sequenceOfCofinals (OrderDual.toDual ⟨T, hinf, hTc⟩) 𝒟
  have hanti : Antitone fun s => (OrderDual.ofDual (seq s)).val := fun _ _ h =>
    Order.sequenceOfCofinals.monotone _ 𝒟 h
  obtain ⟨f, hf⟩ := Descriptive.Tree.nonempty_iInter_body_of_antitone_infinite hanti
    fun s => (OrderDual.ofDual (seq s)).property.1
  refine ⟨f, Set.mem_iInter.1 hf 0, fun i hred => ?_⟩
  obtain ⟨e, he⟩ := Code.turingReducible_iff_exists_code.1 hred
  obtain ⟨k, hk⟩ := Order.sequenceOfCofinals.encode_mem (OrderDual.toDual ⟨T, hinf, hTc⟩) 𝒟 (i, e)
  refine hk f (Set.mem_iInter.1 hf (Encodable.encode (i, e) + 1)) ?_
  rw [he, Set.oracle_apply]; exact Part.mem_some _

/-- **Relativized single-cone avoidance basis theorem** (relativization of Dzhafarov–Mummert
Theorem 2.8.23): if `C` is not Turing reducible to `X`, every infinite `X`-computable binary tree
`T` has an infinite branch `f ∈ Descriptive.Tree.body T` such that `C` is not Turing reducible to
`{k | f k = true}.join X`. -/
theorem exists_path_not_turingReducible_join {X C : Set ℕ}
    (hCX : ¬ TuringReducible C.oracle X.oracle)
    (T : Descriptive.tree Bool) (hinf : (T : Set (List Bool)).Infinite)
    (hTc : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle) :
    ∃ f ∈ Descriptive.Tree.body T,
      ¬ TuringReducible C.oracle ({k | f k = true}.join X).oracle := by
  obtain ⟨f, hf, havoid⟩ := exists_path_forall_not_turingReducible_join X (fun _ : Unit => C)
    (fun _ => hCX) T hinf hTc
  exact ⟨f, hf, havoid ()⟩

/-- **Simultaneous cone avoidance basis theorem** (unrelativized): for any countable family of
noncomputable sets `C : ι → Set ℕ`, every infinite computable binary tree `T` has an infinite
branch `f ∈ Descriptive.Tree.body T` such that no `C i` is Turing reducible to
`{k | f k = true}`. -/
theorem exists_path_forall_not_turingReducible {ι : Type*} [Countable ι]
    (C : ι → Set ℕ) (hC : ∀ i : ι, ¬ ComputablePred (· ∈ C i))
    (T : Descriptive.tree Bool) (hinf : (T : Set (List Bool)).Infinite)
    (hTc : ComputablePred (· ∈ Encodable.encode '' (T : Set (List Bool)))) :
    ∃ f ∈ Descriptive.Tree.body T,
      ∀ i : ι, ¬ TuringReducible (C i).oracle ({k | f k = true} : Set ℕ).oracle := by
  obtain ⟨f, hf, havoid⟩ := exists_path_forall_not_turingReducible_join ∅ C
    (fun i h => hC i ((Set.turingReducible_empty_iff (C i)).1 h))
    T hinf ((Set.turingReducible_empty_iff _).2 hTc)
  exact ⟨f, hf, fun i h => havoid i (h.trans Set.turingReducible_join_left)⟩

/-- **Single-cone avoidance basis theorem** (unrelativized; Dzhafarov–Mummert Theorem 2.8.23): for
any noncomputable set `C`, every infinite computable binary tree `T` has an infinite branch
`f ∈ Descriptive.Tree.body T` such that `C` is not Turing reducible to `{k | f k = true}`. -/
theorem exists_path_not_turingReducible {C : Set ℕ} (hC : ¬ ComputablePred (· ∈ C))
    (T : Descriptive.tree Bool) (hinf : (T : Set (List Bool)).Infinite)
    (hTc : ComputablePred (· ∈ Encodable.encode '' (T : Set (List Bool)))) :
    ∃ f ∈ Descriptive.Tree.body T,
      ¬ TuringReducible C.oracle ({k | f k = true} : Set ℕ).oracle := by
  obtain ⟨f, hf, havoid⟩ := exists_path_forall_not_turingReducible
    (fun _ : Unit => C) (fun _ => hC) T hinf hTc
  exact ⟨f, hf, havoid ()⟩

end TauCeti.SecondOrderArithmetic
