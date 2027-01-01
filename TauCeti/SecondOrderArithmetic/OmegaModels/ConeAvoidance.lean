/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Join
public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.SetTheory.Descriptive.WellFoundedTree
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Ideal
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.SingleOracle.FiniteStem
import TauCeti.SecondOrderArithmetic.OmegaModels.Tree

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
`C.indicator 1 k` were finite, uniform tree finiteness (`isSigma_succ_finite_tree`) and uniqueness
of forced values give a `Δ⁰₁(X)` definition of `C`, contradicting `¬ (C ≤_T X)`. Iterating this
step via `Order.sequenceOfCofinals` yields a decreasing sequence of infinite `X`-computable
subtrees, and compactness (`Descriptive.Tree.nonempty_iInter_body_of_antitone_infinite`) extracts a
common infinite branch avoiding every cone `C i` simultaneously.

## Main results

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

/-! ### Avoidance subtrees -/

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

private theorem not_mem_eval_of_branch_avoidTree {X : Set ℕ} {T : Descriptive.tree Bool}
    {e : Code} {k v : ℕ} {f : ℕ → Bool}
    (hf : f ∈ Descriptive.Tree.body (avoidTree X T e k v)) :
    v ∉ Code.eval ({n | f n = true}.join X).oracle e k := by
  intro hv
  obtain ⟨m, -, hag⟩ := Code.exists_le_forall_agreesAt_joinBits_of_mem_eval hv 0
  have hw : ({n | f n = true} : Set ℕ).ExtendsBits (Descriptive.Tree.initialSegment f m) :=
    Set.extendsBits_iff_getElem.2 fun _ _ => by simp [Descriptive.Tree.initialSegment_def]
  have hlen : (Descriptive.Tree.initialSegment f m).length = m :=
    Descriptive.Tree.length_initialSegment f m
  have hmem := (mem_avoidTree.1 (Descriptive.Tree.mem_body.1 hf m)).2
  rw [hlen] at hmem
  exact hmem (hag _ hlen hw)

private theorem isSigma_zero_notMem_avoidTree {X : Set ℕ} {T : Descriptive.tree Bool}
    (hTc : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle)
    (e : Code) (v : ℕ) :
    IsSigma X 0 fun p : ℕ × List Bool => p.2 ∉ avoidTree X T e p.1 v := by
  have hnotT : IsSigma X 0 fun p : ℕ × List Bool => p.2 ∉ T :=
    isPi_zero_iff.1 (isPi_not_iff.2
      ((isSigma_zero_mem_iff_turingReducible_image_encode.2 hTc).preimage ComputableIn.snd))
  have hev : IsSigma X 0 fun p : ℕ × List Bool =>
      Code.AgreesAt (Code.bitAnswers (X.joinBits p.2)) p.2.length e (fun _ => v) p.1 :=
    X.isSigma_zero_agreesAt_joinBits.preimage
      (ComputableIn.snd.pair ((Primrec.list_length.computableIn.comp ComputableIn.snd).pair
        ((ComputableIn.const e).pair (ComputableIn.fst.pair (ComputableIn.const v)))))
  exact (hnotT.or hev).of_eq fun _ => by simp only [mem_avoidTree]; tauto

private theorem turingReducible_encode_avoidTree {X : Set ℕ} {T : Descriptive.tree Bool}
    (hTc : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle)
    (e : Code) (k v : ℕ) :
    TuringReducible (Encodable.encode '' (avoidTree X T e k v : Set (List Bool))).oracle
      X.oracle :=
  isSigma_zero_mem_iff_turingReducible_image_encode.1 <|
    (isPi_zero_iff.1 (isPi_not_iff.2
      ((isSigma_zero_notMem_avoidTree hTc e v).preimage
        ((ComputableIn.const k).pair ComputableIn.id)))).of_eq fun _ => not_not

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
  have hsig : ∀ v : ℕ,
      IsSigma X 1 fun k : ℕ => (avoidTree X T e k v : Set (List Bool)).Finite := fun v =>
    isSigma_succ_finite_tree (n := 0) (fun k => avoidTree X T e k v)
      (isSigma_zero_notMem_avoidTree hTc e v).one_of_zero
  exact hCX (turingReducible_of_isSigma_one_indicator
    (R := fun k v => (avoidTree X T e k v : Set (List Bool)).Finite)
    (hsig 1) (hsig 0) hfin fun k hfin_v => by
      obtain ⟨L, hL⟩ := exists_levelForces_of_finite_avoidTree (hfin k)
      obtain ⟨Lv, hLv⟩ := exists_levelForces_of_finite_avoidTree hfin_v
      have heq := eq_of_levelForces hinf hL hLv
      by_cases hk : k ∈ C <;> simp [hk] at heq)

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
