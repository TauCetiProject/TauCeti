/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Descriptive.Tree
public import TauCeti.Computability.Join
public import TauCeti.Computability.SingleOracle.Code
import Mathlib.Data.Set.Finite.List
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.SingleOracle.BitString
import TauCeti.SetTheory.Descriptive.WellFoundedTree

/-!
# The Relativized Simultaneous Cone Avoidance Basis Theorem

This file proves the **Relativized Simultaneous Cone Avoidance Basis Theorem**: given an oracle
`X : Set ℕ`, a countable family `C : ι → Set ℕ` of sets with `∀ i, ¬ (C i ≤_T X)`, and an
infinite `X`-computable binary tree `T : Descriptive.tree Bool`, there is an infinite branch
`f : ℕ → Bool` through `T` such that `∀ i, ¬ (C i ≤_T ({k | f k = true} ⊕ X))`.

The forcing step (`exists_infinite_subtree_avoiding_code`) diagonalizes against a single oracle
program `e` trying to compute `C` from the parity join with `X`: for each `k : ℕ`, the pruned
subtree `avoidTree X T e k v` removes nodes `w` on which `e` halts on `k` with output `v` within
fuel `w.length` against the finite interleaved join bit-string `joinBits X w`. If every
`avoidTree X T e k (C.indicator 1 k)` were finite, compactness over `Bool` would force every
level `L` past a finite threshold to decide `e(k) = C.indicator 1 k`, giving a `Δ⁰₁(X)` definition
of `C` and contradicting `¬ (C ≤_T X)`. Iterating this step along a surjection
`ℕ → Option (ι × Code)` yields an antitone sequence of infinite `X`-computable subtrees whose
intersection contains a common infinite branch avoiding every cone `C i` simultaneously.

## Main results

* `TauCeti.SecondOrderArithmetic.exists_infinite_subtree_avoiding_code`: a single forcing step
  pruning an infinite `X`-computable binary tree to defeat a program computing `C ≰_T X`.
* `TauCeti.SecondOrderArithmetic.cone_avoidance_basis_theorem`: the Relativized Simultaneous
  Cone Avoidance Basis Theorem for any countable family of non-`X`-computable sets.
* `TauCeti.SecondOrderArithmetic.exists_path_not_turingReducible_join`: the relativized
  single-cone avoidance corollary.
* `TauCeti.SecondOrderArithmetic.exists_path_not_turingReducible_of_not_computable`: the
  unrelativized simultaneous cone avoidance corollary.
* `TauCeti.SecondOrderArithmetic.exists_path_not_turingReducible`: the unrelativized
  single-cone avoidance corollary.

## References

* C. G. Jockusch and R. I. Soare, *Π⁰₁ classes and degrees of theories*, Trans. Amer. Math. Soc.
  173 (1972), 33–56, Theorem 2.5.
* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, Theorem VIII.2.24.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, Theorem 2.8.23.
-/

public section

namespace TauCeti.SecondOrderArithmetic

open TauCeti.Oracle.Single TauCeti.ArithmeticalHierarchy

/-! ### Finite interleaved join strings and binary-list enumeration -/

/-- The finite binary string of length `2 * w.length` interleaving `w` at even indices with the
characteristic bits of `X` at odd indices. -/
private noncomputable def joinBits (X : Set ℕ) (w : List Bool) : List Bool :=
  (List.range (2 * w.length)).map fun z =>
    if z % 2 = 0 then w.getD (z / 2) false else X.indicator 1 (z / 2) == 1

private theorem joinBits_length (X : Set ℕ) (w : List Bool) :
    (joinBits X w).length = 2 * w.length := by
  simp [joinBits]

private theorem joinBits_prefix {X : Set ℕ} {u v : List Bool} (huv : u <+: v) :
    joinBits X u <+: joinBits X v := by
  obtain ⟨t, rfl⟩ := huv
  rw [List.prefix_iff_getElem?]
  intro z hz
  rw [joinBits_length] at hz
  have hlt_v : z < 2 * (u ++ t).length := by simp; omega
  have hlt_u : z / 2 < u.length := by omega
  simp only [joinBits, List.getElem?_map, List.getElem_map, List.getElem?_range hlt_v,
    List.getElem_range, Option.map_some, Option.some.injEq]
  split_ifs with h
  · simp [List.getD, List.getElem?_append_left hlt_u, hlt_u]
  · rfl

private theorem extendsBits_join_joinBits (X : Set ℕ) (f : ℕ → Bool) (m : ℕ) :
    ({n | f n = true}.join X).ExtendsBits (joinBits X (Descriptive.Tree.initialSegment f m)) := by
  rw [Set.extendsBits_iff_getElem]
  intro z hz
  rw [joinBits_length, Descriptive.Tree.length_initialSegment] at hz
  have hhalf : z / 2 < m := by omega
  simp only [joinBits, List.getElem_map, List.getElem_range]
  split_ifs with h
  · simp [Set.mem_join, h, Descriptive.Tree.initialSegment_def, List.getD, hhalf]
  · have hodd : z % 2 = 1 := by omega
    by_cases hX : z / 2 ∈ X <;> simp [Set.mem_join, hodd, hX]

private theorem computableIn_joinBits (X : Set ℕ) :
    ComputableIn {X.oracle} (joinBits X) := by
  have heven : ComputableIn {X.oracle} fun p : List Bool × ℕ => p.1.getD (p.2 / 2) false :=
    (Primrec.list_getD false).computableIn.comp
      (ComputableIn.fst.pair
        ((Primrec.nat_div.comp Primrec.id (Primrec.const 2)).computableIn.comp ComputableIn.snd))
  have hodd : ComputableIn {X.oracle} fun p : List Bool × ℕ => X.indicator 1 (p.2 / 2) == 1 :=
    (Primrec.beq.comp Primrec.id (Primrec.const 1)).computableIn.comp
      (X.computableIn_indicator.comp
        ((Primrec.nat_div.comp Primrec.id (Primrec.const 2)).computableIn.comp ComputableIn.snd))
  have hguard : ComputableIn {X.oracle} fun p : List Bool × ℕ => p.2 % 2 == 0 :=
    (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)).computableIn.comp ComputableIn.snd
  have hbit : ComputableIn₂ {X.oracle} fun (w : List Bool) (z : ℕ) =>
      if z % 2 = 0 then w.getD (z / 2) false else X.indicator 1 (z / 2) == 1 := by
    refine RecursiveIn.of_eq
      ((Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).computableIn.comp (hguard.pair (heven.pair hodd))) ?_
    intro p
    simp only [Part.some_inj]
    split_ifs with h <;> simp [h]
  have hlen : ComputableIn {X.oracle} fun w : List Bool => 2 * w.length :=
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.list_length).computableIn
  exact hbit.list_range_map.comp (ComputableIn.id.pair hlen)

/-- The length-`L` list of the first `L` binary digits of `c`. -/
private def bitsOfNat (L c : ℕ) : List Bool :=
  (List.range L).map (Nat.testBit c)

private theorem bitsOfNat_length (L c : ℕ) : (bitsOfNat L c).length = L := by
  simp [bitsOfNat]

private theorem primrec₂_bitsOfNat : Primrec₂ bitsOfNat :=
  Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (Primrec.nat_testBit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

private theorem exists_lt_two_pow_bitsOfNat (w : List Bool) :
    ∃ c < 2 ^ w.length, bitsOfNat w.length c = w := by
  induction w with
  | nil => exact ⟨0, by simp, rfl⟩
  | cons b w ih =>
    obtain ⟨c, hc, hbits⟩ := ih
    refine ⟨2 * c + b.toNat, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      cases b <;> simp <;> omega
    · apply List.ext_getElem (by simp [bitsOfNat])
      intro i hi₁ hi₂
      simp only [bitsOfNat, List.getElem_map, List.getElem_range]
      cases i with
      | zero => cases b <;> simp [Nat.testBit_zero]
      | succ i =>
        have hi : i < w.length := by simpa using hi₂
        have hstep := congrArg (fun l => l[i]?) hbits
        simp only [bitsOfNat, List.getElem?_map, List.getElem?_range hi, Option.map_some,
          List.getElem?_eq_getElem hi, Option.some.injEq] at hstep
        have hdiv : (2 * c + b.toNat) / 2 = c := by cases b <;> simp [Nat.mul_add_div]
        simpa [Nat.testBit_succ, hdiv] using hstep

/-! ### Bounded evaluation against partial joins and pruned subtrees -/

/-- `evalsTo X e w L k v` holds when program `e` halts on input `k` with output `v` within fuel
`L` against the finite interleaved join string `joinBits X w`. -/
private def evalsTo (X : Set ℕ) (e : Code) (w : List Bool) (L k v : ℕ) : Prop :=
  ∃ d : Code.Halt, Code.evaln (Code.bitAnswers (joinBits X w)) L e k = some d ∧ d.output = v

private theorem evalsTo_mono {X : Set ℕ} {e : Code} {u v : List Bool} {L₁ L₂ k out : ℕ}
    (huv : u <+: v) (hL : L₁ ≤ L₂) (h : evalsTo X e u L₁ k out) :
    evalsTo X e v L₂ k out := by
  obtain ⟨d, hd, hout⟩ := h
  exact ⟨d, Code.evaln_mono hL (Code.evaln_bitAnswers_of_prefix (joinBits_prefix huv) hd), hout⟩

private theorem isSigma_zero_evalsTo (X : Set ℕ) (e : Code) :
    IsSigma X 0 (fun p : List Bool × ℕ × ℕ × ℕ => evalsTo X e p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hargs : ComputableIn {X.oracle}
      (fun p : List Bool × ℕ × ℕ × ℕ => (joinBits X p.1, p.2.1, e, p.2.2.1)) :=
    ((computableIn_joinBits X).comp ComputableIn.fst).pair
      ((ComputableIn.fst.comp ComputableIn.snd).pair
        ((ComputableIn.const e).pair
          (ComputableIn.fst.comp (ComputableIn.snd.comp ComputableIn.snd))))
  have hrun : ComputableIn {X.oracle} fun p : List Bool × ℕ × ℕ × ℕ =>
      (Code.evaln (Code.bitAnswers (joinBits X p.1)) p.2.1 e p.2.2.1).map Code.Halt.output :=
    (Primrec.option_map Primrec.id
      (Code.Halt.primrec_output.comp Primrec.snd).to₂).computableIn.comp
      (Code.primrec_evaln_bitAnswers.computableIn.comp hargs)
  have hdec : ComputableIn {X.oracle} fun p : List Bool × ℕ × ℕ × ℕ =>
      decide ((Code.evaln (Code.bitAnswers (joinBits X p.1)) p.2.1 e p.2.2.1).map Code.Halt.output =
        some p.2.2.2) :=
    Primrec.eq.decide.computableIn.comp
      (hrun.pair (Primrec.option_some.computableIn.comp
        (ComputableIn.snd.comp (ComputableIn.snd.comp ComputableIn.snd))))
  refine isSigma_zero_iff.2 ⟨_, hdec, fun p => ?_⟩
  simp only [decide_eq_true_eq, Option.map_eq_some_iff, evalsTo]

/-- The subtree of `T` removing nodes `w` where `e` halts on `k` with output `v` within fuel
`w.length` against `joinBits X w`. -/
private noncomputable def avoidTree (X : Set ℕ) (T : Descriptive.tree Bool)
    (e : Code) (k v : ℕ) : Descriptive.tree Bool :=
  ⟨{w | w ∈ (T : Set (List Bool)) ∧ ¬ evalsTo X e w w.length k v}, by
    rintro w a ⟨hwT, hnot⟩
    have hpre : w <+: w ++ [a] := List.prefix_append w [a]
    exact ⟨Descriptive.Tree.mem_of_prefix hpre hwT,
      fun hev => hnot (evalsTo_mono hpre (by simp) hev)⟩⟩

private theorem not_mem_eval_of_branch_avoidTree {X : Set ℕ} {T : Descriptive.tree Bool}
    {e : Code} {k v : ℕ} {f : ℕ → Bool}
    (hf : ∀ n : ℕ, Descriptive.Tree.initialSegment f n ∈ avoidTree X T e k v) :
    v ∉ Code.eval ({n | f n = true}.join X).oracle e k := by
  intro hv
  obtain ⟨fuel, d, hd, hout⟩ :=
    Code.exists_evaln_eq_some_of_mem_eval (σ := Code.setAnswers ({n | f n = true}.join X))
      (by simp) hv
  have hext := extendsBits_join_joinBits X f fuel
  have hbit : Code.evaln (Code.bitAnswers (joinBits X (Descriptive.Tree.initialSegment f fuel)))
      fuel e k = some d := by
    refine Code.evaln_eq_some_of_eqOn hd fun z hz => ?_
    have hzlen : z < (joinBits X (Descriptive.Tree.initialSegment f fuel)).length := by
      have huse := Code.evaln_use_le hd
      rw [joinBits_length, Descriptive.Tree.length_initialSegment]
      exact (Set.mem_Iio.1 hz).trans_le (huse.trans (by omega))
    exact Code.setAnswers_eq_bitAnswers_of_extendsBits hext hzlen
  exact (hf fuel).2 ⟨d, by simpa [Descriptive.Tree.length_initialSegment] using hbit, hout⟩

private theorem turingReducible_encode_avoidTree {X : Set ℕ} {T : Descriptive.tree Bool}
    (hTc : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle)
    (e : Code) (k v : ℕ) :
    TuringReducible (Encodable.encode '' (avoidTree X T e k v : Set (List Bool))).oracle
      X.oracle := by
  have hmemT : IsSigma X 0 (fun w : List Bool => w ∈ (T : Set (List Bool))) :=
    ((isSigma_zero_mem_iff_turingReducible.2 hTc).preimage Primrec.encode.computableIn).of_eq
      fun _ => Encodable.encode_injective.mem_set_image
  have hev : IsSigma X 0 (fun w : List Bool => evalsTo X e w w.length k v) :=
    (isSigma_zero_evalsTo X e).preimage
      (ComputableIn.id.pair (Primrec.list_length.computableIn.pair
        ((ComputableIn.const k).pair (ComputableIn.const v))))
  have hnot : IsSigma X 0 (fun w : List Bool => ¬ evalsTo X e w w.length k v) :=
    isSigma_not_iff.2 (isPi_zero_iff.2 hev)
  obtain ⟨b, hb, hbeq⟩ := isSigma_zero_iff.1 (hmemT.and hnot)
  have hmap : ComputableIn {X.oracle} fun n : ℕ => (Encodable.decode₂ (List Bool) n).map b :=
    Primrec.decode₂.computableIn.option_map (hb.comp ComputableIn.snd)
  refine isSigma_zero_mem_iff_turingReducible.1 (isSigma_zero_iff.2
    ⟨fun n => ((Encodable.decode₂ (List Bool) n).map b).getD false,
      (Primrec.option_getD.comp Primrec.id (Primrec.const false)).computableIn.comp hmap,
      fun n => ?_⟩)
  cases hdec : Encodable.decode₂ (List Bool) n with
  | none =>
    simp only [hdec, Option.map_none, Option.getD_none, Bool.false_eq_true, false_iff,
      Set.mem_image, not_exists, not_and]
    intro w _ hw
    have : Encodable.decode₂ (List Bool) n = some w := Encodable.mem_decode₂.2 hw
    simp [hdec] at this
  | some w =>
    have hw : Encodable.encode w = n := Encodable.mem_decode₂.1 hdec
    simp only [hdec, Option.map_some, Option.getD_some, hbeq, Set.mem_image]
    exact ⟨fun h => ⟨w, h, hw⟩, fun ⟨w', hw', he⟩ =>
      (Encodable.encode_injective (he.trans hw.symm)) ▸ hw'⟩

/-! ### Level forcing and the `Δ⁰₁(X)` dichotomy -/

/-- Every node of `T` of length `L` forces program `e` on input `k` to output `v` within fuel
`L`. -/
private def levelForces (X : Set ℕ) (T : Descriptive.tree Bool) (e : Code) (k v L : ℕ) : Prop :=
  ∀ w : List Bool, w.length = L → w ∈ T → evalsTo X e w L k v

private theorem exists_levelForces_of_finite_avoidTree {X : Set ℕ} {T : Descriptive.tree Bool}
    {e : Code} {k v : ℕ} (hfin : (avoidTree X T e k v : Set (List Bool)).Finite) :
    ∃ L : ℕ, levelForces X T e k v L := by
  obtain ⟨M, hM⟩ := (hfin.image List.length).bddAbove
  refine ⟨M + 1, fun w hlen hwT => ?_⟩
  by_contra hnot
  have hle : w.length ≤ M := hM ⟨w, ⟨hwT, hlen ▸ hnot⟩, rfl⟩
  omega

private theorem not_levelForces_zero_and_one {X : Set ℕ} {T : Descriptive.tree Bool}
    (hinf : (T : Set (List Bool)).Infinite) {e : Code} {k L₀ L₁ : ℕ} :
    ¬ (levelForces X T e k 0 L₀ ∧ levelForces X T e k 1 L₁) := by
  rintro ⟨h0, h1⟩
  let L := max L₀ L₁
  obtain ⟨w, hwT, hwlen⟩ := (hinf.sdiff (List.finite_length_lt Bool L)).nonempty
  have hL : L ≤ w.length := Nat.le_of_not_lt hwlen
  have hlen₀ : (w.take L₀).length = L₀ := List.length_take_of_le ((le_max_left L₀ L₁).trans hL)
  have hlen₁ : (w.take L₁).length = L₁ := List.length_take_of_le ((le_max_right L₀ L₁).trans hL)
  have hev₀ := h0 (w.take L₀) hlen₀ (Descriptive.Tree.mem_of_prefix (w.take_prefix L₀) hwT)
  have hev₁ := h1 (w.take L₁) hlen₁ (Descriptive.Tree.mem_of_prefix (w.take_prefix L₁) hwT)
  have htake : ∀ {a b : ℕ}, a ≤ b → w.take a <+: w.take b := fun {a b} hab => by
    rw [List.prefix_iff_getElem?]
    intro i hi
    have hia : i < a := lt_of_lt_of_le hi (List.length_take_le a w)
    rw [List.getElem?_take_of_lt (hia.trans_le hab), List.getElem_take,
      List.getElem?_eq_getElem (lt_of_lt_of_le hi (List.length_take_le' a w))]
  obtain ⟨d₀, hd₀, hout₀⟩ := evalsTo_mono (htake (le_max_left L₀ L₁)) (le_max_left L₀ L₁) hev₀
  obtain ⟨d₁, hd₁, hout₁⟩ := evalsTo_mono (htake (le_max_right L₀ L₁)) (le_max_right L₀ L₁) hev₁
  have : d₀.output = d₁.output := congrArg Code.Halt.output (Option.some.inj (hd₀.symm.trans hd₁))
  omega

private theorem isSigma_one_exists_levelForces {X : Set ℕ} {T : Descriptive.tree Bool}
    (hTc : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle)
    (e : Code) (v : ℕ) :
    IsSigma X 1 (fun k : ℕ => ∃ L : ℕ, levelForces X T e k v L) := by
  have hmemT : IsSigma X 0 (fun p : (ℕ × ℕ) × ℕ =>
      bitsOfNat p.1.2 p.2 ∈ (T : Set (List Bool))) :=
    ((isSigma_zero_mem_iff_turingReducible.2 hTc).preimage Primrec.encode.computableIn).preimage
      (primrec₂_bitsOfNat.computableIn.comp
        ((ComputableIn.snd.comp ComputableIn.fst).pair ComputableIn.snd)) |>.of_eq
      fun _ => Encodable.encode_injective.mem_set_image
  have hev : IsSigma X 0 (fun p : (ℕ × ℕ) × ℕ =>
      evalsTo X e (bitsOfNat p.1.2 p.2) p.1.2 p.1.1 v) :=
    (isSigma_zero_evalsTo X e).preimage
      ((primrec₂_bitsOfNat.computableIn.comp
          ((ComputableIn.snd.comp ComputableIn.fst).pair ComputableIn.snd)).pair
        ((ComputableIn.snd.comp ComputableIn.fst).pair
          ((ComputableIn.fst.comp ComputableIn.fst).pair (ComputableIn.const v))))
  have hbound : ComputableIn {X.oracle} (fun p : ℕ × ℕ => 2 ^ p.2) :=
    (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd).computableIn
  have hbody : IsSigma X 0 (fun p : ℕ × ℕ =>
      ∀ c < 2 ^ p.2, bitsOfNat p.2 c ∈ (T : Set (List Bool)) →
        evalsTo X e (bitsOfNat p.2 c) p.2 p.1 v) :=
    (IsSigma.imp (isPi_zero_iff.2 hmemT) hev).forall_lt hbound
  refine (hbody.one_of_zero.exists_nat).of_eq fun k => exists_congr fun L => ?_
  constructor
  · intro hall w hlen hwT
    obtain ⟨c, hc, hbits⟩ := exists_lt_two_pow_bitsOfNat w
    rw [hlen] at hc hbits
    simpa [hbits] using hall c hc (hbits.symm ▸ hwT)
  · intro hlev c _ hcT
    exact hlev (bitsOfNat L c) (bitsOfNat_length L c) hcT

/-! ### Cone avoidance basis theorems -/

/-- **Single forcing step for cone avoidance.** If `C` is not Turing reducible to `X`, then for
every infinite `X`-computable binary tree `T` and every oracle program `e`, there is an infinite
`X`-computable subtree `T' ⊆ T` and an input `k : ℕ` such that for every branch `f` of `T'`,
program `e` does not output `C.indicator 1 k` on input `k` relative to `{n | f n = true}.join X`. -/
theorem exists_infinite_subtree_avoiding_code {X C : Set ℕ}
    (hCX : ¬ TuringReducible C.oracle X.oracle) {T : Set (List Bool)}
    (hT : T ∈ Descriptive.tree Bool) (hinf : T.Infinite)
    (hTc : TuringReducible (Encodable.encode '' T).oracle X.oracle) (e : Code) :
    ∃ T' : Set (List Bool), T' ⊆ T ∧ T' ∈ Descriptive.tree Bool ∧ T'.Infinite ∧
      TuringReducible (Encodable.encode '' T').oracle X.oracle ∧
      ∃ k : ℕ, ∀ f : ℕ → Bool, (∀ n : ℕ, List.ofFn (fun i : Fin n => f i) ∈ T') →
        C.indicator 1 k ∉ Code.eval ({n | f n = true}.join X).oracle e k := by
  let T₀ : Descriptive.tree Bool := ⟨T, hT⟩
  by_contra hnone
  have hfin : ∀ k : ℕ, (avoidTree X T₀ e k (C.indicator 1 k) : Set (List Bool)).Finite := by
    intro k
    by_contra hinfk
    refine hnone ⟨avoidTree X T₀ e k (C.indicator 1 k), fun _ hw => hw.1,
      (avoidTree X T₀ e k (C.indicator 1 k)).property, hinfk,
      turingReducible_encode_avoidTree hTc e k (C.indicator 1 k), k, fun f hf => ?_⟩
    exact not_mem_eval_of_branch_avoidTree fun n => by
      simpa [Descriptive.Tree.initialSegment_def] using hf n
  have h1 : IsSigma X 1 (· ∈ C) :=
    (isSigma_one_exists_levelForces hTc e 1).of_eq fun k => by
      constructor
      · rintro ⟨L₁, hL₁⟩
        by_contra hk
        obtain ⟨L₀, hL₀⟩ := exists_levelForces_of_finite_avoidTree (hfin k)
        simp only [Set.indicator_of_notMem hk] at hL₀
        exact not_levelForces_zero_and_one hinf ⟨hL₀, hL₁⟩
      · intro hk
        obtain ⟨L₁, hL₁⟩ := exists_levelForces_of_finite_avoidTree (hfin k)
        simp only [Set.indicator_of_mem hk, Pi.one_apply] at hL₁
        exact ⟨L₁, hL₁⟩
  have h0 : IsPi X 1 (· ∈ C) :=
    isSigma_not_iff.1 ((isSigma_one_exists_levelForces hTc e 0).of_eq fun k => by
      constructor
      · rintro ⟨L₀, hL₀⟩ hk
        obtain ⟨L₁, hL₁⟩ := exists_levelForces_of_finite_avoidTree (hfin k)
        simp only [Set.indicator_of_mem hk, Pi.one_apply] at hL₁
        exact not_levelForces_zero_and_one hinf ⟨hL₀, hL₁⟩
      · intro hk
        obtain ⟨L₀, hL₀⟩ := exists_levelForces_of_finite_avoidTree (hfin k)
        simp only [Set.indicator_of_notMem hk] at hL₀
        exact ⟨L₀, hL₀⟩)
  exact hCX (isDelta_one_mem_iff_turingReducible.1 (isDelta_iff.2 ⟨h1, h0⟩))

/-- The forcing sequence of infinite `X`-computable binary subtrees defeating each `(i, e)` listed
by `enum`. -/
private noncomputable def coneAvoidSeq {ι : Type*} (X : Set ℕ) (C : ι → Set ℕ)
    (hCX : ∀ i : ι, ¬ TuringReducible (C i).oracle X.oracle)
    (T : Descriptive.tree Bool) (hinf : (T : Set (List Bool)).Infinite)
    (hTc : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle)
    (enum : ℕ → Option (ι × Code)) :
    ℕ → {S : Descriptive.tree Bool // (S : Set (List Bool)).Infinite ∧
      TuringReducible (Encodable.encode '' (S : Set (List Bool))).oracle X.oracle}
  | 0 => ⟨T, hinf, hTc⟩
  | s + 1 =>
    let cur := coneAvoidSeq X C hCX T hinf hTc enum s
    match enum s with
    | none => cur
    | some (i, e) =>
      let h := exists_infinite_subtree_avoiding_code (hCX i)
        cur.val.property cur.property.1 cur.property.2 e
      ⟨⟨h.choose, h.choose_spec.2.1⟩, h.choose_spec.2.2.1, h.choose_spec.2.2.2.1⟩

private theorem coneAvoidSeq_succ_le {ι : Type*} (X : Set ℕ) (C : ι → Set ℕ)
    (hCX : ∀ i : ι, ¬ TuringReducible (C i).oracle X.oracle)
    (T : Descriptive.tree Bool) (hinf : (T : Set (List Bool)).Infinite)
    (hTc : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle)
    (enum : ℕ → Option (ι × Code)) (s : ℕ) :
    (coneAvoidSeq X C hCX T hinf hTc enum (s + 1)).val ≤
      (coneAvoidSeq X C hCX T hinf hTc enum s).val := by
  let cur := coneAvoidSeq X C hCX T hinf hTc enum s
  dsimp only [coneAvoidSeq]
  cases enum s with
  | none => exact le_rfl
  | some p =>
    exact (exists_infinite_subtree_avoiding_code (hCX p.1)
      cur.val.property cur.property.1 cur.property.2 p.2).choose_spec.1

/-- **Relativized Simultaneous Cone Avoidance Basis Theorem** (Jockusch–Soare; Simpson
Theorem VIII.2.24): given an oracle `X` and a countable family `C : ι → Set ℕ` of sets with
`∀ i, ¬ TuringReducible (C i).oracle X.oracle`, every infinite `X`-computable binary tree has an
infinite branch `f : ℕ → Bool` such that no `C i` is Turing reducible to
`{k | f k = true}.join X`. -/
theorem cone_avoidance_basis_theorem {ι : Type*} [Countable ι] (X : Set ℕ) (C : ι → Set ℕ)
    (hCX : ∀ i : ι, ¬ TuringReducible (C i).oracle X.oracle)
    (T : Set (List Bool)) (hT : T ∈ Descriptive.tree Bool) (hinf : T.Infinite)
    (hTc : TuringReducible (Encodable.encode '' T).oracle X.oracle) :
    ∃ f : ℕ → Bool, (∀ n : ℕ, List.ofFn (fun i : Fin n => f i) ∈ T) ∧
      ∀ i : ι, ¬ TuringReducible (C i).oracle ({k | f k = true}.join X).oracle := by
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Option (ι × Code))
  let seq := coneAvoidSeq X C hCX ⟨T, hT⟩ hinf hTc enum
  have hanti : Antitone fun s => (seq s).val :=
    antitone_nat_of_succ_le (coneAvoidSeq_succ_le X C hCX ⟨T, hT⟩ hinf hTc enum)
  let K : ℕ → Set (ℕ → Bool) := fun n => {x | Descriptive.Tree.initialSegment x n ∈ (seq n).val}
  have hK_anti : ∀ n, K (n + 1) ⊆ K n := fun n x hx =>
    Descriptive.Tree.mem_of_prefix
      (Descriptive.Tree.initialSegment_prefix_initialSegment x n.le_succ) (hanti n.le_succ hx)
  have hK_ne : ∀ n, (K n).Nonempty := fun n => by
    obtain ⟨w, hwT, hwlen⟩ := ((seq n).property.1.sdiff (List.finite_length_lt Bool n)).nonempty
    have hle : n ≤ w.length := Nat.le_of_not_lt hwlen
    refine ⟨fun i => w.getD i false, ?_⟩
    have hseg : Descriptive.Tree.initialSegment (fun i => w.getD i false) n = w.take n :=
      List.ext_getElem (by simp [List.length_take_of_le hle]) fun i _ hi => by
        have hiw : i < w.length := lt_of_lt_of_le hi (List.length_take_le' n w)
        simp [Descriptive.Tree.initialSegment_def, List.getD, hiw]
    simpa only [K, Set.mem_ofPred_eq, hseg] using
      Descriptive.Tree.mem_of_prefix (w.take_prefix n) hwT
  have hK_closed : ∀ n, IsClosed (K n) := fun n => by
    have hK_eq : K n = (fun (x : ℕ → Bool) (i : Fin n) => x i) ⁻¹'
        {v : Fin n → Bool | List.ofFn v ∈ (seq n).val} := by
      ext x; simp [K, Descriptive.Tree.initialSegment_def]
    rw [hK_eq]
    exact IsClosed.preimage (f := fun (x : ℕ → Bool) (i : Fin n) => x i)
      (continuous_pi fun i => continuous_apply (i : ℕ)) (isClosed_discrete _)
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hK_anti hK_ne (hK_closed 0).isCompact hK_closed
  have hmem : ∀ s n, List.ofFn (fun i : Fin n => f i) ∈ (seq s).val := fun s n => by
    rw [← Descriptive.Tree.initialSegment_def]
    exact Descriptive.Tree.mem_of_prefix
      (Descriptive.Tree.initialSegment_prefix_initialSegment f (le_max_right s n))
      (hanti (le_max_left s n) (Set.mem_iInter.1 hf (max s n)))
  refine ⟨f, hmem 0, fun i hred => ?_⟩
  obtain ⟨e, he⟩ := Code.turingReducible_iff_exists_code.1 hred
  obtain ⟨s, hs⟩ := henum (some (i, e))
  obtain ⟨k, hk⟩ := (exists_infinite_subtree_avoiding_code (hCX i)
    (seq s).val.property (seq s).property.1 (seq s).property.2 e).choose_spec.2.2.2.2
  refine hk f (fun n => by
    have hsn := hmem (s + 1) n; dsimp only [seq, coneAvoidSeq] at hsn; rwa [hs] at hsn) ?_
  rw [he, Set.oracle_apply]; exact Part.mem_some _

/-- **Relativized single-cone avoidance basis theorem** (Dzhafarov–Mummert Theorem 2.8.23): if `C`
is not Turing reducible to `X`, every infinite `X`-computable binary tree has an infinite branch `f`
such that `C` is not Turing reducible to `{k | f k = true}.join X`. -/
theorem exists_path_not_turingReducible_join {X C : Set ℕ}
    (hCX : ¬ TuringReducible C.oracle X.oracle)
    (T : Set (List Bool)) (hT : T ∈ Descriptive.tree Bool) (hinf : T.Infinite)
    (hTc : TuringReducible (Encodable.encode '' T).oracle X.oracle) :
    ∃ f : ℕ → Bool, (∀ n : ℕ, List.ofFn (fun i : Fin n => f i) ∈ T) ∧
      ¬ TuringReducible C.oracle ({k | f k = true}.join X).oracle := by
  obtain ⟨f, hf, havoid⟩ := cone_avoidance_basis_theorem X (fun _ : Unit => C)
    (fun _ => hCX) T hT hinf hTc
  exact ⟨f, hf, havoid ()⟩

/-- **Simultaneous cone avoidance basis theorem** (unrelativized): for any countable family of
noncomputable sets `C : ι → Set ℕ`, every infinite computable binary tree has an infinite branch
`f` such that no `C i` is Turing reducible to `{k | f k = true}`. -/
theorem exists_path_not_turingReducible_of_not_computable {ι : Type*} [Countable ι]
    (C : ι → Set ℕ) (hC : ∀ i : ι, ¬ ComputablePred (· ∈ C i))
    (T : Set (List Bool)) (hT : T ∈ Descriptive.tree Bool) (hinf : T.Infinite)
    (hTc : ComputablePred (· ∈ Encodable.encode '' T)) :
    ∃ f : ℕ → Bool, (∀ n : ℕ, List.ofFn (fun i : Fin n => f i) ∈ T) ∧
      ∀ i : ι, ¬ TuringReducible (C i).oracle ({k | f k = true} : Set ℕ).oracle := by
  obtain ⟨f, hf, havoid⟩ := cone_avoidance_basis_theorem ∅ C
    (fun i h => hC i ((Set.turingReducible_empty_iff (C i)).1 h))
    T hT hinf ((Set.turingReducible_empty_iff _).2 hTc)
  exact ⟨f, hf, fun i h => havoid i (h.trans Set.turingReducible_join_left)⟩

/-- **Single-cone avoidance basis theorem** (unrelativized): for any noncomputable set `C`, every
infinite computable binary tree has an infinite branch `f` such that `C` is not Turing reducible to
`{k | f k = true}`. -/
theorem exists_path_not_turingReducible {C : Set ℕ} (hC : ¬ ComputablePred (· ∈ C))
    (T : Set (List Bool)) (hT : T ∈ Descriptive.tree Bool) (hinf : T.Infinite)
    (hTc : ComputablePred (· ∈ Encodable.encode '' T)) :
    ∃ f : ℕ → Bool, (∀ n : ℕ, List.ofFn (fun i : Fin n => f i) ∈ T) ∧
      ¬ TuringReducible C.oracle ({k | f k = true} : Set ℕ).oracle := by
  obtain ⟨f, hf, havoid⟩ := exists_path_not_turingReducible_of_not_computable
    (fun _ : Unit => C) (fun _ => hC) T hT hinf hTc
  exact ⟨f, hf, havoid ()⟩

end TauCeti.SecondOrderArithmetic
