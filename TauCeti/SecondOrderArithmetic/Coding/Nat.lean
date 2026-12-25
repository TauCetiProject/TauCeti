/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Basic
public import Mathlib.Data.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Godel.GodelBetaFunction
import Mathlib.Tactic.Linarith

/-!
# Standard-model (`ℕ`) properties of `L₂` pairing, `β`-coding, and finite sequences

This file establishes properties of the coding predicates from
`TauCeti.SecondOrderArithmetic.Coding.Basic` in the standard natural numbers `ℕ` (under the scoped
instance `L2.instCompatibleArithNat`), whose internal analogues in an arbitrary model `M ⊨ RCA₀`
depend on `RCA₀` arithmetic.

## Main results

* `TauCeti.SecondOrderArithmetic.L2.left_le_pair_nat`,
  `TauCeti.SecondOrderArithmetic.L2.right_le_pair_nat`, and
  `TauCeti.SecondOrderArithmetic.L2.pair_inj_nat`: lower bounds and injectivity of quadratic
  pairing on `ℕ` [S, II.2.2].
* `TauCeti.SecondOrderArithmetic.L2.exists_betaMem_iff_mem_finset`,
  `TauCeti.SecondOrderArithmetic.L2.IsCanonBeta.unique_nat`,
  `TauCeti.SecondOrderArithmetic.L2.IsCanonBeta.eq_of_betaMem_iff_nat`, and
  `TauCeti.SecondOrderArithmetic.L2.exists_isCanonBeta_and_betaMem_iff_mem_finset`: existence and
  uniqueness of canonical Gödel `β`-codes for finite sets of natural numbers
  [S, II.2.5; DM, 5.5.5].
* `TauCeti.SecondOrderArithmetic.L2.exists_isSeqCode_of_fin`,
  `TauCeti.SecondOrderArithmetic.L2.exists_isBinarySeqCode_of_fin`,
  `TauCeti.SecondOrderArithmetic.L2.IsSeqCode.lt_of_seqAt_nat`,
  `TauCeti.SecondOrderArithmetic.L2.IsSeqCode.seqAt_unique_nat`,
  `TauCeti.SecondOrderArithmetic.L2.IsSeqCode.len_le_nat`,
  `TauCeti.SecondOrderArithmetic.L2.IsSeqCode.len_unique_nat`,
  `TauCeti.SecondOrderArithmetic.L2.IsSeqCode.eq_of_seqAt_iff_nat`,
  `TauCeti.SecondOrderArithmetic.L2.isSeqPrefix_iff_nat`,
  `TauCeti.SecondOrderArithmetic.L2.IsSeqCode.isSeqPrefix_iff_nat`,
  `TauCeti.SecondOrderArithmetic.L2.IsBinarySeqCode.eq_zero_or_one_nat`, and
  `TauCeti.SecondOrderArithmetic.L2.IsBinarySeqCode.exists_fin_two_nat`: existence, bounds,
  prefix characterization, and uniqueness properties of coded finite sequences and binary sequences
  in `ℕ` [S, II.2.6, I.10.1].

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.10.1, II.2.2, II.2.5–II.2.6.
* [DM] D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §5.5.5.
-/

public section

namespace TauCeti.SecondOrderArithmetic.L2

open scoped TauCeti.SecondOrderArithmetic.L2

section Pairing

/-- Quadratic pairing on `ℕ` bounds its left argument: `i ≤ L2.pair i j` [S, II.2.2]. -/
theorem left_le_pair_nat (i j : ℕ) : i ≤ pair i j := by
  rw [pair_eq]
  exact Nat.le_add_left i _

/-- Quadratic pairing on `ℕ` bounds its right argument: `j ≤ L2.pair i j` [S, II.2.2]. -/
theorem right_le_pair_nat (i j : ℕ) : j ≤ pair i j := by
  rw [pair_eq]
  nlinarith

/-- Injectivity of quadratic pairing on `ℕ` [S, II.2.2]. -/
@[simp] theorem pair_inj_nat {i j i' j' : ℕ} :
    pair i j = pair i' j' ↔ i = i' ∧ j = j' := by
  constructor
  · intro h
    rw [pair_eq, pair_eq] at h
    rcases lt_trichotomy (i + j) (i' + j') with hlt | heq | hlt
    · nlinarith
    · rw [heq] at h; omega
    · nlinarith
  · rintro ⟨rfl, rfl⟩
    rfl

end Pairing

section BetaCoding

/-- Every finite set `S : Finset ℕ` bounded by `k` is represented by some Gödel `β`-code
`(k, m, n)` [S, II.2.5; DM, 5.5.5]. -/
theorem exists_betaMem_iff_mem_finset (S : Finset ℕ) (k : ℕ) (hk : ∀ x ∈ S, x < k) :
    ∃ m n : ℕ, ∀ i : ℕ, BetaMem k m n i ↔ i ∈ S := by
  let m := k.factorial
  let n := ∏ j ∈ S, (m * (j + 1) + 1)
  have hcop_pair : ∀ i j : ℕ, i < k → j < k → i ≠ j →
      Nat.Coprime (m * (i + 1) + 1) (m * (j + 1) + 1) := fun i j hi hj hij => by
    have haux : ∀ a b : ℕ, a < b → b < k →
        Nat.Coprime ((a + 1) * m + 1) ((b + 1) * m + 1) := fun a b hab hbk =>
      Nat.coprime_mul_succ (Nat.dvd_factorial (by omega) (by omega))
    rw [Nat.mul_comm m (i + 1), Nat.mul_comm m (j + 1)]
    exact (lt_or_gt_of_ne hij).elim (fun h => haux i j h hj) (fun h => (haux j i h hi).symm)
  have hn_pos : 0 < n := Finset.prod_pos fun j _ => Nat.succ_pos _
  refine ⟨m, n, fun i => ?_⟩
  simp only [betaMem_iff, lt_iff, add_eq, mul_eq, one_eq]
  constructor
  · rintro ⟨hik, q, -, hq⟩
    by_contra hiS
    have hcop : Nat.Coprime (m * (i + 1) + 1) n :=
      Nat.Coprime.prod_right fun j hj => hcop_pair i j hik (hk j hj) (fun h => hiS (h ▸ hj))
    have hdvd : m * (i + 1) + 1 ∣ n := ⟨q, hq.symm⟩
    have hle1 : m * (i + 1) + 1 ≤ 1 :=
      Nat.le_of_dvd Nat.one_pos (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
    have hm_pos : 0 < m := Nat.factorial_pos k
    nlinarith
  · intro hiS
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j => m * (j + 1) + 1) hiS
    have hq' : n = (m * (i + 1) + 1) * q := hq
    have hm_pos : 0 < m := Nat.factorial_pos k
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hq'; omega
    have hm1 : 2 ≤ m * (i + 1) + 1 := by nlinarith
    exact ⟨hk i hiS, q, Nat.lt_succ_of_lt (by rw [hq']; nlinarith), hq'.symm⟩

/-- A canonical `β`-code `c` uniquely determines its triple `(k, m, n)` on `ℕ`. -/
theorem IsCanonBeta.unique_nat {c k m n k' m' n' : ℕ}
    (h1 : IsCanonBeta c k m n) (h2 : IsCanonBeta c k' m' n') :
    k = k' ∧ m = m' ∧ n = n' := by
  rw [isCanonBeta_iff] at h1 h2
  obtain ⟨hk, hmn⟩ := pair_inj_nat.mp (h1.1.symm.trans h2.1)
  obtain ⟨hm, hn⟩ := pair_inj_nat.mp hmn
  exact ⟨hk, hm, hn⟩

/-- Two canonical `β`-codes representing the same set of natural numbers are equal [S, II.2.5]. -/
theorem IsCanonBeta.eq_of_betaMem_iff_nat {c k m n c' k' m' n' : ℕ}
    (h1 : IsCanonBeta c k m n) (h2 : IsCanonBeta c' k' m' n')
    (hiff : ∀ i : ℕ, BetaMem k m n i ↔ BetaMem k' m' n' i) : c = c' := by
  have hnot_lt : ∀ {c k m n c' k' m' n' : ℕ}, IsCanonBeta c k m n → IsCanonBeta c' k' m' n' →
      (∀ i, BetaMem k m n i ↔ BetaMem k' m' n' i) → ¬ c < c' := by
    intro c k m n c' k' m' n' h1 h2 hiff hlt
    rw [isCanonBeta_iff] at h1 h2
    have hkc : k < c + 1 := Nat.lt_succ_of_le (h1.1 ▸ left_le_pair_nat k _)
    have hmc : m < c + 1 :=
      Nat.lt_succ_of_le <| (left_le_pair_nat m n).trans (h1.1 ▸ right_le_pair_nat k _)
    have hnc : n < c + 1 :=
      Nat.lt_succ_of_le <| (right_le_pair_nat m n).trans (h1.1 ▸ right_le_pair_nat k _)
    exact h2.2 c ((lt_iff ..).mpr hlt) k (by simpa using hkc) m (by simpa using hmc) n
      (by simpa using hnc) h1.1 fun i _ => hiff i
  exact le_antisymm (not_lt.mp (hnot_lt h2 h1 fun i => (hiff i).symm))
    (not_lt.mp (hnot_lt h1 h2 hiff))

/-- Every finite set `S : Finset ℕ` has a canonical Gödel `β`-code `(k, m, n)` [S, II.2.5]. The
code `s` is unique by `IsCanonBeta.eq_of_betaMem_iff_nat`, and its triple `(k, m, n)` is unique by
`IsCanonBeta.unique_nat`. -/
theorem exists_isCanonBeta_and_betaMem_iff_mem_finset (S : Finset ℕ) :
    ∃ s k m n : ℕ, IsCanonBeta s k m n ∧ ∀ i : ℕ, BetaMem k m n i ↔ i ∈ S := by
  classical
  let P : ℕ → Prop := fun c =>
    ∃ k m n : ℕ, c = pair k (pair m n) ∧ ∀ i : ℕ, BetaMem k m n i ↔ i ∈ S
  have hP : ∃ c : ℕ, P c := by
    let k₀ := S.sup id + 1
    obtain ⟨m₀, n₀, hmn₀⟩ := exists_betaMem_iff_mem_finset S k₀ fun x hx =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
    exact ⟨pair k₀ (pair m₀ n₀), k₀, m₀, n₀, rfl, hmn₀⟩
  set s := Nat.find hP with hs_def
  obtain ⟨k, m, n, hs_eq, hbeta⟩ := Nat.find_spec hP
  have hcanon : IsCanonBeta s k m n := (isCanonBeta_iff ..).mpr
    ⟨hs_eq, fun c' hc' k' _ m' _ n' _ hc'_eq hagree =>
      Nat.find_min hP (hs_def ▸ (lt_iff c' s).mp hc') <|
        ⟨k', m', n', hc'_eq, fun i => by
          by_cases hi : i < k + k'
          · exact (hagree i (by simpa using hi)).trans (hbeta i)
          · constructor
            · intro h; have := (lt_iff ..).mp h.lt; omega
            · intro h; have := (lt_iff ..).mp ((hbeta i).mpr h).lt; omega⟩⟩
  exact ⟨s, k, m, n, hcanon, hbeta⟩

end BetaCoding

section SequenceCoding

private theorem BetaMem.right_lt_nat {k m n i j : ℕ} (h : BetaMem k m n (pair i j)) : j < k :=
  lt_of_le_of_lt (right_le_pair_nat i j) ((lt_iff ..).mp h.lt)

private theorem IsCanonBeta.betaMem_of_seqAt_nat {s k m n i j : ℕ}
    (hc : IsCanonBeta s k m n) (h : SeqAt s i j) : BetaMem k m n (pair i j) := by
  rw [seqAt_iff] at h
  obtain ⟨_, _, _, _, _, _, hc', hbm⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := hc.unique_nat hc'
  exact hbm

private theorem SeqAt.right_lt_nat {s i j : ℕ} (h : SeqAt s i j) : j < s + 1 := by
  rw [seqAt_iff] at h
  obtain ⟨k, hk, _, _, _, _, _, hbm⟩ := h
  exact hbm.right_lt_nat.trans (by simpa using hk)

/-- Every finite function `g : Fin l → ℕ` has a canonical sequence code `s` of length `l` on `ℕ`
[S, II.2.6]. This code is unique by `IsSeqCode.eq_of_seqAt_iff_nat`. -/
theorem exists_isSeqCode_of_fin (l : ℕ) (g : Fin l → ℕ) :
    ∃ s : ℕ, IsSeqCode s l ∧ ∀ i j : ℕ, SeqAt s i j ↔ ∃ hi : i < l, j = g ⟨i, hi⟩ := by
  let S : Finset ℕ := Finset.univ.image fun i : Fin l => pair i.val (g i)
  obtain ⟨s, k, m, n, hcanon, hbeta⟩ := exists_isCanonBeta_and_betaMem_iff_mem_finset S
  have hs_eq : s = pair k (pair m n) := ((isCanonBeta_iff ..).mp hcanon).1
  have hks : k < s + 1 := Nat.lt_succ_of_le (by rw [hs_eq]; exact left_le_pair_nat k _)
  have hms : m < s + 1 := Nat.lt_succ_of_le <|
    (left_le_pair_nat m n).trans (by rw [hs_eq]; exact right_le_pair_nat k _)
  have hns : n < s + 1 := Nat.lt_succ_of_le <|
    (right_le_pair_nat m n).trans (by rw [hs_eq]; exact right_le_pair_nat k _)
  have hseqAt : ∀ i j : ℕ, SeqAt s i j ↔ ∃ hi : i < l, j = g ⟨i, hi⟩ := fun i j => by
    constructor
    · intro h
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp ((hbeta _).mp (hcanon.betaMem_of_seqAt_nat h))
      obtain ⟨rfl, rfl⟩ := pair_inj_nat.mp ha.symm
      exact ⟨a.isLt, rfl⟩
    · rintro ⟨hi, rfl⟩
      exact (seqAt_iff ..).mpr ⟨k, by simpa using hks, m, by simpa using hms, n,
        by simpa using hns, hcanon,
        (hbeta _).mpr (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)⟩
  refine ⟨s, (isSeqCode_iff ..).mpr
    ⟨k, by simpa using hks, m, by simpa using hms, n, by simpa using hns, hcanon, ?_, ?_⟩, hseqAt⟩
  · intro p _ hbm
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp ((hbeta p).mp hbm)
    exact ⟨a.val, by simp, g a, by simpa using hbm.right_lt_nat, rfl⟩
  · intro i hi
    have hi' : i < l := by simpa using hi
    have hbm : BetaMem k m n (pair i (g ⟨i, hi'⟩)) :=
      (hbeta _).mpr (Finset.mem_image.mpr ⟨⟨i, hi'⟩, Finset.mem_univ _, rfl⟩)
    refine ⟨g ⟨i, hi'⟩, by simpa using hbm.right_lt_nat, hbm, fun j' _ hbm' => ?_⟩
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp ((hbeta _).mp hbm')
    obtain ⟨h1, h2⟩ := pair_inj_nat.mp ha.symm
    have hEq : a = ⟨i, hi'⟩ := Fin.ext h1.symm
    simpa [hEq] using h2

/-- Every finite binary function `u : Fin l → Fin 2` has a canonical binary sequence code `s` of
length `l` on `ℕ` [S, I.10.1]. This code is unique by `IsSeqCode.eq_of_seqAt_iff_nat`. -/
theorem exists_isBinarySeqCode_of_fin (l : ℕ) (u : Fin l → Fin 2) :
    ∃ s : ℕ, IsBinarySeqCode s l ∧
      ∀ i j : ℕ, SeqAt s i j ↔ ∃ hi : i < l, j = (u ⟨i, hi⟩).val := by
  obtain ⟨s, hs, hseqAt⟩ := exists_isSeqCode_of_fin l fun a => (u a).val
  refine ⟨s, (isBinarySeqCode_iff ..).mpr ⟨hs, fun i _ j _ hsij => ?_⟩, hseqAt⟩
  obtain ⟨hi, rfl⟩ := (hseqAt i j).mp hsij
  have := (u ⟨i, hi⟩).isLt
  simp only [zero_eq, one_eq]
  omega

/-- Any entry index `i` present in a coded sequence `s` of length `l` on `ℕ` satisfies `i < l`. -/
theorem IsSeqCode.lt_of_seqAt_nat {s l i j : ℕ} (hs : IsSeqCode s l) (h : SeqAt s i j) :
    i < l := by
  rw [isSeqCode_iff] at hs
  obtain ⟨k, _, m, _, n, _, hc, hdom, -⟩ := hs
  have hbm := hc.betaMem_of_seqAt_nat h
  obtain ⟨i', hi', _, _, hp⟩ := hdom _ hbm.lt hbm
  obtain ⟨rfl, -⟩ := pair_inj_nat.mp hp
  simpa using hi'

/-- Entries of a coded sequence `s` of length `l` on `ℕ` are unique at each index `i`. -/
theorem IsSeqCode.seqAt_unique_nat {s l i j j' : ℕ} (hs : IsSeqCode s l)
    (h1 : SeqAt s i j) (h2 : SeqAt s i j') : j = j' := by
  have hi : i < l := hs.lt_of_seqAt_nat h1
  rw [isSeqCode_iff] at hs
  obtain ⟨k, _, m, _, n, _, hc, -, hfun⟩ := hs
  have hbm₁ := hc.betaMem_of_seqAt_nat h1
  have hbm₂ := hc.betaMem_of_seqAt_nat h2
  obtain ⟨_, _, _, huniq⟩ := hfun i (by simpa using hi)
  exact (huniq j (by simpa using hbm₁.right_lt_nat) hbm₁).trans
    (huniq j' (by simpa using hbm₂.right_lt_nat) hbm₂).symm

/-- The length `l` of a coded sequence `s` on `ℕ` satisfies `l ≤ s`. -/
theorem IsSeqCode.len_le_nat {s l : ℕ} (hs : IsSeqCode s l) : l ≤ s := by
  rw [isSeqCode_iff] at hs
  obtain ⟨k, hk, _, _, _, _, _, _, hfun⟩ := hs
  rcases l with _ | l₀
  · exact Nat.zero_le s
  · obtain ⟨j, _, hbm, -⟩ := hfun l₀ (by simp)
    have hpk : pair l₀ j < k := (lt_iff ..).mp hbm.lt
    have hks : k < s + 1 := by simpa using hk
    have hl₀k : l₀ < k := lt_of_le_of_lt (left_le_pair_nat _ _) hpk
    omega

/-- A coded sequence `s` on `ℕ` has a unique length. -/
theorem IsSeqCode.len_unique_nat {s a b : ℕ} (ha : IsSeqCode s a) (hb : IsSeqCode s b) :
    a = b := by
  have hle : ∀ {x y : ℕ}, IsSeqCode s x → IsSeqCode s y → y ≤ x := fun hx hy =>
    not_lt.mp fun hlt => by
      obtain ⟨j, hj⟩ := hy.exists_seqAt (by simpa using hlt)
      exact lt_irrefl _ (hx.lt_of_seqAt_nat hj)
  exact le_antisymm (hle hb ha) (hle ha hb)

/-- Two canonical sequence codes on `ℕ` with the same entries are equal [S, II.2.6]. -/
theorem IsSeqCode.eq_of_seqAt_iff_nat {s t a b : ℕ} (hs : IsSeqCode s a) (ht : IsSeqCode t b)
    (hiff : ∀ i j : ℕ, SeqAt s i j ↔ SeqAt t i j) : s = t := by
  obtain ⟨k, hk, m, hm, n, hn, hc, hdom, -⟩ := (isSeqCode_iff ..).mp hs
  obtain ⟨k', hk', m', hm', n', hn', hc', hdom', -⟩ := (isSeqCode_iff ..).mp ht
  refine hc.eq_of_betaMem_iff_nat hc' fun p => ⟨fun hbm => ?_, fun hbm => ?_⟩
  · obtain ⟨i, -, j, -, rfl⟩ := hdom p hbm.lt hbm
    exact hc'.betaMem_of_seqAt_nat ((hiff i j).mp
      ((seqAt_iff ..).mpr ⟨k, hk, m, hm, n, hn, hc, hbm⟩))
  · obtain ⟨i, -, j, -, rfl⟩ := hdom' p hbm.lt hbm
    exact hc.betaMem_of_seqAt_nat ((hiff i j).mpr
      ((seqAt_iff ..).mpr ⟨k', hk', m', hm', n', hn', hc', hbm⟩))

/-- On `ℕ`, `s` is a prefix of `t` iff they are coded sequences of lengths `a ≤ b` agreeing on all
indices `< a` [S, II.2.6]. -/
theorem isSeqPrefix_iff_nat (s t : ℕ) :
    IsSeqPrefix s t ↔
      ∃ a b : ℕ, IsSeqCode s a ∧ IsSeqCode t b ∧ a ≤ b ∧
        ∀ i < a, ∀ j : ℕ, SeqAt s i j ↔ SeqAt t i j := by
  constructor
  · rw [isSeqPrefix_iff]
    rintro ⟨a, -, b, -, hs, ht, hab, hagree⟩
    refine ⟨a, b, hs, ht, by simpa using hab, fun i hi j => ?_⟩
    have hi' : lt i a := by simpa using hi
    exact ⟨fun h => (hagree i hi' j
        (by have := h.right_lt_nat; simp only [add_eq, one_eq, lt_iff]; omega)).mp h,
      fun h => (hagree i hi' j
        (by have := h.right_lt_nat; simp only [add_eq, one_eq, lt_iff]; omega)).mpr h⟩
  · rintro ⟨a, b, hs, ht, hab, hagree⟩
    exact (isSeqPrefix_iff ..).mpr
      ⟨a, by simpa using Nat.lt_succ_of_le hs.len_le_nat,
        b, by simpa using Nat.lt_succ_of_le ht.len_le_nat,
        hs, ht, by simpa using hab, fun i hi j _ => hagree i (by simpa using hi) j⟩

/-- On `ℕ`, a coded sequence `s` of length `a` is a prefix of a coded sequence `t` of length `b`
iff `a ≤ b` and they agree on all indices `< a` [S, II.2.6]. -/
theorem IsSeqCode.isSeqPrefix_iff_nat {s t a b : ℕ} (hs : IsSeqCode s a) (ht : IsSeqCode t b) :
    IsSeqPrefix s t ↔ a ≤ b ∧ ∀ i < a, ∀ j : ℕ, SeqAt s i j ↔ SeqAt t i j := by
  rw [L2.isSeqPrefix_iff_nat]
  constructor
  · rintro ⟨a', b', hs', ht', hab, hagree⟩
    obtain rfl := hs'.len_unique_nat hs
    obtain rfl := ht'.len_unique_nat ht
    exact ⟨hab, hagree⟩
  · exact fun ⟨hab, hagree⟩ => ⟨a, b, hs, ht, hab, hagree⟩

/-- Every entry of a coded binary sequence `s` of length `l` on `ℕ` is `0` or `1`. -/
theorem IsBinarySeqCode.eq_zero_or_one_nat {s l i j : ℕ} (hs : IsBinarySeqCode s l)
    (h : SeqAt s i j) : j = 0 ∨ j = 1 := by
  rw [isBinarySeqCode_iff] at hs
  simpa using hs.2 i (by simpa using hs.1.lt_of_seqAt_nat h) j (by simpa using h.right_lt_nat) h

/-- Every coded binary sequence `s` of length `l` on `ℕ` is realized by a function
`u : Fin l → Fin 2`. -/
theorem IsBinarySeqCode.exists_fin_two_nat {s l : ℕ} (hs : IsBinarySeqCode s l) :
    ∃ u : Fin l → Fin 2, ∀ a : Fin l, SeqAt s a.val (u a).val := by
  have hval : ∀ a : Fin l, ∃ b : Fin 2, SeqAt s a.val b.val := fun a => by
    obtain ⟨j, hj⟩ := ((isBinarySeqCode_iff ..).mp hs).1.exists_seqAt
      ((lt_iff a.val l).mpr a.isLt)
    rcases hs.eq_zero_or_one_nat hj with rfl | rfl
    · exact ⟨0, hj⟩
    · exact ⟨1, hj⟩
  exact Classical.axiomOfChoice hval

end SequenceCoding

end TauCeti.SecondOrderArithmetic.L2
