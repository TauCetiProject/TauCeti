/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Data.Finset.Max

/-!
# Successive halving on loss sequences

An arm is a sequence of losses: `loss i t` is the loss of arm `i : Fin n` after `t` units of
resource, and it approaches a limit `ν i`; smaller is better. Successive halving, the inner loop
of Hyperband, runs `L = ⌈log₂ n⌉` rounds. Round `j` compares the losses of the remaining set
`S j` of arms at `r_j = ⌊B / (|S j| L)⌋` and keeps `⌈|S j| / 2⌉` arms whose losses are at most
those of every discarded arm, ties broken in any way. This file proves the deterministic
guarantee of Li, Jamieson, DeSalvo, Rostamizadeh and Talwalkar: once the budget `B` is large
enough in terms of how fast the losses approach their limits, every arm of the last set has a
limit at most `ε / 2` above that of arm `0`.

The rate of convergence is an antitone envelope `γ : ℕ → ℝ` tending to `0` with
`|loss i t - ν i| ≤ γ t`. Its strict inverse `envelopeInv γ y` is the first index `t` with
`γ t < y`. The threshold on the budget is
`2 L · max_{1 ≤ i < n} (i + 1)(1 + envelopeInv γ (max (ε / 4) ((ν i - ν 0) / 2)))`;
when the arms are listed in increasing order of limit, arm `0` is a best arm and `i + 1` is the
rank of arm `i`, but no order of the arms is assumed.

The inverse is strict, and each round keeps `⌈m / 2⌉` of `m` arms. With the non-strict inverse
`min {t | γ t ≤ y}` of the source, arm `0` may tie with a worse arm at the comparison and the
guarantee fails for some tie-breaking; keeping `⌊m / 2⌋` arms for `⌈log₂ n⌉` rounds empties the
set when `n` is not a power of `2`. With `⌈m / 2⌉`, exactly one arm is left
(`IsSuccessiveHalving.card_eq_one`).

## Main definitions

* `TauCeti.envelopeInv γ y`: the first index `t` with `γ t < y`, and `0` if there is none.
* `TauCeti.IsSuccessiveHalving loss B S`: the sets `S j` are those of successive halving with
  budget `B` on the loss sequences `loss`.

## Main results

* `TauCeti.envelopeInv_spec`, `TauCeti.le_of_lt_envelopeInv`,
  `TauCeti.envelopeInv_eq_zero_of_forall_le`: `envelopeInv γ y` is the first index `t` with
  `γ t < y`, and `0` if there is none.
* `TauCeti.envelopeInv_le_iff`: for an antitone `γ` that drops below `y`,
  `envelopeInv γ y ≤ t ↔ γ t < y`.
* `TauCeti.exists_isSuccessiveHalving`: for every budget, sets of successive halving exist.
* `TauCeti.IsSuccessiveHalving.card_eq_one`: the last set has exactly one arm.
* `TauCeti.limit_sub_le_of_isSuccessiveHalving`: if the budget exceeds the threshold, every arm
  `i` of the last set has `ν i - ν 0 ≤ ε / 2`.

## References

* L. Li, K. Jamieson, G. DeSalvo, A. Rostamizadeh and A. Talwalkar, *Hyperband: a novel
  bandit-based approach to hyperparameter optimization*, J. Mach. Learn. Res. **18** (2018),
  no. 185, Theorem 1 and Appendix B.1.
* K. Jamieson and A. Talwalkar, *Non-stochastic best arm identification and hyperparameter
  optimization*, Proc. AISTATS 2016, PMLR **51**, Theorem 1.
-/

public section

namespace TauCeti

open Filter Finset Topology

/-- The strict inverse of an envelope `γ : ℕ → ℝ` at `y`: the first index `t` with `γ t < y`,
and `0` if there is none. -/
noncomputable def envelopeInv (γ : ℕ → ℝ) (y : ℝ) : ℕ := sInf {t | γ t < y}

theorem envelopeInv_le_of_lt {γ : ℕ → ℝ} {y : ℝ} {t : ℕ} (h : γ t < y) : envelopeInv γ y ≤ t :=
  Nat.sInf_le h

/-- If the envelope drops below `y`, it is below `y` at `envelopeInv γ y`. -/
theorem envelopeInv_spec {γ : ℕ → ℝ} {y : ℝ} (hy : ∃ s, γ s < y) : γ (envelopeInv γ y) < y :=
  Nat.sInf_mem (s := {t | γ t < y}) hy

/-- Before `envelopeInv γ y`, the envelope is at least `y`. -/
theorem le_of_lt_envelopeInv {γ : ℕ → ℝ} {y : ℝ} {t : ℕ} (h : t < envelopeInv γ y) : y ≤ γ t :=
  not_lt.1 (Nat.notMem_of_lt_sInf h)

/-- If the envelope never drops below `y`, then `envelopeInv γ y = 0`. -/
theorem envelopeInv_eq_zero_of_forall_le {γ : ℕ → ℝ} {y : ℝ} (h : ∀ t, y ≤ γ t) :
    envelopeInv γ y = 0 :=
  Nat.sInf_eq_zero.2 <| .inr <| Set.eq_empty_of_forall_notMem fun t ht ↦ (h t).not_gt ht

/-- For an antitone envelope that drops below `y`, the indices from `envelopeInv γ y` on are
exactly those at which it is below `y`. -/
theorem envelopeInv_le_iff {γ : ℕ → ℝ} (hγ : Antitone γ) {y : ℝ} (hy : ∃ s, γ s < y) {t : ℕ} :
    envelopeInv γ y ≤ t ↔ γ t < y :=
  ⟨fun h ↦ (hγ h).trans_lt (envelopeInv_spec hy), envelopeInv_le_of_lt⟩

/-- Successive halving with budget `B` on `n` arms with loss sequences `loss i`: there are
`L = ⌈log₂ n⌉` rounds; the sets start with all arms; round `j` compares the losses `loss i r` at
`r = B / (|S j| L)` and keeps `⌈|S j| / 2⌉` arms whose losses are at most those of every
discarded arm, ties broken in any way. -/
structure IsSuccessiveHalving {n : ℕ} (loss : Fin n → ℕ → ℝ) (B : ℕ) (S : ℕ → Finset (Fin n)) :
    Prop where
  first_eq : S 0 = univ
  subset : ∀ j < Nat.clog 2 n, S (j + 1) ⊆ S j
  card_succ : ∀ j < Nat.clog 2 n, #(S (j + 1)) = (#(S j) + 1) / 2
  bottom : ∀ j < Nat.clog 2 n, ∀ a ∈ S (j + 1), ∀ b ∈ S j \ S (j + 1),
    loss a (B / (#(S j) * Nat.clog 2 n)) ≤ loss b (B / (#(S j) * Nat.clog 2 n))

/-- For any loss sequences and any budget, the sets of successive halving exist: in each round,
keep `⌈m / 2⌉` arms of smallest loss. -/
theorem exists_isSuccessiveHalving {n : ℕ} (loss : Fin n → ℕ → ℝ) (B : ℕ) :
    ∃ S, IsSuccessiveHalving loss B S := by
  choose next hsub hcard hle using fun s : Finset (Fin n) ↦
    s.exists_subset_card_eq_forall_le (fun a ↦ loss a (B / (#s * Nat.clog 2 n)))
      (n := (#s + 1) / 2) (by omega)
  refine ⟨fun j ↦ next^[j] univ, rfl, fun j _ ↦ ?_, fun j _ ↦ ?_, fun j _ a ha b hb ↦ ?_⟩
  · rw [Function.iterate_succ_apply']
    exact hsub _
  · rw [Function.iterate_succ_apply']
    exact hcard _
  · rw [Function.iterate_succ_apply'] at ha hb
    exact hle _ a ha b (Finset.mem_sdiff.1 hb).1 (Finset.mem_sdiff.1 hb).2

namespace IsSuccessiveHalving

variable {n : ℕ} {loss : Fin n → ℕ → ℝ} {B : ℕ} {S : ℕ → Finset (Fin n)}

/-- The sets of successive halving decrease up to the last round. -/
theorem subset_of_le (hS : IsSuccessiveHalving loss B S) {j l : ℕ} (hjl : j ≤ l)
    (hl : l ≤ Nat.clog 2 n) : S l ⊆ S j := by
  induction l, hjl using Nat.le_induction with
  | base => exact subset_rfl
  | succ l _ ih => exact (hS.subset l (by omega)).trans (ih (by omega))

/-- The last set of successive halving on a nonempty set of arms has exactly one arm. -/
theorem card_eq_one [NeZero n] (hS : IsSuccessiveHalving loss B S) :
    #(S (Nat.clog 2 n)) = 1 := by
  -- Invariant: `S j` is nonempty and `(#(S j) - 1) * 2 ^ j < n`.
  have key : ∀ j ≤ Nat.clog 2 n, 0 < #(S j) ∧ (#(S j) - 1) * 2 ^ j < n := by
    intro j hj
    induction j with
    | zero =>
      have := NeZero.pos n
      simp only [hS.first_eq, card_univ, Fintype.card_fin, pow_zero, mul_one]
      omega
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [hS.card_succ j (by omega), pow_succ]
      refine ⟨by omega, ?_⟩
      calc ((#(S j) + 1) / 2 - 1) * (2 ^ j * 2) = ((#(S j) - 1) / 2 * 2) * 2 ^ j := by
            rw [show (#(S j) + 1) / 2 - 1 = (#(S j) - 1) / 2 by omega]; ring
        _ ≤ (#(S j) - 1) * 2 ^ j := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ < n := h2
  obtain ⟨h1, h2⟩ := key _ le_rfl
  have h3 := Nat.le_pow_clog one_lt_two n
  have h4 : #(S (Nat.clog 2 n)) - 1 < 1 := by
    by_contra h
    exact (Nat.le_mul_of_pos_left _ (by omega)).not_gt (h2.trans_le h3)
  omega

end IsSuccessiveHalving

/-- If `γ` bounds the distance of each loss sequence to its limit and `t` is at least the inverse
of `γ` at `y`, an arm whose limit exceeds that of arm `k` by at least `2 y` has a strictly larger
loss than arm `k` at `t`. -/
private theorem loss_lt_loss_of_envelopeInv_le {ι : Type*} {loss : ι → ℕ → ℝ} {ν : ι → ℝ}
    {γ : ℕ → ℝ} (hγ : Antitone γ) (hdev : ∀ i t, |loss i t - ν i| ≤ γ t) {y : ℝ}
    (hy : ∃ s, γ s < y) {i k : ι} (hik : 2 * y ≤ ν i - ν k) {t : ℕ}
    (ht : envelopeInv γ y ≤ t) : loss k t < loss i t := by
  have hγt := (envelopeInv_le_iff hγ hy).1 ht
  have hi := neg_abs_le (loss i t - ν i) |>.trans' (neg_le_neg (hdev i t))
  have hk := le_abs_self (loss k t - ν k) |>.trans (hdev k t)
  linarith

/-- In a round with `m` arms, the comparison index `B / (m L)` is at least `f i` for every arm
`i ≠ 0` with `m ≤ 2 (i + 1)`, once the budget `B` exceeds `2 L · max_{i ≠ 0} (i + 1)(1 + f i)`. -/
private theorem le_div_of_two_mul_sup_lt {n m L B : ℕ} {f : Fin n → ℕ} [NeZero n]
    (hB : 2 * L * (univ.erase 0).sup (fun i : Fin n ↦ ((i : ℕ) + 1) * (1 + f i)) < B)
    (hm : 0 < m) (hL : 0 < L) {i : Fin n} (hi : i ≠ 0) (hmi : m ≤ 2 * ((i : ℕ) + 1)) :
    f i ≤ B / (m * L) := by
  have h1 := le_sup (f := fun i : Fin n ↦ ((i : ℕ) + 1) * (1 + f i)) (mem_erase.2 ⟨hi, mem_univ _⟩)
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos hm hL)]
  have h2 : m * L * (1 + f i) ≤ 2 * L * (((i : ℕ) + 1) * (1 + f i)) := by
    rw [show 2 * L * (((i : ℕ) + 1) * (1 + f i)) = (2 * ((i : ℕ) + 1)) * L * (1 + f i) by ring]
    gcongr
  nlinarith [Nat.mul_le_mul_left (2 * L) h1]

/-- One round of successive halving above the threshold: if arm `0` is discarded in round `j`,
every arm kept in that round has a limit less than `ε / 2` above that of arm `0`. -/
private theorem limit_sub_lt_of_mem_succ {n : ℕ} {loss : Fin n → ℕ → ℝ} {ν : Fin n → ℝ}
    {γ : ℕ → ℝ} [NeZero n] (hγ : Antitone γ) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hdev : ∀ i t, |loss i t - ν i| ≤ γ t) {ε : ℝ} (hε : 0 < ε) {B : ℕ}
    (hB : 2 * Nat.clog 2 n * (univ.erase 0).sup (fun i : Fin n ↦
      ((i : ℕ) + 1) * (1 + envelopeInv γ (max (ε / 4) ((ν i - ν 0) / 2)))) < B)
    {S : ℕ → Finset (Fin n)} (hS : IsSuccessiveHalving loss B S) {j : ℕ}
    (hj : j < Nat.clog 2 n) (h0 : 0 ∈ S j) (h0' : 0 ∉ S (j + 1)) {a : Fin n}
    (ha : a ∈ S (j + 1)) : ν a - ν 0 < ε / 2 := by
  set L := Nat.clog 2 n
  set m := #(S j)
  set r := B / (m * L)
  set τ : Fin n → ℕ := fun i ↦ envelopeInv γ (max (ε / 4) ((ν i - ν 0) / 2))
  have hm : 0 < m := card_pos.2 ⟨0, h0⟩
  -- Every survivor has a loss at most that of arm `0` at `r`.
  have hsurv : ∀ b ∈ S (j + 1), loss b r ≤ loss 0 r :=
    fun b hb ↦ hS.bottom j hj b hb 0 (mem_sdiff.2 ⟨h0, h0'⟩)
  -- A late arm `i`, one with `m ≤ 2 (i + 1)`, is compared after its inverse `τ i`.
  have hlate : ∀ i : Fin n, i ≠ 0 → m ≤ 2 * ((i : ℕ) + 1) → τ i ≤ r :=
    fun i hi hmi ↦ le_div_of_two_mul_sup_lt hB hm (by omega) hi hmi
  -- Past the inverse of a late arm `i`, every arm `b` with `2 max (ε / 4) (Δ i / 2) ≤ Δ b` is
  -- strictly worse than arm `0`, so it is not a survivor.
  have hworse : ∀ i b : Fin n, i ≠ 0 → m ≤ 2 * ((i : ℕ) + 1) →
      2 * max (ε / 4) ((ν i - ν 0) / 2) ≤ ν b - ν 0 → b ∉ S (j + 1) := fun i b hi hmi hb hbS ↦
    (hsurv b hbS).not_gt <| loss_lt_loss_of_envelopeInv_le hγ hdev
      ((hγ0.eventually (gt_mem_nhds (by positivity))).exists) hb (hlate i hi hmi)
  by_cases hcase : ∃ i : Fin n, i ≠ 0 ∧ m ≤ 2 * ((i : ℕ) + 1) ∧ ν i - ν 0 < ε / 2
  · -- Some late arm is within `ε / 2`: then every arm at least `ε / 2` above arm `0` is out.
    obtain ⟨i, hi, hmi, hνi⟩ := hcase
    by_contra hcon
    refine hworse i a hi hmi ?_ ha
    rw [max_eq_left (by linarith)]
    linarith
  · -- Every late arm is at least `ε / 2` above arm `0`, so no late arm survives, and the
    -- survivors lie among the fewer than `⌈m / 2⌉` arms `i ≥ 1` with `2 (i + 1) < m`.
    push Not at hcase
    exfalso
    have hsmall : ∀ b ∈ S (j + 1), (b : ℕ) ≠ 0 ∧ 2 * ((b : ℕ) + 1) < m := by
      intro b hb
      have hb0 : b ≠ 0 := fun h ↦ h0' (h ▸ hb)
      refine ⟨Fin.val_ne_iff.2 hb0, lt_of_not_ge fun hbm ↦ hworse b b hb0 hbm ?_ hb⟩
      have := hcase b hb0 hbm
      rw [max_eq_right (by linarith)]
      linarith
    have hsub : (S (j + 1)).map Fin.valEmbedding ⊆ Ico 1 ((m + 1) / 2) := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_map.1 hx
      have := hsmall b hb
      simp only [Fin.valEmbedding_apply, mem_Ico]
      omega
    have := card_le_card hsub
    rw [card_map, Nat.card_Ico, hS.card_succ j hj] at this
    omega

/-- **The guarantee of successive halving** for loss sequences that converge to limits `ν` at
the rate of an antitone envelope `γ` tending to `0`: if the budget `B` exceeds
`2 L · max_{1 ≤ i < n} (i + 1)(1 + envelopeInv γ (max (ε / 4) ((ν i - ν 0) / 2)))`, where
`L = ⌈log₂ n⌉`, then every arm of the last set has a limit at most `ε / 2` above that of arm `0`.
No order of the arms is assumed; listed in increasing order of limit, arm `0` is a best arm. -/
theorem limit_sub_le_of_isSuccessiveHalving {n : ℕ} [NeZero n] {loss : Fin n → ℕ → ℝ}
    {ν : Fin n → ℝ} {γ : ℕ → ℝ} (hγ : Antitone γ)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hdev : ∀ i t, |loss i t - ν i| ≤ γ t) {ε : ℝ} (hε : 0 < ε)
    {B : ℕ} (hB : 2 * Nat.clog 2 n * (univ.erase 0).sup (fun i : Fin n ↦
      ((i : ℕ) + 1) * (1 + envelopeInv γ (max (ε / 4) ((ν i - ν 0) / 2)))) < B)
    {S : ℕ → Finset (Fin n)} (hS : IsSuccessiveHalving loss B S) {i : Fin n}
    (hi : i ∈ S (Nat.clog 2 n)) :
    ν i - ν 0 ≤ ε / 2 := by
  by_cases h : ∃ k, 0 ∉ S k ∧ k ≤ Nat.clog 2 n
  · -- Arm `0` is discarded in some round `j`, the first one: apply the one-round bound there.
    have hfind := Nat.find_spec h
    obtain ⟨j, hj⟩ : ∃ j, Nat.find h = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h' ↦
      hfind.1 (by rw [h', hS.first_eq]; exact mem_univ _)
    rw [hj] at hfind
    have h0 : 0 ∈ S j := by
      by_contra h0
      exact Nat.find_min h (by omega : j < Nat.find h) ⟨h0, by omega⟩
    exact (limit_sub_lt_of_mem_succ hγ hγ0 hdev hε hB hS (by omega) h0 hfind.1
      (hS.subset_of_le hfind.2 le_rfl hi)).le
  · -- Arm `0` is never discarded, so the last set is `{0}`.
    push Not at h
    have h0 : 0 ∈ S (Nat.clog 2 n) := by
      by_contra h0
      exact lt_irrefl _ (h _ h0)
    obtain rfl : i = 0 := card_le_one.1 hS.card_eq_one.le i hi 0 h0
    simp only [sub_self]
    positivity

end TauCeti
