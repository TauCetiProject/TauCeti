/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Diam
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Order.Interval.Set.Union
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# The càdlàg modulus `w'`

For a function `f : ℝ≥0 → E` into a pseudo-emetric space, `δ ≥ 0` and a horizon `T`, the modulus
`TauCeti.cadlagModulus f δ T` of Ethier and Kurtz is the infimum, over the partitions
`0 = p 0 < p 1 < ⋯ < p (n - 1) < T ≤ p n` all of whose gaps `p (i + 1) - p i` exceed `δ`, of the
largest diameter of a set of values `f '' [p i, p (i + 1))`. The last interval may reach beyond
`T`; for `T = 0` no partition qualifies and the modulus is `∞`
(`TauCeti.cadlagModulus_zero_right`). Unlike the modulus of continuity, `w'` tolerates jumps that
are more than `δ` apart, which makes it the modulus of the compactness and tightness criteria for
the Skorokhod space of càdlàg paths.

* `TauCeti.cadlagModulus_le` and `TauCeti.cadlagModulus_lt_iff`: the modulus is at most the
  oscillation of every admissible partition, and it is less than `c` exactly when some admissible
  partition has oscillation less than `c`.
* `TauCeti.le_cadlagModulus_iff`: the modulus is at least `c` exactly when every admissible
  partition has oscillation at least `c`.
* `TauCeti.monotone_cadlagModulus` and `TauCeti.monotoneOn_cadlagModulus`: the modulus is
  nondecreasing in `δ`, and in `T` on `T > 0`.
* `IsCadlag.cadlagModulus_lt_top`: for a càdlàg function and `T > 0` the modulus is finite.
* `IsCadlag.tendsto_cadlagModulus`: for a càdlàg function and `T > 0`, `w'(f, δ, T) → 0` as
  `δ → 0`; this follows from Billingsley's partition lemma `IsCadlag.exists_partition_dist_lt`.
* `TauCeti.isCadlag_of_forall_cadlagModulus_zero_eq_zero` and
  `TauCeti.isCadlag_iff_forall_tendsto_cadlagModulus`: conversely, when `E` is complete, a function
  whose modulus tends to `0` (or merely vanishes at `δ = 0`) for every `T > 0` is càdlàg.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, (6.2), p. 122, and Lemma 6.2(a), p. 123.
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §12,
  Lemma 1 and (12.6), pp. 122–123.
-/

public section

open Filter Metric Set
open scoped NNReal ENNReal Topology

namespace TauCeti

variable {E : Type*}

section PseudoEMetric

variable [PseudoEMetricSpace E] {f : ℝ≥0 → E} {δ T : ℝ≥0} {c : ℝ≥0∞}

/-- The **càdlàg modulus** `w'(f, δ, T)` of Ethier and Kurtz: the infimum, over partitions
`0 = p 0 < p 1 < ⋯ < p (n - 1) < T ≤ p n` whose consecutive points are more than `δ` apart, of the
largest diameter of `f '' [p i, p (i + 1))`, `i < n`. The condition `p (n - 1) < T ≤ p n` forces
`n ≥ 1`, so for `T = 0` no partition qualifies and the modulus is `∞`. -/
noncomputable def cadlagModulus (f : ℝ≥0 → E) (δ T : ℝ≥0) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (p : ℕ → ℝ≥0) (_ : p 0 = 0) (_ : ∀ i < n, p i + δ < p (i + 1))
    (_ : p (n - 1) < T) (_ : T ≤ p n), ⨆ i < n, ediam (f '' Ico (p i) (p (i + 1)))

/-- The modulus is at most the largest oscillation over the intervals of any admissible
partition. -/
theorem cadlagModulus_le {n : ℕ} {p : ℕ → ℝ≥0} (hp0 : p 0 = 0)
    (hgap : ∀ i < n, p i + δ < p (i + 1)) (hlt : p (n - 1) < T) (hle : T ≤ p n) :
    cadlagModulus f δ T ≤ ⨆ i < n, ediam (f '' Ico (p i) (p (i + 1))) :=
  iInf_le_of_le n <| iInf_le_of_le p <| iInf_le_of_le hp0 <| iInf_le_of_le hgap <|
    iInf_le_of_le hlt <| iInf_le _ hle

/-- The modulus is less than `c` iff some admissible partition has all its oscillations
`ediam (f '' [p i, p (i + 1)))` less than `c`. -/
theorem cadlagModulus_lt_iff :
    cadlagModulus f δ T < c ↔ ∃ (n : ℕ) (p : ℕ → ℝ≥0), p 0 = 0 ∧
      (∀ i < n, p i + δ < p (i + 1)) ∧ p (n - 1) < T ∧ T ≤ p n ∧
      ⨆ i < n, ediam (f '' Ico (p i) (p (i + 1))) < c := by
  simp only [cadlagModulus, iInf_lt_iff, exists_prop]

/-- The modulus is at least `c` iff every admissible partition has largest oscillation
`ediam (f '' [p i, p (i + 1)))` at least `c`. -/
theorem le_cadlagModulus_iff :
    c ≤ cadlagModulus f δ T ↔ ∀ (n : ℕ) (p : ℕ → ℝ≥0), p 0 = 0 →
      (∀ i < n, p i + δ < p (i + 1)) → p (n - 1) < T → T ≤ p n →
      c ≤ ⨆ i < n, ediam (f '' Ico (p i) (p (i + 1))) := by
  simp only [cadlagModulus, le_iInf_iff]

/-- The modulus is at least `c` if every admissible partition has largest oscillation at
least `c`. -/
theorem le_cadlagModulus
    (h : ∀ (n : ℕ) (p : ℕ → ℝ≥0), p 0 = 0 → (∀ i < n, p i + δ < p (i + 1)) → p (n - 1) < T →
      T ≤ p n → c ≤ ⨆ i < n, ediam (f '' Ico (p i) (p (i + 1)))) :
    c ≤ cadlagModulus f δ T :=
  le_cadlagModulus_iff.2 h

/-- At the horizon `T = 0` no partition is admissible, so the modulus is `∞`. -/
@[simp] theorem cadlagModulus_zero_right (f : ℝ≥0 → E) (δ : ℝ≥0) : cadlagModulus f δ 0 = ∞ :=
  top_le_iff.1 <| le_cadlagModulus fun _ _ _ _ hlt _ ↦ (not_lt_zero hlt).elim

/-- The modulus is nondecreasing in `δ`: a larger `δ` admits fewer partitions. -/
theorem monotone_cadlagModulus (f : ℝ≥0 → E) (T : ℝ≥0) :
    Monotone fun δ ↦ cadlagModulus f δ T := fun _ _ hδ ↦
  le_cadlagModulus fun _ _ hp0 hgap hlt hle ↦ cadlagModulus_le hp0
    (fun i hi ↦ (add_le_add_right hδ _).trans_lt (hgap i hi)) hlt hle

/-- The modulus is nondecreasing in the horizon `T` on `T > 0`. -/
theorem monotoneOn_cadlagModulus (f : ℝ≥0 → E) (δ : ℝ≥0) :
    MonotoneOn (cadlagModulus f δ) (Ioi 0) := by
  intro T hT T' _ hTT'
  refine le_cadlagModulus fun n p hp0 hgap _ hle ↦ ?_
  -- An admissible partition for `T'` stops at the point `p (k + 1)` with `p k < T ≤ p (k + 1)`
  -- to give one for `T`.
  obtain ⟨k, hkn, hk, hk'⟩ := mem_iUnion₂.1 <|
    Ioc_subset_biUnion_Ioc n p ⟨hp0 ▸ mem_Ioi.1 hT, hTT'.trans hle⟩
  rw [Finset.mem_range] at hkn
  refine (cadlagModulus_le hp0 (fun j hj ↦ hgap j (by omega))
    (by rwa [Nat.add_sub_cancel]) hk').trans ?_
  exact biSup_mono fun j hj ↦ by omega

/-- On a partition whose oscillations are all less than `c`, two values on the same interval are
less than `c` apart. -/
private theorem edist_lt_of_iSup_ediam_lt {n : ℕ} {p : ℕ → ℝ≥0}
    (h : ⨆ i < n, ediam (f '' Ico (p i) (p (i + 1))) < c) {i : ℕ} (hi : i < n) {s r : ℝ≥0}
    (hs : s ∈ Ico (p i) (p (i + 1))) (hr : r ∈ Ico (p i) (p (i + 1))) :
    edist (f s) (f r) < c :=
  (edist_le_ediam_of_mem (mem_image_of_mem f hs) (mem_image_of_mem f hr)).trans_lt <|
    (le_iSup₂_of_le (f := fun j (_ : j < n) ↦ ediam (f '' Ico (p j) (p (j + 1)))) i hi
      le_rfl).trans_lt h

/-- **A function with vanishing modulus is càdlàg.** If `E` is complete and the modulus
`w'(f, 0, T)` vanishes for every `T > 0`, then `f` is càdlàg. Since the modulus is nondecreasing
in `δ`, this applies whenever `w'(f, δ, T) → 0` as `δ ↓ 0`. -/
theorem isCadlag_of_forall_cadlagModulus_zero_eq_zero [CompleteSpace E]
    (h : ∀ T, 0 < T → cadlagModulus f 0 T = 0) : IsCadlag f := by
  have hfine {T : ℝ≥0} (hT : 0 < T) {ε : ℝ≥0∞} (hε : 0 < ε) := cadlagModulus_lt_iff.1
    ((h T hT).trans_lt hε)
  classical
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · -- The interval `[p k, p (k + 1))` containing `t` is a right neighbourhood of `t`.
    refine EMetric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨n, p, hp0, -, -, hle, hosc⟩ := hfine (T := t + 1) (by positivity) hε
    obtain ⟨k, hkn, hk, hk'⟩ := mem_iUnion₂.1 <|
      Ico_subset_biUnion_Ico n p ⟨hp0 ▸ zero_le, (lt_add_one t).trans_le hle⟩
    have hIco : Ico t (p (k + 1)) ⊆ Ico (p k) (p (k + 1)) := Ico_subset_Ico_left hk
    filter_upwards [Ioo_mem_nhdsGT hk'] with s hs
    exact edist_lt_of_iSup_ediam_lt hosc (Finset.mem_range.1 hkn) (hIco ⟨hs.1.le, hs.2⟩)
      (hIco ⟨le_rfl, hk'⟩)
  · rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨f 0, by simp⟩
    -- The values on the last interval `[p (n - 1), p n) ⊇ (p (n - 1), t)` form a Cauchy filter.
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    refine cauchy_map_iff_exists_tendsto.1 (EMetric.cauchy_iff.2 ⟨(map_neBot).ne, fun ε hε ↦ ?_⟩)
    obtain ⟨n, p, hp0, -, hlt, hle, hosc⟩ := hfine ht hε
    -- `n = 0` would give `t ≤ p 0 = 0`.
    have hn : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by
      subst hn
      exact ht.not_ge (hle.trans_eq hp0)
    refine ⟨f '' Ioo (p (n - 1)) t, image_mem_map (Ioo_mem_nhdsLT hlt), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨r, hr, rfl⟩
    have hIoo : Ioo (p (n - 1)) t ⊆ Ico (p (n - 1)) (p (n - 1 + 1)) := by
      rw [Nat.sub_add_cancel hn]
      exact fun u hu ↦ ⟨hu.1.le, hu.2.trans_le hle⟩
    exact edist_lt_of_iSup_ediam_lt hosc (by omega) (hIoo hs) (hIoo hr)

end PseudoEMetric

section PseudoMetric

variable [PseudoMetricSpace E] {f : ℝ≥0 → E} {T : ℝ≥0}

/-- For a càdlàg function and `T > 0` the modulus is finite. -/
theorem _root_.IsCadlag.cadlagModulus_lt_top (hf : IsCadlag f) (δ : ℝ≥0) (hT : 0 < T) :
    cadlagModulus f δ T < ∞ := by
  -- The one-interval partition `0 < T + δ + 1` is admissible.
  set L := T + δ + 1
  have hbdd := isBounded_image_of_isCadlag_of_isCompact hf (isCompact_Icc (a := 0) (b := L))
  refine (cadlagModulus_le (n := 1) (p := fun k ↦ k * L) (by simp) (fun i hi ↦ ?_)
    (by simpa using hT) (by simp [L, add_assoc])).trans_lt ?_
  · obtain rfl : i = 0 := by omega
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, L]
    exact (lt_add_one δ).trans_le (by simp [add_assoc])
  · refine lt_of_le_of_lt (iSup₂_le fun i hi ↦ ?_) (isBounded_iff_ediam_ne_top.1 hbdd).lt_top
    obtain rfl : i = 0 := by omega
    exact ediam_mono (image_mono fun u hu ↦ ⟨zero_le, by simpa using hu.2.le⟩)

/-- **The modulus of a càdlàg function tends to `0`.** For every horizon `T > 0`,
`w'(f, δ, T) → 0` as `δ → 0`. -/
theorem _root_.IsCadlag.tendsto_cadlagModulus (hf : IsCadlag f) (hT : 0 < T) :
    Tendsto (fun δ ↦ cadlagModulus f δ T) (𝓝 0) (𝓝 0) := by
  -- The partition of Billingsley's lemma with oscillation less than `r ≤ ε` is admissible for
  -- every `δ` below its smallest gap.
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  obtain ⟨v, p, hp0, hpT, hmono, hosc⟩ := hf.exists_partition_dist_lt hr T
  -- Index the partition by `ℕ`, constant after `v`.
  set q : ℕ → ℝ≥0 := fun k ↦ p ⟨min k v, by omega⟩
  have hq {k : ℕ} (hk : k ≤ v) : q k = p ⟨k, by omega⟩ := by simp [q, min_eq_left hk]
  have hv : 0 < v := Nat.pos_of_ne_zero fun hv ↦ by
    subst hv
    rw [Fin.last_zero, hp0, bot_eq_zero] at hpT
    exact hT.ne' hpT.symm
  have hgap : ∀ i < v, q i < q (i + 1) := fun i hi ↦ by
    rw [hq hi.le, hq hi]
    exact hmono (Fin.mk_lt_mk.2 i.lt_succ_self)
  filter_upwards [(eventually_all_finset (Finset.range v)).2 fun i hi ↦
    (tendsto_const_nhds.add tendsto_id).eventually
      (eventually_lt_nhds (by simpa using hgap i (Finset.mem_range.1 hi)))] with δ hδ
  refine (cadlagModulus_le (p := q) (n := v) (by simpa [hq] using hp0)
    (fun i hi ↦ hδ i (Finset.mem_range.2 hi)) ?_ ?_).trans (iSup₂_le fun i hi ↦ ?_)
  · rw [hq (by omega), ← hpT]
    exact hmono (Fin.mk_lt_mk.2 (by omega))
  · rw [hq le_rfl, ← hpT]
    exact (congrArg p (Fin.ext (Fin.val_last v).symm)).le
  · refine ediam_image_le_iff.2 fun s hs r' hr' ↦ ?_
    rw [hq hi.le, hq hi] at hs hr'
    have hosci := hosc ⟨i, hi⟩
    rw [Fin.castSucc_mk, Fin.succ_mk] at hosci
    rw [edist_dist]
    exact (ENNReal.ofReal_le_ofReal (hosci s hs r' hr').le).trans hrε.le

/-- **Càdlàg functions are characterised by their modulus.** For complete `E`, a function
`f : ℝ≥0 → E` is càdlàg iff `w'(f, δ, T) → 0` as `δ ↓ 0` for every `T > 0`. -/
theorem isCadlag_iff_forall_tendsto_cadlagModulus [CompleteSpace E] :
    IsCadlag f ↔ ∀ T, 0 < T → Tendsto (fun δ ↦ cadlagModulus f δ T) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun hf T hT ↦ (hf.tendsto_cadlagModulus hT).mono_left nhdsWithin_le_nhds,
    fun h ↦ isCadlag_of_forall_cadlagModulus_zero_eq_zero fun T hT ↦ ?_⟩
  exact nonpos_iff_eq_zero.1 <| ge_of_tendsto (h T hT) <|
    Eventually.of_forall fun δ ↦ monotone_cadlagModulus f T zero_le

end PseudoMetric

end TauCeti
