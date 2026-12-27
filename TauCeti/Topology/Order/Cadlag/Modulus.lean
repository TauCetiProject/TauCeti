/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Diam
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Topology.Order.Cadlag.OscillationExit
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Order.Interval.Set.Union
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import TauCeti.Algebra.Order.Monoid.GapCount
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
* `TauCeti.cadlagModulus_le_of_forall_lt`: the same bound from a sequence of times that reaches `T`.
* `TauCeti.cadlagModulus_le_ediam_image_Ico` and `TauCeti.cadlagModulus_le_ediam_range`: for
  `T > 0` the modulus is at most the diameter of the set of values on `[0, L)`, if `T ≤ L` and
  `δ < L`, and at most the diameter of the range. In particular, it vanishes for constant functions
  (`TauCeti.cadlagModulus_const`).
* `Isometry.cadlagModulus_comp`: composing with an isometry does not change the modulus.
* `TauCeti.le_cadlagModulus_iff`: the modulus is at least `c` exactly when every admissible
  partition has oscillation at least `c`.
* `TauCeti.le_cadlagModulus_of_le_edist`: two jumps at most `δ` apart, the first possibly at time
  `0`, bound the modulus from below.
* `TauCeti.exists_forall_mem_Ico_edist_lt_of_cadlagModulus_lt`: if the modulus is less than `c`,
  then every time before `T` lies in an interval `[u, v)` longer than `δ` on which the values are
  within `c` of the value at that time.
* `TauCeti.le_cadlagModulus_of_le_edist_of_le_edist`: a move between two times followed by another
  one, all within time `δ`, bounds the modulus from below. In particular,
  `TauCeti.min_edist_add_edist_sub_le_cadlagModulus` bounds the smaller of a backward and a forward
  move within time `δ` by `w'(f, 2 δ, T)`.
* `TauCeti.exists_forall_mem_Icc_edist_lt_of_cadlagModulus_lt`: if the modulus is less than `c`,
  then every time before `T` follows or lies in an interval of length `δ` on which the values are
  within `c` of the value at that time.
* `TauCeti.ediam_image_Iio_le_of_cadlagModulus_lt`: if the modulus is less than `c` and the jumps
  before `T` are at most `J`, then the values before `T` form a set of diameter at most
  `(T / δ + 1) * (c + J)`.
* `TauCeti.monotone_cadlagModulus` and `TauCeti.monotoneOn_cadlagModulus`: the modulus is
  nondecreasing in `δ`, and in `T` on `T > 0`.
* `TauCeti.tendsto_cadlagModulus_nhdsLT`: the modulus is left-continuous in `T` at every horizon
  where the function has a left limit.
* `IsCadlag.cadlagModulus_lt_top`: for a càdlàg function into a pseudometric space and `T > 0` the
  modulus is finite.
* `IsCadlag.tendsto_cadlagModulus`: for a càdlàg function and `T > 0`, `w'(f, δ, T) → 0` as
  `δ → 0`; this follows from Billingsley's partition lemma `IsCadlag.exists_partition_edist_lt`.
  In particular `w'(f, 0, T) = 0`, so the gap condition is what lets the modulus detect jumps
  (`IsCadlag.cadlagModulus_zero_eq_zero`).
* `IsCadlag.cadlagModulus_le_of_oscillationExit`: if the `r`-oscillation exit times of a càdlàg
  function before `T > 0` are each followed by a gap longer than `δ`, then `w'(f, δ, T) ≤ 2 r`. This
  holds for an arbitrary function with an exit time that is at least `T`
  (`TauCeti.cadlagModulus_le_of_le_oscillationExit`).
* `IsCadlag.exists_pos_forall_dist_lt`: for a càdlàg function, `ε > 0` and a horizon `T`, the
  increment over any short enough interval `(a, b]` before `T` whose jumps are all at most `ε` is
  less than `3 ε`.
* `TauCeti.cadlagModulus_le_of_forall_exists_ediam_image_Ico_le`: if each time before `T > 0` lies
  in an interval `[u, v)` longer than `η` on which the function has oscillation at most `c`, then
  `w'(f, δ, T) ≤ 2 c` for `2 δ < η`. This holds for an arbitrary function.
* `IsCadlag.cadlagModulus_le_of_oscillationExit_or_dist_lt`: the same bound holds if each exit time
  is followed by a long gap or preceded by a long interval on which the function hardly moves.
* `TauCeti.isCadlag_of_forall_cadlagModulus_zero_eq_zero` and
  `TauCeti.isCadlag_iff_forall_tendsto_cadlagModulus`: conversely, when `E` is complete, a function
  whose modulus tends to `0` (or merely vanishes at `δ = 0`) for every `T > 0` is càdlàg. Together
  with `IsCadlag.cadlagModulus_zero_eq_zero` this gives
  `TauCeti.isCadlag_iff_forall_cadlagModulus_zero_eq_zero`.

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

/-- **A sequence of times bounds the modulus.** Let `p` be a sequence of times that starts at `0`
and reaches `T > 0`. If every `p i < T` is followed by a gap longer than `δ`, on which the values of
`f` have diameter at most `c`, then `w'(f, δ, T) ≤ c`. -/
theorem cadlagModulus_le_of_forall_lt (hT : 0 < T) {p : ℕ → ℝ≥0} (hp0 : p 0 = 0)
    (hpT : ∃ v, T ≤ p v) (hgap : ∀ i, p i < T → p i + δ < p (i + 1))
    (hosc : ∀ i, p i < T → ediam (f '' Ico (p i) (p (i + 1))) ≤ c) : cadlagModulus f δ T ≤ c := by
  classical
  have hlt {i : ℕ} (hi : i < Nat.find hpT) : p i < T := not_le.1 (Nat.find_min hpT hi)
  have hv : Nat.find hpT ≠ 0 := fun hv ↦ hT.not_ge (hp0 ▸ hv ▸ Nat.find_spec hpT)
  exact (cadlagModulus_le hp0 (fun i hi ↦ hgap i (hlt hi)) (hlt (Nat.sub_one_lt hv))
    (Nat.find_spec hpT)).trans (iSup₂_le fun i hi ↦ hosc i (hlt hi))

/-- **The one-interval partition.** If `0 < T ≤ L` and `δ < L`, then the modulus is at most the
diameter of the set of values on `[0, L)`. -/
theorem cadlagModulus_le_ediam_image_Ico {L : ℝ≥0} (hT : 0 < T) (hTL : T ≤ L) (hδL : δ < L) :
    cadlagModulus f δ T ≤ ediam (f '' Ico 0 L) := by
  refine (cadlagModulus_le (n := 1) (p := fun k ↦ k * L) (by simp) (fun i hi ↦ ?_)
    (by simpa using hT) (by simpa using hTL)).trans (iSup₂_le fun i hi ↦ ?_) <;>
    obtain rfl : i = 0 := by omega
  · simpa using hδL
  · simp

/-- For `T > 0` the modulus is at most the diameter of the set of all values. This can fail for
`T = 0`, where the modulus is `∞`. -/
theorem cadlagModulus_le_ediam_range (hT : 0 < T) : cadlagModulus f δ T ≤ ediam (range f) :=
  (cadlagModulus_le_ediam_image_Ico (L := max T (δ + 1)) hT (le_max_left _ _)
    (lt_max_of_lt_right (lt_add_one δ))).trans (ediam_mono (image_subset_range _ _))

/-- For `T > 0` the modulus of a constant function vanishes. For `T = 0` it is `∞`. -/
@[simp]
theorem cadlagModulus_const (e : E) (δ : ℝ≥0) (hT : 0 < T) :
    cadlagModulus (fun _ ↦ e) δ T = 0 :=
  nonpos_iff_eq_zero.1 <| (cadlagModulus_le_ediam_range hT).trans (by simp)

/-- Composing with an isometry does not change the modulus. -/
theorem _root_.Isometry.cadlagModulus_comp {E' : Type*} [PseudoEMetricSpace E'] {g : E → E'}
    (hg : Isometry g) (f : ℝ≥0 → E) (δ T : ℝ≥0) :
    cadlagModulus (g ∘ f) δ T = cadlagModulus f δ T := by
  simp only [cadlagModulus, image_comp, hg.ediam_image]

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

/-- If `t < T` and `f` has oscillation at least `c` on every interval `[u, v)` that contains `t` and
is longer than `δ`, then `w'(f, δ, T) ≥ c`: every admissible partition has such an interval. -/
private theorem le_cadlagModulus_of_forall_le_ediam {t : ℝ≥0} (htT : t < T)
    (h : ∀ u v, u ≤ t → t < v → u + δ < v → c ≤ ediam (f '' Ico u v)) :
    c ≤ cadlagModulus f δ T := by
  refine le_cadlagModulus fun n p hp0 hgap _ hle ↦ ?_
  obtain ⟨k, hkn, hk, hk'⟩ := mem_iUnion₂.1 <|
    Ico_subset_biUnion_Ico n p ⟨hp0 ▸ zero_le, htT.trans_le hle⟩
  rw [Finset.mem_range] at hkn
  refine le_iSup₂_of_le (f := fun j (_ : j < n) ↦ ediam (f '' Ico (p j) (p (j + 1)))) k hkn ?_
  exact h _ _ hk hk' (hgap k hkn)

/-- **Two jumps at most `δ` apart bound the modulus from below.** Let `a ≤ b ≤ a + δ` with `a < T`.
If `f` moves by at least `c` between `a` and `b`, and by at least `c` between `a` and times
arbitrarily close to `a` on its left, then `w'(f, δ, T) ≥ c`: an interval of an admissible
partition that contains `a` either starts before `a` or reaches beyond `b`. For `a = 0` the
condition on the left of `a` is void. -/
theorem le_cadlagModulus_of_le_edist {a b : ℝ≥0} (haT : a < T) (hab : a ≤ b) (hba : b ≤ a + δ)
    (hleft : ∀ s < a, ∃ r ∈ Ico s a, c ≤ edist (f r) (f a)) (hright : c ≤ edist (f a) (f b)) :
    c ≤ cadlagModulus f δ T := by
  refine le_cadlagModulus_of_forall_le_ediam haT fun u v hu hv huv ↦ ?_
  have ha := mem_image_of_mem f (show a ∈ Ico u v from ⟨hu, hv⟩)
  rcases hu.lt_or_eq with hlt | rfl
  · obtain ⟨r, hr, hcr⟩ := hleft _ hlt
    exact hcr.trans (edist_le_ediam_of_mem (mem_image_of_mem f ⟨hr.1, hr.2.trans hv⟩) ha)
  · exact hright.trans (edist_le_ediam_of_mem ha (mem_image_of_mem f ⟨hab, hba.trans_lt huv⟩))

/-- **Two moves within time `δ` bound the modulus from below.** Let `a ≤ t ≤ b ≤ a + δ` with
`t < T`. If `f` moves by at least `c` between `a` and `t`, and by at least `c` between `t` and `b`,
then `w'(f, δ, T) ≥ c`: an interval of an admissible partition is longer than `δ`, so the one that
contains `t` also contains `a` or `b`. -/
theorem le_cadlagModulus_of_le_edist_of_le_edist {a t b : ℝ≥0} (hat : a ≤ t) (htb : t ≤ b)
    (hba : b ≤ a + δ) (htT : t < T) (hleft : c ≤ edist (f a) (f t))
    (hright : c ≤ edist (f t) (f b)) : c ≤ cadlagModulus f δ T := by
  refine le_cadlagModulus_of_forall_le_ediam htT fun u v hu hv huv ↦ ?_
  have ht := mem_image_of_mem f (show t ∈ Ico u v from ⟨hu, hv⟩)
  rcases le_total u a with hua | hau
  · exact hleft.trans (edist_le_ediam_of_mem (mem_image_of_mem f ⟨hua, hat.trans_lt hv⟩) ht)
  · refine hright.trans (edist_le_ediam_of_mem ht (mem_image_of_mem f ⟨hu.trans htb, ?_⟩))
    exact (hba.trans (by gcongr)).trans_lt huv

/-- **A backward and a forward move within time `δ`.** For `t < T`, `u ≤ δ` and `v ≤ min δ t`, the
smaller of the moves of `f` between `t` and `t + u` and between `t - v` and `t` is at most
`w'(f, 2 δ, T)`. -/
theorem min_edist_add_edist_sub_le_cadlagModulus (f : ℝ≥0 → E) {t u v : ℝ≥0} (htT : t < T)
    (hu : u ≤ δ) (hv : v ≤ min δ t) :
    min (edist (f (t + u)) (f t)) (edist (f t) (f (t - v))) ≤ cadlagModulus f (2 * δ) T := by
  obtain ⟨hvδ, hvt⟩ := le_min_iff.1 hv
  refine le_cadlagModulus_of_le_edist_of_le_edist (a := t - v) tsub_le_self le_self_add ?_ htT
    ((min_le_right _ _).trans_eq (edist_comm _ _)) ((min_le_left _ _).trans_eq (edist_comm _ _))
  calc t + u = t - v + v + u := by rw [tsub_add_cancel_of_le hvt]
    _ ≤ t - v + δ + δ := by gcongr
    _ = t - v + 2 * δ := by ring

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

/-- Extending the last interval of a partition to reach `T`. If a partition is admissible for
`S < T`, and `S' < S`, then `w'(f, δ, T)` is at most the partition's largest oscillation plus the
oscillation of `f` on `[S', T)`. -/
private theorem cadlagModulus_le_iSup_add_ediam {S S' : ℝ≥0} {n : ℕ} {p : ℕ → ℝ≥0}
    (hp0 : p 0 = 0) (hgap : ∀ i < n, p i + δ < p (i + 1)) (hlt : p (n - 1) < S) (hle : S ≤ p n)
    (hS'S : S' < S) (hST : S < T) :
    cadlagModulus f δ T ≤
      (⨆ i < n, ediam (f '' Ico (p i) (p (i + 1)))) + ediam (f '' Ico S' T) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by
    subst hn
    exact hlt.not_ge hle
  -- Move the last point `p n` to `max (p n) T`, so that the partition becomes admissible for `T`.
  set q : ℕ → ℝ≥0 := fun k ↦ if k < n then p k else max (p n) T
  refine (cadlagModulus_le (p := q) (n := n) (by simp [q, hn, hp0]) (fun i hi ↦ ?_)
    (by simpa [q, hn] using hlt.trans hST) (by simp [q])).trans (iSup₂_le fun i hi ↦ ?_)
  · simp only [q, hi, ite_true]
    split_ifs with h
    · exact hgap i hi
    · obtain rfl : n = i + 1 := by omega
      exact (hgap i hi).trans_le (le_max_left _ _)
  by_cases h : i + 1 < n
  · simp only [q, hi, h, ite_true]
    exact le_add_right <| le_iSup₂_of_le
      (f := fun j (_ : j < n) ↦ ediam (f '' Ico (p j) (p (j + 1)))) i hi le_rfl
  obtain rfl : n = i + 1 := by omega
  simp only [q, hi, lt_irrefl, ite_true, ite_false]
  simp only [Nat.add_sub_cancel] at hlt
  -- The extended last interval is covered by the old one and `[S', T)`, which overlap.
  have hsub : Ico (p i) (max (p (i + 1)) T) ⊆ Ico (p i) (p (i + 1)) ∪ Ico S' T := by
    intro u hu
    by_cases hup : u < p (i + 1)
    · exact Or.inl ⟨hu.1, hup⟩
    · exact Or.inr ⟨hS'S.le.trans (hle.trans (not_lt.1 hup)),
        (lt_max_iff.1 hu.2).resolve_left hup⟩
  have hc₁ : max (p i) S' ∈ Ico (p i) (p (i + 1)) :=
    ⟨le_max_left _ _, max_lt (hlt.trans_le hle) (hS'S.trans_le hle)⟩
  have hc₂ : max (p i) S' ∈ Ico S' T :=
    ⟨le_max_right _ _, max_lt (hlt.trans hST) (hS'S.trans hST)⟩
  calc ediam (f '' Ico (p i) (max (p (i + 1)) T))
      ≤ ediam (f '' Ico (p i) (p (i + 1)) ∪ f '' Ico S' T) := by
        rw [← image_union]
        exact ediam_mono (image_mono hsub)
    _ ≤ ediam (f '' Ico (p i) (p (i + 1))) + ediam (f '' Ico S' T) :=
        ediam_union_le ⟨f _, mem_image_of_mem f hc₁, mem_image_of_mem f hc₂⟩
    _ ≤ _ := add_le_add (le_iSup₂_of_le
          (f := fun j (_ : j < i + 1) ↦ ediam (f '' Ico (p j) (p (j + 1)))) i hi le_rfl) le_rfl

/-- If `f` has a left limit at `T > 0`, then `w'(f, δ, T) ≤ w'(f, δ, S) + ε` for every `S < T`
close enough to `T`. -/
private theorem eventually_cadlagModulus_le_add {L : E} (hL : Tendsto f (𝓝[<] T) (𝓝 L))
    (hT : 0 < T) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∀ᶠ S in 𝓝[<] T, cadlagModulus f δ T ≤ cadlagModulus f δ S + ε := by
  -- The values just before `T` are within `ε / 2` of the left limit.
  obtain ⟨a, haT, ha⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hT).1 <|
    EMetric.tendsto_nhds.1 hL (ε / 2) (ENNReal.half_pos hε)
  filter_upwards [Ioo_mem_nhdsLT haT] with S hS
  obtain ⟨S', haS', hS'S⟩ := exists_between hS.1
  have hosc : ediam (f '' Ico S' T) ≤ ε := by
    refine ediam_image_le_iff.2 fun s hs r hr ↦ ?_
    calc edist (f s) (f r) ≤ edist (f s) L + edist (f r) L := edist_triangle_right _ _ _
      _ ≤ ε / 2 + ε / 2 :=
        add_le_add (ha ⟨haS'.trans_le hs.1, hs.2⟩).le (ha ⟨haS'.trans_le hr.1, hr.2⟩).le
      _ = ε := ENNReal.add_halves ε
  rw [← tsub_le_iff_right]
  exact le_cadlagModulus fun n p hp0 hgap hlt hle ↦ tsub_le_iff_right.2 <|
    (cadlagModulus_le_iSup_add_ediam hp0 hgap hlt hle hS'S hS.2).trans (add_le_add le_rfl hosc)

/-- **The càdlàg modulus is left-continuous in the horizon.** If `f` has a left limit at `T`, then
`w'(f, δ, S) → w'(f, δ, T)` as `S ↑ T`. In particular this holds at every `T` for a càdlàg `f`
(`IsCadlag.tendsto_nhdsLT_leftLim`). The modulus need not be right-continuous in `T`: for
`f = 1_{[1,∞)} + 1_{[1+η,∞)}` with `0 < η < δ < 1`, `w'(f, δ, 1) = 0`, while `w'(f, δ, S) = 1`
for every `S > 1`. -/
theorem tendsto_cadlagModulus_nhdsLT {L : E} (hL : Tendsto f (𝓝[<] T) (𝓝 L)) (δ : ℝ≥0) :
    Tendsto (cadlagModulus f δ) (𝓝[<] T) (𝓝 (cadlagModulus f δ T)) := by
  rcases eq_zero_or_pos T with rfl | hT
  · simp
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hc
    filter_upwards [eventually_cadlagModulus_le_add hL hT (ENNReal.coe_ne_zero.2 hr0.ne')]
      with S hS
    exact (ENNReal.add_lt_add_iff_right ENNReal.coe_ne_top).1 (hr.trans_le hS)
  · filter_upwards [Ioo_mem_nhdsLT hT] with S hS
    exact (monotoneOn_cadlagModulus f δ hS.1 hT hS.2.le).trans_lt hc

/-- On a partition whose oscillations are all less than `c`, two values on the same interval are
less than `c` apart. -/
theorem edist_lt_of_iSup_ediam_lt {n : ℕ} {p : ℕ → ℝ≥0}
    (h : ⨆ i < n, ediam (f '' Ico (p i) (p (i + 1))) < c) {i : ℕ} (hi : i < n) {s r : ℝ≥0}
    (hs : s ∈ Ico (p i) (p (i + 1))) (hr : r ∈ Ico (p i) (p (i + 1))) :
    edist (f s) (f r) < c :=
  (edist_le_ediam_of_mem (mem_image_of_mem f hs) (mem_image_of_mem f hr)).trans_lt <|
    (le_iSup₂_of_le (f := fun j (_ : j < n) ↦ ediam (f '' Ico (p j) (p (j + 1)))) i hi
      le_rfl).trans_lt h

/-- **A small modulus makes every value close to those on an interval around it.** If
`w'(f, δ, T) < c` and `t < T`, then `t` lies in an interval `[u, v)` longer than `δ` that carries
only values within `c` of `f t`. -/
theorem exists_forall_mem_Ico_edist_lt_of_cadlagModulus_lt (h : cadlagModulus f δ T < c) {t : ℝ≥0}
    (ht : t < T) : ∃ u v, u + δ < v ∧ t ∈ Ico u v ∧ ∀ s ∈ Ico u v, edist (f s) (f t) < c := by
  obtain ⟨n, p, hp0, hgap, -, hle, hosc⟩ := cadlagModulus_lt_iff.1 h
  obtain ⟨k, hkn, hk⟩ := mem_iUnion₂.1 <|
    Ico_subset_biUnion_Ico n p ⟨hp0 ▸ zero_le, ht.trans_le hle⟩
  rw [Finset.mem_range] at hkn
  exact ⟨p k, p (k + 1), hgap k hkn, hk, fun s hs ↦ edist_lt_of_iSup_ediam_lt hosc hkn hs hk⟩

/-- **A small modulus makes every value close to those on an interval of length `δ`.** If
`w'(f, δ, T) < c` and `t < T`, then some interval `[a, a + δ]` with `a ≤ t` carries only values
within `c` of `f t`. The time `t` need not lie in this interval. -/
theorem exists_forall_mem_Icc_edist_lt_of_cadlagModulus_lt (h : cadlagModulus f δ T < c) {t : ℝ≥0}
    (ht : t < T) : ∃ a ≤ t, ∀ s ∈ Icc a (a + δ), edist (f s) (f t) < c := by
  obtain ⟨u, v, huv, hut, h⟩ := exists_forall_mem_Ico_edist_lt_of_cadlagModulus_lt h ht
  exact ⟨u, hut.1, fun s hs ↦ h s ⟨hs.1, hs.2.trans_lt huv⟩⟩

/-- Suppose that the values of `f` on each of the `m` intervals `[p j, p (j + 1))` from `j = i` on
are within `c'` of the value at the next cut `p (j + 1)`, and that the values on the interval after
these, `[p (i + m), p (i + m + 1))`, are within `c` of each other. Then the values on
`[p i, p (i + 1))` are within `m * c' + c` of those on `[p (i + m), p (i + m + 1))`. -/
private theorem edist_le_mul_add {c' : ℝ≥0∞} {i m : ℕ} {p : ℕ → ℝ≥0}
    (hp : ∀ j < i + m, p j < p (j + 1))
    (hcut : ∀ j < i + m, ∀ s ∈ Ico (p j) (p (j + 1)), edist (f s) (f (p (j + 1))) ≤ c')
    (hosc : ∀ s ∈ Ico (p (i + m)) (p (i + m + 1)), ∀ r ∈ Ico (p (i + m)) (p (i + m + 1)),
      edist (f s) (f r) ≤ c)
    {s r : ℝ≥0} (hs : s ∈ Ico (p i) (p (i + 1))) (hr : r ∈ Ico (p (i + m)) (p (i + m + 1))) :
    edist (f s) (f r) ≤ m * c' + c := by
  rcases m with _ | m
  · simpa using hosc s hs r hr
  have hcuts : edist (f (p (i + 1))) (f (p (i + 1 + m))) ≤ m * c' := by
    simpa only [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul] using
      edist_le_Ico_sum_of_edist_le (f := fun j ↦ f (p j)) (d := fun _ ↦ c')
        (Nat.le_add_right (i + 1) m) fun {j} _ hj ↦
          hcut j (by omega) _ ⟨le_rfl, hp j (by omega)⟩
  rw [add_right_comm] at hcuts
  calc edist (f s) (f r) ≤ edist (f s) (f (p (i + 1))) +
        edist (f (p (i + 1))) (f (p (i + m + 1))) + edist (f (p (i + m + 1))) (f r) :=
        edist_triangle4 _ _ _ _
    _ ≤ c' + m * c' + c := by
        gcongr
        · exact hcut i (by omega) s hs
        · exact hosc _ ⟨le_rfl, hr.1.trans_lt hr.2⟩ r hr
    _ = (m + 1 : ℕ) * c' + c := by push_cast; ring

/-- **A small modulus and bounded jumps bound the oscillation.** Let `w'(f, δ, T) < c`, and suppose
that at each time before `T` the function has a limit from the left, at distance at most `J` from
its value. At time `0` this supposition is void. Then the values before `T` form a set of diameter
at most `(T / δ + 1) * (c + J)`. For `T > 0` and `δ = 0` the bound is `∞`. -/
theorem ediam_image_Iio_le_of_cadlagModulus_lt (h : cadlagModulus f δ T < c) {J : ℝ≥0∞}
    (hJ : ∀ s < T, ∃ l, Tendsto f (𝓝[<] s) (𝓝 l) ∧ edist l (f s) ≤ J) :
    ediam (f '' Iio T) ≤ (T / δ + 1) * (c + J) := by
  obtain ⟨n, p, hp0, hgap, hlt, hle, hosc⟩ := cadlagModulus_lt_iff.1 h
  have hmono : MonotoneOn p (Iic n) :=
    (strictMonoOn_Iic_of_lt_succ fun k hk ↦ le_self_add.trans_lt (hgap k hk)).monotoneOn
  have hpT {k : ℕ} (hk : k < n) : p k < T :=
    (hmono (mem_Iic.2 hk.le) (mem_Iic.2 (Nat.sub_le n 1)) (Nat.le_sub_one_of_lt hk)).trans_lt hlt
  -- The value at a cut is within `c + J` of the values on the interval before it.
  have hcut (k : ℕ) (hk : k + 1 < n) (s : ℝ≥0) (hs : s ∈ Ico (p k) (p (k + 1))) :
      edist (f s) (f (p (k + 1))) ≤ c + J := by
    obtain ⟨l, hl, hlJ⟩ := hJ _ (hpT hk)
    have : (𝓝[<] p (k + 1)).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hs.2⟩
    refine (edist_triangle _ l _).trans (add_le_add ?_ hlJ)
    refine le_of_tendsto (tendsto_const_nhds.edist hl) ?_
    filter_upwards [Ico_mem_nhdsLT (hs.1.trans_lt hs.2)] with r hr
    exact (edist_lt_of_iSup_ediam_lt hosc (by omega) hs hr).le
  refine ediam_image_le_iff.2 fun s hs r hr ↦ ?_
  wlog hsr : s ≤ r generalizing s r
  · exact edist_comm (f s) (f r) ▸ this r hr s hs (le_of_not_ge hsr)
  have hcover := Ico_subset_biUnion_Ico n p
  obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.1 (hcover ⟨hp0 ▸ zero_le, (mem_Iio.1 hs).trans_le hle⟩)
  obtain ⟨k, hk, hrk⟩ := mem_iUnion₂.1 (hcover ⟨hp0 ▸ zero_le, (mem_Iio.1 hr).trans_le hle⟩)
  rw [Finset.mem_range] at hi hk
  have hik : i ≤ k := by
    by_contra! hki
    exact (hrk.2.trans_le (hmono (mem_Iic.2 hk) (mem_Iic.2 hi.le) hki)).not_ge (hsi.1.trans hsr)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hik
  -- The gaps exceed `δ`, so there are at most `T / δ` cuts between `s` and `r`.
  have hlen : p i + m • δ ≤ p (i + m) :=
    add_nsmul_le_add_of_forall_add_le_succ fun j _ hj ↦ (hgap j (by omega)).le
  have hm : (m : ℝ≥0∞) ≤ T / δ := by
    refine (ENNReal.le_div_iff_mul_le (.inr ?_) (.inl ENNReal.coe_ne_top)).2 ?_
    · exact ENNReal.coe_ne_zero.2 (zero_le.trans_lt (mem_Iio.1 hs)).ne'
    · rw [nsmul_eq_mul] at hlen
      exact_mod_cast (le_add_self.trans hlen).trans (hpT hk).le
  -- The function moves by at most `c + J` up to and including each of these cuts, and by at most
  -- `c` after the last one.
  calc edist (f s) (f r) ≤ m * (c + J) + c :=
        edist_le_mul_add (fun j hj ↦ le_self_add.trans_lt (hgap j (by omega)))
          (fun j hj ↦ hcut j (by omega))
          (fun _ hs _ hr ↦ (edist_lt_of_iSup_ediam_lt hosc hk hs hr).le) hsi hrk
    _ ≤ T / δ * (c + J) + (c + J) := by gcongr; exact le_self_add
    _ = (T / δ + 1) * (c + J) := by ring

/-- One step of a partition with small oscillations. Call a time `a` good if `f` has oscillation at
most `c` on some interval `[a, v)` longer than `η`. Suppose that each time before `T` lies in an
interval longer than `2 η` on which `f` has oscillation at most `c`. If `a` is good, then there is
`a' > a + η` such that `f` has oscillation at most `2 c` on `[a, a')`, and `a'` is good if
`a' < T`. -/
private theorem exists_add_lt_and_ediam_image_Ico_le {η : ℝ≥0}
    (h : ∀ t < T, ∃ u v, u + 2 * η < v ∧ t ∈ Ico u v ∧ ediam (f '' Ico u v) ≤ c) {a : ℝ≥0}
    (ha : ∃ v, a + η < v ∧ ediam (f '' Ico a v) ≤ c) :
    ∃ a', a + η < a' ∧ ediam (f '' Ico a a') ≤ 2 * c ∧
      (a' < T → ∃ v, a' + η < v ∧ ediam (f '' Ico a' v) ≤ c) := by
  obtain ⟨b, hab, hb⟩ := ha
  by_cases hgood : b < T → ∃ v, b + η < v ∧ ediam (f '' Ico b v) ≤ c
  · exact ⟨b, hab, hb.trans (le_mul_of_one_le_left' one_le_two), hgood⟩
  push Not at hgood
  obtain ⟨hbT, hgood⟩ := hgood
  -- The intervals of the hypothesis that contain `b` end before `b + η`, thus start before `b`. We
  -- take for `a'` the supremum of their right endpoints.
  let W := {v | ∃ u, u + 2 * η < v ∧ b ∈ Ico u v ∧ ediam (f '' Ico u v) ≤ c}
  have hWb : ∀ v ∈ W, v ≤ b + η := fun v ⟨u, _, hbuv, hosc⟩ ↦ by
    by_contra! hv
    exact (hgood v hv).not_ge ((ediam_mono (image_mono (Ico_subset_Ico_left hbuv.1))).trans hosc)
  have hbdd : BddAbove W := ⟨b + η, hWb⟩
  obtain ⟨u₀, v₀, hv₀⟩ := h b hbT
  have hv₀W : v₀ ∈ W := ⟨u₀, hv₀⟩
  have hbW : b < sSup W := hv₀.2.1.2.trans_le (le_csSup hbdd hv₀W)
  refine ⟨sSup W, hab.trans hbW, ?_, fun hT ↦ ?_⟩
  · -- Every value on `[a, a')` is within `c` of a value on `[a, b)`.
    have hclose {t : ℝ≥0} (ht : t ∈ Ico a (sSup W)) :
        ∃ r ∈ Ico a b, ∀ s ∈ Ico a b, r ≤ s → edist (f s) (f t) ≤ c := by
      have hab' : a < b := le_self_add.trans_lt hab
      rcases lt_or_ge t b with htb | hbt
      · exact ⟨a, ⟨le_rfl, hab'⟩, fun s hs _ ↦ ediam_image_le_iff.1 hb s hs t ⟨ht.1, htb⟩⟩
      · obtain ⟨v, hv, htv⟩ := exists_lt_of_lt_csSup ⟨v₀, hv₀W⟩ ht.2
        have hvb := hWb v hv
        obtain ⟨u, huv, hbuv, hosc⟩ := hv
        have hub : u < b := by linarith [zero_le (a := η)]
        exact ⟨max a u, ⟨le_max_left _ _, max_lt hab' hub⟩, fun s hs hrs ↦
          ediam_image_le_iff.1 hosc s ⟨(le_max_right _ _).trans hrs, hs.2.trans hbuv.2⟩ t
            ⟨hbuv.1.trans hbt, htv⟩⟩
    refine ediam_image_le_iff.2 fun s hs t ht ↦ ?_
    obtain ⟨r, hr, hrs⟩ := hclose hs
    obtain ⟨r', hr', hrt⟩ := hclose ht
    have hm : max r r' ∈ Ico a b := ⟨hr.1.trans (le_max_left _ _), max_lt hr.2 hr'.2⟩
    rw [two_mul]
    exact (edist_triangle_left _ _ _).trans
      (add_le_add (hrs _ hm (le_max_left _ _)) (hrt _ hm (le_max_right _ _)))
  · -- By maximality, an interval of the hypothesis that contains `a'` starts after `b`.
    obtain ⟨u, v, huv, htuv, hosc⟩ := h _ hT
    have hbu : b < u := by
      by_contra! hub
      exact (le_csSup hbdd (show v ∈ W from ⟨u, huv, ⟨hub, hbW.trans htuv.2⟩, hosc⟩)).not_gt htuv.2
    refine ⟨v, ?_, (ediam_mono (image_mono (Ico_subset_Ico_left htuv.1))).trans hosc⟩
    linarith [csSup_le ⟨v₀, hv₀W⟩ hWb]

/-- **Long intervals of small oscillation around every time bound the modulus.** Let `T > 0` and
`2 δ < η`. If each `t < T` lies in some interval `[u, v)` longer than `η` on which `f` has
oscillation at most `c`, then `w'(f, δ, T) ≤ 2 c`. The intervals may depend on `t` and overlap, and
`f` is arbitrary. Conversely, if `w'(f, η, T) < c`, then such intervals are those of a partition. -/
theorem cadlagModulus_le_of_forall_exists_ediam_image_Ico_le {η : ℝ≥0} (hT : 0 < T)
    (hδ : 2 * δ < η)
    (h : ∀ t < T, ∃ u v, u + η < v ∧ t ∈ Ico u v ∧ ediam (f '' Ico u v) ≤ c) :
    cadlagModulus f δ T ≤ 2 * c := by
  have hδη : δ < η / 2 := by linarith
  -- A time is good if `f` has small oscillation on an interval longer than `η / 2` after it.
  let good (a : ℝ≥0) : Prop := ∃ v, a + η / 2 < v ∧ ediam (f '' Ico a v) ≤ c
  have step (a : ℝ≥0) : ∃ a', a + η / 2 ≤ a' ∧
      (good a → ediam (f '' Ico a a') ≤ 2 * c ∧ (a' < T → good a')) := by
    by_cases ha : good a
    · obtain ⟨a', ha', h'⟩ := exists_add_lt_and_ediam_image_Ico_le
        (by simpa only [mul_div_cancel₀ η (two_ne_zero' ℝ≥0)] using h) ha
      exact ⟨a', ha'.le, fun _ ↦ h'⟩
    · exact ⟨a + η / 2, le_rfl, fun ha' ↦ (ha ha').elim⟩
  choose next hnext hgood using step
  let p (n : ℕ) : ℝ≥0 := next^[n] 0
  have hp (n : ℕ) : p (n + 1) = next (p n) := Function.iterate_succ_apply' _ _ _
  have hp_add (n : ℕ) : p n + η / 2 ≤ p (n + 1) := hp n ▸ hnext (p n)
  have hp_good (n : ℕ) (hn : p n < T) : good (p n) := by
    induction n with
    | zero =>
      obtain ⟨u, v, huv, h0, hosc⟩ := h 0 hT
      obtain rfl : u = 0 := nonpos_iff_eq_zero.1 h0.1
      exact ⟨v, (add_le_add_right (half_le_self zero_le) _).trans_lt huv, hosc⟩
    | succ n ih =>
      exact hp n ▸ (hgood _ (ih ((le_self_add.trans (hp_add n)).trans_lt hn))).2 (hp n ▸ hn)
  have hreach : ∃ n, T ≤ p n := by
    have hle (n : ℕ) : n • (η / 2) ≤ p n := by
      simpa only [p, add_right_iterate_apply_zero] using
        (add_left_mono (a := η / 2)).iterate_le_of_le hnext n 0
    obtain ⟨n, hn⟩ := Archimedean.arch T (bot_le.trans_lt hδη)
    exact ⟨n, hn.trans (hle n)⟩
  -- Stop the sequence at the first time that is at least `T`.
  have hlt {i : ℕ} (hi : i < Nat.find hreach) : p i < T := not_le.1 (Nat.find_min hreach hi)
  have hpos : Nat.find hreach ≠ 0 := fun hn ↦ hT.not_ge ((Nat.find_eq_zero hreach).1 hn)
  refine (cadlagModulus_le (p := p) (Function.iterate_zero_apply next 0)
    (fun i _ ↦ (add_lt_add_right hδη _).trans_le (hp_add i)) (hlt (Nat.sub_one_lt hpos))
    (Nat.find_spec hreach)).trans (iSup₂_le fun i hi ↦ ?_)
  exact hp i ▸ (hgood _ (hp_good i (hlt hi))).1

/-- **A function with vanishing modulus is càdlàg.** If `E` is complete and the modulus
`w'(f, 0, T)` vanishes for every `T > 0`, then `f` is càdlàg. Since the modulus is nondecreasing
in `δ`, this applies whenever `w'(f, δ, T) → 0` as `δ ↓ 0`. -/
theorem isCadlag_of_forall_cadlagModulus_zero_eq_zero [CompleteSpace E]
    (h : ∀ T, 0 < T → cadlagModulus f 0 T = 0) : IsCadlag f := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · -- An interval `[u, v)` containing `t` is a right neighbourhood of `t`.
    refine EMetric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨u, v, -, htuv, hclose⟩ := exists_forall_mem_Ico_edist_lt_of_cadlagModulus_lt
      ((h (t + 1) (by positivity)).trans_lt hε) (lt_add_one t)
    filter_upwards [Ioo_mem_nhdsGT htuv.2] with s hs
    exact hclose s ⟨htuv.1.trans hs.1.le, hs.2⟩
  · rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨f 0, by simp⟩
    -- The values on the last interval `[p (n - 1), p n) ⊇ (p (n - 1), t)` form a Cauchy filter.
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    refine cauchy_map_iff_exists_tendsto.1 (EMetric.cauchy_iff.2 ⟨(map_neBot).ne, fun ε hε ↦ ?_⟩)
    obtain ⟨n, p, hp0, -, hlt, hle, hosc⟩ := cadlagModulus_lt_iff.1 ((h t ht).trans_lt hε)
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

/-- **The modulus of a càdlàg function tends to `0`.** For every horizon `T > 0`,
`w'(f, δ, T) → 0` as `δ → 0`. -/
theorem _root_.IsCadlag.tendsto_cadlagModulus (hf : IsCadlag f) (hT : 0 < T) :
    Tendsto (fun δ ↦ cadlagModulus f δ T) (𝓝 0) (𝓝 0) := by
  -- The partition of Billingsley's lemma with oscillation less than `ε` is admissible for every
  -- `δ` below its smallest gap.
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨v, p, hp0, hpT, hmono, hosc⟩ := hf.exists_partition_edist_lt hε T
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
  · refine ediam_image_le_iff.2 fun s hs r hr ↦ ?_
    rw [hq hi.le, hq hi] at hs hr
    have hosci := hosc ⟨i, hi⟩
    rw [Fin.castSucc_mk, Fin.succ_mk] at hosci
    exact (hosci s hs r hr).le

/-- **Without the gap condition the modulus vanishes.** For a càdlàg function and `T > 0`, the
modulus `w'(f, 0, T)`, an infimum over the partitions whose points merely increase, is `0`: the
partitions can cut arbitrarily close to the jumps. This is the converse of
`TauCeti.isCadlag_of_forall_cadlagModulus_zero_eq_zero`. -/
theorem _root_.IsCadlag.cadlagModulus_zero_eq_zero (hf : IsCadlag f) (hT : 0 < T) :
    cadlagModulus f 0 T = 0 :=
  eq_of_tendsto_nhds (f := (cadlagModulus f · T)) (hf.tendsto_cadlagModulus hT)

/-- **Càdlàg functions are characterised by their modulus.** For complete `E`, a function
`f : ℝ≥0 → E` is càdlàg iff `w'(f, δ, T) → 0` as `δ ↓ 0` for every `T > 0`. -/
theorem isCadlag_iff_forall_tendsto_cadlagModulus [CompleteSpace E] :
    IsCadlag f ↔ ∀ T, 0 < T → Tendsto (fun δ ↦ cadlagModulus f δ T) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun hf T hT ↦ (hf.tendsto_cadlagModulus hT).mono_left nhdsWithin_le_nhds,
    fun h ↦ isCadlag_of_forall_cadlagModulus_zero_eq_zero fun T hT ↦ ?_⟩
  exact nonpos_iff_eq_zero.1 <| ge_of_tendsto (h T hT) <|
    Eventually.of_forall fun δ ↦ monotone_cadlagModulus f T zero_le

/-- **Càdlàg functions are characterised by their modulus at the gap `0`.** For complete `E`, a
function `f : ℝ≥0 → E` is càdlàg iff `w'(f, 0, T) = 0` for every `T > 0`. -/
theorem isCadlag_iff_forall_cadlagModulus_zero_eq_zero [CompleteSpace E] :
    IsCadlag f ↔ ∀ T, 0 < T → cadlagModulus f 0 T = 0 :=
  ⟨fun hf _ hT ↦ hf.cadlagModulus_zero_eq_zero hT, isCadlag_of_forall_cadlagModulus_zero_eq_zero⟩

end PseudoEMetric

section PseudoMetric

variable [PseudoMetricSpace E] {f : ℝ≥0 → E} {δ T : ℝ≥0}

/-- For a càdlàg function into a pseudometric space and `T > 0` the modulus is finite. For extended
pseudometrics this fails: a jump between two points at infinite distance at time `1` gives
`w'(f, 1, 2) = ∞`. -/
theorem _root_.IsCadlag.cadlagModulus_lt_top (hf : IsCadlag f) (δ : ℝ≥0) (hT : 0 < T) :
    cadlagModulus f δ T < ∞ := by
  have hbdd := isBounded_image_of_isCadlag_of_isCompact hf
    (isCompact_Icc (a := 0) (b := max T (δ + 1)))
  exact (cadlagModulus_le_ediam_image_Ico hT (le_max_left _ _)
    (lt_max_of_lt_right (lt_add_one δ))).trans_lt <|
      (ediam_mono (image_mono Ico_subset_Icc_self)).trans_lt
        (isBounded_iff_ediam_ne_top.1 hbdd).lt_top

/-- If the exit time number `1` is not `0`, then the threshold `r` is positive: for `r ≤ 0` all exit
times are `0`. -/
private theorem pos_of_lt_oscillationExit_one {r : ℝ} {t : WithTop ℝ≥0}
    (h : t < oscillationExit f r 1) : 0 < r := by
  by_contra! hr
  have hlt : oscillationExit f r 0 < oscillationExit f r 1 :=
    (oscillationExit_zero f r).trans_lt (bot_le.trans_lt h)
  rw [oscillationExit_succ] at hlt
  obtain ⟨t, ht₀, ht⟩ := WithTop.lt_iff_exists_coe_btwn.1 hlt
  exact ht.not_ge (oscillationExitAfter_le_coe_of_le_dist ht₀ (.inl (hr.trans dist_nonneg)))

/-- **Cutting off the exit times.** The `r`-oscillation exit times of `f`, cut off at a finite time
`M`, are finite times `q n`. They start at `0`, are at most the exit times, equal them where they
are less than `M`, and exceed every time less than `M` that the exit times exceed. -/
private theorem exists_coe_eq_min_oscillationExit (f : ℝ≥0 → E) (r : ℝ) (M : ℝ≥0) :
    ∃ q : ℕ → ℝ≥0, (∀ n, (q n : WithTop ℝ≥0) = min (oscillationExit f r n) M) ∧ q 0 = 0 ∧
      (∀ n, (q n : WithTop ℝ≥0) ≤ oscillationExit f r n) ∧
      (∀ n, q n < M → oscillationExit f r n = q n) ∧
      ∀ n, ∀ t < M, (t : WithTop ℝ≥0) < oscillationExit f r n → t < q n := by
  choose q hq using fun n ↦ WithTop.ne_top_iff_exists.1
    ((min_le_right (oscillationExit f r n) (M : WithTop ℝ≥0)).trans_lt (WithTop.coe_lt_top M)).ne
  have hq_le (n : ℕ) : (q n : WithTop ℝ≥0) ≤ oscillationExit f r n := hq n ▸ min_le_left _ _
  refine ⟨q, hq, ?_, hq_le, fun n hn ↦ ?_, fun n t ht htτ ↦
    WithTop.coe_lt_coe.1 (hq n ▸ lt_min htτ (WithTop.coe_lt_coe.2 ht))⟩
  · have h0 := hq_le 0
    rw [oscillationExit_zero, WithTop.coe_le_coe] at h0
    exact nonpos_iff_eq_zero.1 h0
  · have hnM : (q n : WithTop ℝ≥0) < M := WithTop.coe_lt_coe.2 hn
    rw [hq] at hnM ⊢
    exact (min_eq_left ((min_lt_iff.1 hnM).resolve_right (lt_irrefl _)).le).symm

/-- **Well-spaced oscillation exit times bound the modulus.** If some `r`-oscillation exit time of
`f` is at least `T`, and every one that is less than `T` is followed by a gap longer than `δ` before
the next one, then `w'(f, δ, T) ≤ 2 r`. For a càdlàg function the first condition holds
automatically, see `IsCadlag.cadlagModulus_le_of_oscillationExit`. -/
theorem cadlagModulus_le_of_le_oscillationExit (hT : 0 < T) {r : ℝ} {k : ℕ}
    (hk : (T : WithTop ℝ≥0) ≤ oscillationExit f r k)
    (hgap : ∀ n, oscillationExit f r n < (T : WithTop ℝ≥0) →
      oscillationExit f r n + (δ : WithTop ℝ≥0) < oscillationExit f r (n + 1)) :
    cadlagModulus f δ T ≤ ENNReal.ofReal (2 * r) := by
  have hr : 0 < r := pos_of_lt_oscillationExit_one
    (hgap 0 ((oscillationExit_zero f r).trans_lt (WithTop.coe_lt_coe.2 hT)))
  -- The sequence `q` consists of the exit times, cut off at `T + δ + 1`.
  obtain ⟨q, hq, hq0, hq_le, hq_eq, hlt_q⟩ := exists_coe_eq_min_oscillationExit f r (T + δ + 1)
  set τ := oscillationExit f r
  have hT_lt : T < T + δ + 1 := le_self_add.trans_lt (lt_add_one _)
  have hτ {i : ℕ} (hi : q i < T) : τ i = q i := hq_eq i (hi.trans hT_lt)
  -- Each interval `[q i, q (i + 1))` with `q i < T` lies between two consecutive exit times.
  have hmem {i : ℕ} (hi : q i < T) {s : ℝ≥0} (hs : s ∈ Ico (q i) (q (i + 1))) :
      (s : WithTop ℝ≥0) ∈ Ico (τ i) (oscillationExitAfter f r (τ i)) :=
    ⟨(hτ hi).trans_le (WithTop.coe_le_coe.2 hs.1),
      ((WithTop.coe_lt_coe.2 hs.2).trans_le (hq_le _)).trans_eq (oscillationExit_succ f r i)⟩
  refine cadlagModulus_le_of_forall_lt hT hq0 ⟨k, ?_⟩ (fun i hi ↦ ?_)
    fun i hi ↦ ediam_image_le_iff.2 fun s hs t ht ↦ ?_
  · rw [← WithTop.coe_le_coe, hq]
    exact le_min hk (WithTop.coe_le_coe.2 hT_lt.le)
  · refine hlt_q _ _ ((add_lt_add_left hi δ).trans (lt_add_one _)) ?_
    rw [WithTop.coe_add, ← hτ hi]
    exact hgap i (hτ hi ▸ WithTop.coe_lt_coe.2 hi)
  · rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal
      (dist_lt_two_mul_of_mem_Ico_oscillationExitAfter hr (hmem hi hs) (hmem hi ht)).le

/-- If every `r`-oscillation exit time of a càdlàg function that is less than `T` is followed by a
gap longer than `δ` before the next one, then `w'(f, δ, T) ≤ 2 r`. -/
theorem _root_.IsCadlag.cadlagModulus_le_of_oscillationExit (hf : IsCadlag f) (hT : 0 < T) {r : ℝ}
    (hgap : ∀ n, oscillationExit f r n < (T : WithTop ℝ≥0) →
      oscillationExit f r n + (δ : WithTop ℝ≥0) < oscillationExit f r (n + 1)) :
    cadlagModulus f δ T ≤ ENNReal.ofReal (2 * r) := by
  have hr : 0 < r := pos_of_lt_oscillationExit_one
    (hgap 0 ((oscillationExit_zero f r).trans_lt (WithTop.coe_lt_coe.2 hT)))
  obtain ⟨v, hTv, -⟩ := hf.exists_le_oscillationExit_and_forall_lt hr T
  exact cadlagModulus_le_of_le_oscillationExit hT hTv hgap

/-- Near a time `x`, two values `f p` and `f q`, `p ≤ q`, of a càdlàg function lie at distance less
than `3 * ε`, unless `x ∈ (p, q]` and the jump of `f` at `x` exceeds `ε`. -/
private theorem exists_pos_forall_dist_lt_three_mul (hf : IsCadlag f) {ε : ℝ} (hε : 0 < ε)
    (x : ℝ≥0) :
    ∃ r > 0, ∀ p q, dist p x < r → dist q x < r → p ≤ q →
      (x ∈ Ioc p q → dist (f.leftLim x) (f x) ≤ ε) → dist (f p) (f q) < 3 * ε := by
  have hl : ∀ᶠ y in 𝓝[<] x, dist (f y) (f.leftLim x) < ε :=
    hf.tendsto_nhdsLT_leftLim x (ball_mem_nhds _ hε)
  have hr : ∀ᶠ y in 𝓝[≥] x, dist (f y) (f x) < ε :=
    continuousWithinAt_Ioi_iff_Ici.1 (hf.isRightContinuous x) (ball_mem_nhds _ hε)
  rw [eventually_nhdsWithin_iff] at hl hr
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.1 (hl.and hr)
  refine ⟨r, hr0, fun p q hp hq hpq hjump ↦ ?_⟩
  obtain ⟨hpl, hpr⟩ := hball hp
  obtain ⟨hql, hqr⟩ := hball hq
  rcases lt_or_ge q x with hqx | hxq
  · -- Both times lie before `x`: compare with the left limit.
    linarith [dist_triangle_right (f p) (f q) (f.leftLim x), hpl (hpq.trans_lt hqx), hql hqx]
  rcases lt_or_ge p x with hpx | hxp
  · -- The times straddle `x`, whose jump is then at most `ε`.
    linarith [dist_triangle4 (f p) (f.leftLim x) (f x) (f q), hpl hpx, hjump ⟨hpx, hxq⟩,
      dist_comm (f x) (f q), hqr hxq]
  · -- Both times lie at or after `x`: compare with the value at `x`.
    linarith [dist_triangle_right (f p) (f q) (f x), hpr hxp, hqr hxq]

/-- **Small increments away from large jumps.** For a càdlàg function `f`, `ε > 0` and a horizon
`T`, there is `δ > 0` such that `dist (f a) (f b) < 3 * ε` whenever `a ≤ b ≤ T`, `b - a < δ` and
every jump of `f` in `(a, b]` is at most `ε`. -/
theorem _root_.IsCadlag.exists_pos_forall_dist_lt (hf : IsCadlag f) {ε : ℝ} (hε : 0 < ε)
    (T : ℝ≥0) :
    ∃ δ > 0, ∀ a b, a ≤ b → b ≤ T → dist a b < δ →
      (∀ x ∈ Ioc a b, dist (f.leftLim x) (f x) ≤ ε) → dist (f a) (f b) < 3 * ε := by
  choose r hr0 hr using exists_pos_forall_dist_lt_three_mul hf hε
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := 0) (b := T))
    (c := fun x ↦ ball x (r x)) (fun _ ↦ isOpen_ball)
    (fun x _ ↦ mem_iUnion.2 ⟨x, mem_ball_self (hr0 x)⟩)
  refine ⟨δ, hδ, fun a b hab hbT hd hjump ↦ ?_⟩
  obtain ⟨x, hx⟩ := hcover a ⟨zero_le, hab.trans hbT⟩
  exact hr x a b (hx (mem_ball_self hδ)) (hx (by rwa [mem_ball, dist_comm])) hab (hjump x)

/-- The partition behind `IsCadlag.cadlagModulus_le_of_oscillationExit_or_dist_lt`. Let `q` be a
nondecreasing sequence of times that starts at `0`, increases strictly before `T + 2 δ` and reaches
`T + δ`, such that `f` stays within `r` of `f (q i)` on `[q i, q (i + 1))` if `q i < T + 2 δ`. Call
`q i` quiet if it is positive and `f` stays within `r` of `f (q i)` during the time `2 δ` before it.
If each `q i` that is not quiet is followed by a gap longer than `2 δ`, and each quiet one is
preceded by such a gap, then moving the quiet times to the left by `δ` gives a partition with gaps
longer than `δ`. -/
private theorem cadlagModulus_le_of_quiet_or_gap (hT : 0 < T) {r : ℝ} {q : ℕ → ℝ≥0} (hq0 : q 0 = 0)
    (hmono : Monotone q) (hqT : ∃ v, T + δ ≤ q v) {quiet : ℕ → Prop}
    (hquiet : ∀ i, quiet i → 0 < q i ∧ ∀ s < q i, q i ≤ s + 2 * δ → dist (f s) (f (q i)) < r)
    (hlt : ∀ i, q i < T + 2 * δ → q i < q (i + 1))
    (hosc : ∀ i, q i < T + 2 * δ → ∀ s ∈ Ico (q i) (q (i + 1)), dist (f s) (f (q i)) < r)
    (hgap : ∀ i, q i < T + 2 * δ → ¬quiet i ∨ quiet (i + 1) → q i + 2 * δ < q (i + 1)) :
    cadlagModulus f δ T ≤ ENNReal.ofReal (2 * r) := by
  classical
  let p : ℕ → ℝ≥0 := fun n ↦ if quiet n then q n - δ else q n
  have hp {n : ℕ} (hn : ¬quiet n) : p n = q n := ite_eq_right hn
  have hp_le (n : ℕ) : p n ≤ q n := by
    simp only [p]
    split_ifs
    exacts [tsub_le_self, le_rfl]
  have hq_le (n : ℕ) : q n ≤ p n + δ := by
    simp only [p]
    split_ifs
    exacts [le_tsub_add, le_self_add]
  have hqT' {i : ℕ} (hi : p i < T) : q i < T + 2 * δ := by linarith [hq_le i]
  refine cadlagModulus_le_of_forall_lt hT (p := p) (by simpa [hq0] using hp_le 0)
    (hqT.imp fun v hv ↦ by linarith [hq_le v]) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · by_cases hqi : ¬quiet i ∨ quiet (i + 1)
    · linarith [hgap i (hqT' hi) hqi, hp_le i, hq_le (i + 1)]
    · obtain ⟨hqi, hqi'⟩ := by simpa only [not_or, not_not] using hqi
      -- As `q i` is quiet, it is not `q 0`, and the gap before it is longer than `2 δ`.
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 :=
        Nat.exists_eq_add_one_of_ne_zero fun hi0 ↦ ((hquiet i hqi).1.trans_eq (hi0 ▸ hq0)).false
      have hδq : δ ≤ q (j + 1) := by
        by_contra! hqδ
        have hj : q j ≤ q (j + 1) := hmono j.le_succ
        linarith [hgap j (by linarith) (.inr hqi)]
      rw [hp hqi', show p (j + 1) = q (j + 1) - δ from ite_eq_left hqi, tsub_add_cancel_of_le hδq]
      exact hlt _ (hqT' hi)
  · have hdist {s : ℝ≥0} (hs : s ∈ Ico (p i) (p (i + 1))) : dist (f s) (f (q i)) < r := by
      have hps : p i ≤ s := hs.1
      rcases lt_or_ge s (q i) with hsq | hqs
      · have hqi : quiet i := by
          by_contra hqi
          exact hsq.not_ge (hp hqi ▸ hps)
        exact (hquiet i hqi).2 s hsq (by linarith [hq_le i])
      · exact hosc i (hqT' hi) s ⟨hqs, hs.2.trans_le (hp_le _)⟩
    refine ediam_image_le_iff.2 fun s hs t ht ↦ ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal
      (by linarith [dist_triangle_right (f s) (f t) (f (q i)), hdist hs, hdist ht])

/-- **Oscillation exit times controlled on one side bound the modulus.** Let `T > 0`. Suppose that
at each `r`-oscillation exit time `t < T + 2 δ` of a càdlàg function `f` one of the following holds:
the next exit time comes later than `t + 2 δ`; or `t > 0` and `f` stays within `r / 2` of `f t`
during the time `2 δ` before `t`. Then `w'(f, δ, T) ≤ 2 r`. Unlike in
`IsCadlag.cadlagModulus_le_of_oscillationExit`, two successive exit times may be close to each
other. -/
theorem _root_.IsCadlag.cadlagModulus_le_of_oscillationExit_or_dist_lt (hf : IsCadlag f)
    (hT : 0 < T) {r : ℝ}
    (h : ∀ (n : ℕ) (t : ℝ≥0), oscillationExit f r n = t → t < T + 2 * δ →
      ((t + 2 * δ : ℝ≥0) : WithTop ℝ≥0) < oscillationExit f r (n + 1) ∨
        0 < t ∧ ∀ s < t, t ≤ s + 2 * δ → dist (f s) (f t) < r / 2) :
    cadlagModulus f δ T ≤ ENNReal.ofReal (2 * r) := by
  have hr : 0 < r := pos_of_lt_oscillationExit_one
    ((h 0 0 (oscillationExit_zero f r) (by positivity)).resolve_right fun h ↦ h.1.false)
  -- `q n` is the exit time `τ n`, cut off at the large time `M`.
  obtain ⟨q, hq, hq0, hq_le, hq_eq, hlt_q⟩ := exists_coe_eq_min_oscillationExit f r (T + 4 * δ + 1)
  set τ := oscillationExit f r
  set M := T + 4 * δ + 1 with hM
  have hM_lt {t : ℝ≥0} (ht : t < T + 2 * δ) : t < M := by linarith
  have hsucc (n : ℕ) : τ (n + 1) = oscillationExitAfter f r (τ n) := oscillationExit_succ f r n
  let quiet (n : ℕ) : Prop := 0 < q n ∧ ∀ s < q n, q n ≤ s + 2 * δ → dist (f s) (f (q n)) < r / 2
  refine cadlagModulus_le_of_quiet_or_gap hT hq0 (fun m n hmn ↦ ?_) ?_
    (quiet := quiet) (fun i hi ↦ ⟨hi.1, fun s hs hs' ↦ (hi.2 s hs hs').trans (half_lt_self hr)⟩)
    (fun i hi ↦ ?_) (fun i hi s hs ↦ ?_) fun i hi hqi ↦ ?_
  · rw [← WithTop.coe_le_coe, hq, hq]
    exact min_le_min_right _ (oscillationExit_mono f r hmn)
  · obtain ⟨v, hv⟩ := (hf.eventually_lt_oscillationExit hr (T + δ)).exists
    exact ⟨v, (hlt_q _ _ (by linarith) hv).le⟩
  · refine hlt_q _ _ (hM_lt hi) ?_
    rw [← hq_eq i (hM_lt hi), hsucc]
    exact hf.lt_oscillationExitAfter hr ((hq_eq i (hM_lt hi)).trans_ne WithTop.coe_ne_top)
  · have hlt := dist_lt_of_lt_oscillationExitAfter hr (u := τ i) (t := s) (f := f)
      ((hq_eq i (hM_lt hi)).trans_le (WithTop.coe_le_coe.2 hs.1))
      (((WithTop.coe_lt_coe.2 hs.2).trans_le (hq_le _)).trans_eq (hsucc i))
    simpa only [hq_eq i (hM_lt hi), WithTop.untopA, WithTop.untopD_coe] using hlt
  · refine (h i (q i) (hq_eq i (hM_lt hi)) hi).elim (hlt_q _ _ (by linarith)) fun hqi' ↦ ?_
    -- The next exit time cannot be quiet if it comes early.
    by_contra! hle
    have hquiet := hqi.resolve_left (not_not.2 hqi')
    obtain ⟨s, hs, hdist⟩ := hf.exists_half_le_dist_of_oscillationExitAfter_eq_coe hr
      (u := q i) (t := q (i + 1)) (by rw [← hq_eq i (hM_lt hi), ← hsucc, hq_eq _ (by linarith)])
    exact (hquiet.2 s hs.2 (hle.trans (by gcongr; exact hs.1))).not_ge hdist

end PseudoMetric

end TauCeti
