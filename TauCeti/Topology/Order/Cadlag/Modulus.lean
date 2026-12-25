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
import Mathlib.Order.Interval.Set.Union
import Mathlib.Tactic.Linarith.NNRealPreprocessor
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
* `TauCeti.exists_forall_mem_Icc_edist_lt_of_cadlagModulus_lt`: if the modulus is less than `c`,
  then every time before `T` follows or lies in an interval of length `δ` on which the values are
  within `c` of the value at that time.
* `TauCeti.monotone_cadlagModulus` and `TauCeti.monotoneOn_cadlagModulus`: the modulus is
  nondecreasing in `δ`, and in `T` on `T > 0`.
* `TauCeti.tendsto_cadlagModulus_nhdsLT`: the modulus is left-continuous in `T` at every horizon
  where the function has a left limit.
* `IsCadlag.cadlagModulus_lt_top`: for a càdlàg function into a pseudometric space and `T > 0` the
  modulus is finite.
* `IsCadlag.tendsto_cadlagModulus`: for a càdlàg function and `T > 0`, `w'(f, δ, T) → 0` as
  `δ → 0`; this follows from Billingsley's partition lemma `IsCadlag.exists_partition_edist_lt`.
* `IsCadlag.cadlagModulus_le_of_oscillationExit`: if the `r`-oscillation exit times of a càdlàg
  function before `T > 0` are each followed by a gap longer than `δ`, then `w'(f, δ, T) ≤ 2 r`. This
  holds for an arbitrary function with an exit time that is at least `T`
  (`TauCeti.cadlagModulus_le_of_le_oscillationExit`).
* `IsRightContinuous.cadlagModulus_le_of_edist_le_or_edist_le`: if a right-continuous function never
  makes two successive moves larger than `c` within a short time, nor one shortly after `0`, then
  `w'(f, δ, T) ≤ 4 c` for `T > 0` and small `δ`.
* `TauCeti.isCadlag_of_forall_cadlagModulus_zero_eq_zero` and
  `TauCeti.isCadlag_iff_forall_tendsto_cadlagModulus`: conversely, when `E` is complete, a function
  whose modulus tends to `0` (or merely vanishes at `δ = 0`) for every `T > 0` is càdlàg.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, (6.2), p. 122, and Lemma 6.2(a), p. 123.
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §12,
  Lemma 1 and (12.6), pp. 122–123. The bound of the modulus by pairs of successive moves is a
  half-line form of Billingsley's comparison of `w'` with his modulus `w''` in the same section.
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

/-- **Two jumps at most `δ` apart bound the modulus from below.** Let `a ≤ b ≤ a + δ` with `a < T`.
If `f` moves by at least `c` between `a` and `b`, and by at least `c` between `a` and times
arbitrarily close to `a` on its left, then `w'(f, δ, T) ≥ c`: an interval of an admissible
partition that contains `a` either starts before `a` or reaches beyond `b`. For `a = 0` the
condition on the left of `a` is void. -/
theorem le_cadlagModulus_of_le_edist {a b : ℝ≥0} (haT : a < T) (hab : a ≤ b) (hba : b ≤ a + δ)
    (hleft : ∀ s < a, ∃ r ∈ Ico s a, c ≤ edist (f r) (f a)) (hright : c ≤ edist (f a) (f b)) :
    c ≤ cadlagModulus f δ T := by
  refine le_cadlagModulus fun n p hp0 hgap _ hle ↦ ?_
  obtain ⟨k, hkn, hk, hk'⟩ := mem_iUnion₂.1 <|
    Ico_subset_biUnion_Ico n p ⟨hp0 ▸ zero_le, haT.trans_le hle⟩
  rw [Finset.mem_range] at hkn
  refine le_iSup₂_of_le (f := fun j (_ : j < n) ↦ ediam (f '' Ico (p j) (p (j + 1)))) k hkn ?_
  have ha := mem_image_of_mem f (show a ∈ Ico (p k) (p (k + 1)) from ⟨hk, hk'⟩)
  rcases hk.lt_or_eq with hlt | rfl
  · obtain ⟨r, hr, hcr⟩ := hleft _ hlt
    exact hcr.trans (edist_le_ediam_of_mem (mem_image_of_mem f ⟨hr.1, hr.2.trans hk'⟩) ha)
  · exact hright.trans (edist_le_ediam_of_mem ha
      (mem_image_of_mem f ⟨hab, hba.trans_lt (hgap k hkn)⟩))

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
private theorem edist_lt_of_iSup_ediam_lt {n : ℕ} {p : ℕ → ℝ≥0}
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

/-- **At most one large move after `a`.** Suppose that among any two successive moves of `f` during
`[a, a + 2 η]`, the first one starting at `a`, one is at most `c`. Then some time `a'` in
`[a, a + η]` splits this interval: `f` stays within `c` of `f a` on `[a, a')`, and within `c` of
`f a'` during the time `η` after `a'`. -/
private theorem _root_.IsRightContinuous.exists_forall_mem_Icc_edist_le
    (hf : IsRightContinuous f) {a η : ℝ≥0}
    (h : ∀ s t, a ≤ s → s ≤ t → t ≤ a + 2 * η →
      edist (f a) (f s) ≤ c ∨ edist (f s) (f t) ≤ c) :
    ∃ a' ∈ Icc a (a + η), (∀ s ∈ Ico a a', edist (f a) (f s) ≤ c) ∧
      ∀ t ∈ Icc a' (a' + η), edist (f a') (f t) ≤ c := by
  let V := {s ∈ Icc a (a + η) | c < edist (f a) (f s)}
  rcases V.eq_empty_or_nonempty with hV | hV
  · have hV' : ∀ s ∈ Icc a (a + η), edist (f a) (f s) ≤ c := by
      simpa [V, Set.eq_empty_iff_forall_notMem] using hV
    exact ⟨a, by simp, by simp, hV'⟩
  have hbdd : BddBelow V := OrderBot.bddBelow V
  obtain ⟨s₀, hs₀⟩ := hV
  have ha' : a ≤ sInf V := le_csInf ⟨s₀, hs₀⟩ fun s hs ↦ hs.1.1
  have ha'η : sInf V ≤ a + η := (csInf_le hbdd hs₀).trans hs₀.1.2
  refine ⟨sInf V, ⟨ha', ha'η⟩, fun s hs ↦ ?_, fun t ht ↦ ?_⟩
  · by_contra! hc
    exact notMem_of_lt_csInf hs.2 hbdd ⟨⟨hs.1, hs.2.le.trans ha'η⟩, hc⟩
  · rcases ht.1.eq_or_lt with rfl | hlt
    · simp
    have : (𝓝[V] sInf V).NeBot := (isGLB_csInf ⟨s₀, hs₀⟩ hbdd).nhdsWithin_neBot ⟨s₀, hs₀⟩
    have hlim : Tendsto f (𝓝[V] sInf V) (𝓝 (f (sInf V))) :=
      (continuousWithinAt_Ioi_iff_Ici.1 (hf _)).mono fun s hs ↦ csInf_le hbdd hs
    refine le_of_tendsto (hlim.edist tendsto_const_nhds) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)]
      with s hs hst
    refine (h s t hs.1.1 (mem_Iio.1 hst).le ?_).resolve_left hs.2.not_ge
    linarith [ht.2]

/-- One step of a partition with gaps at least `η` and small oscillations. Call a time `a` good if
`f` stays within `c` of `f a` on `[a, a + η]`. If `a` is good and `f` satisfies the condition of
`IsRightContinuous.exists_forall_mem_Icc_edist_le` after `a + η`, then there is a good time
`a' ≥ a + η` such that the oscillation of `f` on `[a, a')` is at most `4 c`. -/
private theorem _root_.IsRightContinuous.exists_add_le_and_ediam_image_Ico_le
    (hf : IsRightContinuous f) {a η : ℝ≥0}
    (ha : ∀ t ∈ Icc a (a + η), edist (f a) (f t) ≤ c)
    (h : ∀ s t, a + η ≤ s → s ≤ t → t ≤ a + η + 2 * η →
      edist (f (a + η)) (f s) ≤ c ∨ edist (f s) (f t) ≤ c) :
    ∃ a', a + η ≤ a' ∧ (∀ t ∈ Icc a' (a' + η), edist (f a') (f t) ≤ c) ∧
      ediam (f '' Ico a a') ≤ 4 * c := by
  obtain ⟨a', ha', hlt, hgood⟩ := hf.exists_forall_mem_Icc_edist_le h
  refine ⟨a', ha'.1, hgood, ediam_image_le_iff.2 fun s hs t ht ↦ ?_⟩
  have hclose {s : ℝ≥0} (hs : s ∈ Ico a a') : edist (f (a + η)) (f s) ≤ 2 * c := by
    rw [two_mul]
    rcases le_total (a + η) s with hηs | hsη
    · exact (hlt s ⟨hηs, hs.2⟩).trans le_self_add
    · exact (edist_triangle_left _ _ (f a)).trans
        (add_le_add (ha _ (by simp)) (ha s ⟨hs.1, hsη⟩))
  calc edist (f s) (f t) ≤ 2 * c + 2 * c :=
        (edist_triangle_left _ _ _).trans (add_le_add (hclose hs) (hclose ht))
    _ = 4 * c := by ring

/-- **A right-continuous function without two large moves in a short time has small modulus.** Let
`T > 0` and `δ < η`. Suppose that `f` stays within `c` of `f 0` on `[0, η]`, and that for all times
`r ≤ s ≤ t ≤ r + 2 η` with `r < T + η`, one of the moves of `f` from `r` to `s` and from `s` to `t`
is at most `c`. Then `w'(f, δ, T) ≤ 4 c`. The condition at `0` cannot be omitted: a single jump
shortly after `0` makes the modulus large. -/
theorem _root_.IsRightContinuous.cadlagModulus_le_of_edist_le_or_edist_le
    (hf : IsRightContinuous f) {η : ℝ≥0} (hT : 0 < T) (hδ : δ < η)
    (h0 : ∀ t ≤ η, edist (f 0) (f t) ≤ c)
    (h : ∀ r s t, r < T + η → r ≤ s → s ≤ t → t ≤ r + 2 * η →
      edist (f r) (f s) ≤ c ∨ edist (f s) (f t) ≤ c) :
    cadlagModulus f δ T ≤ 4 * c := by
  -- A time is good if `f` stays close to its value there during the time `η` after it.
  let good (a : ℝ≥0) : Prop := ∀ t ∈ Icc a (a + η), edist (f a) (f t) ≤ c
  have step (a : ℝ≥0) : ∃ a', a + η ≤ a' ∧
      (a < T → good a → good a' ∧ ediam (f '' Ico a a') ≤ 4 * c) := by
    by_cases ha : a < T ∧ good a
    · obtain ⟨a', ha', h'⟩ :=
        hf.exists_add_le_and_ediam_image_Ico_le ha.2 fun s t ↦ h _ s t (by gcongr; exact ha.1)
      exact ⟨a', ha', fun _ _ ↦ h'⟩
    · exact ⟨a + η, le_rfl, fun haT hag ↦ (ha ⟨haT, hag⟩).elim⟩
  choose next hnext hgood using step
  let p (n : ℕ) : ℝ≥0 := next^[n] 0
  have hp (n : ℕ) : p (n + 1) = next (p n) := Function.iterate_succ_apply' _ _ _
  have hp_add (n : ℕ) : p n + η ≤ p (n + 1) := hp n ▸ hnext (p n)
  have hp_good (n : ℕ) (hn : p n < T) : good (p n) := by
    induction n with
    | zero => exact fun t ht ↦ h0 t (by simpa [p] using ht.2)
    | succ n ih =>
      have hn' : p n < T := (le_self_add.trans (hp_add n)).trans_lt hn
      exact hp n ▸ (hgood _ hn' (ih hn')).1
  have hreach : ∃ n, T ≤ p n := by
    have hη : 0 < η := bot_le.trans_lt hδ
    have hle (n : ℕ) : n • η ≤ p n := by
      simpa only [p, add_right_iterate_apply_zero] using
        (add_left_mono (a := η)).iterate_le_of_le hnext n 0
    obtain ⟨n, hn⟩ := Archimedean.arch T hη
    exact ⟨n, hn.trans (hle n)⟩
  -- Stop the sequence at the first time that is at least `T`.
  have hlt {i : ℕ} (hi : i < Nat.find hreach) : p i < T := not_le.1 (Nat.find_min hreach hi)
  have hpos : Nat.find hreach ≠ 0 := fun hn ↦ hT.not_ge ((Nat.find_eq_zero hreach).1 hn)
  refine (cadlagModulus_le (p := p) (Function.iterate_zero_apply next 0)
    (fun i _ ↦ (add_lt_add_right hδ _).trans_le (hp_add i)) (hlt (Nat.sub_one_lt hpos))
    (Nat.find_spec hreach)).trans (iSup₂_le fun i hi ↦ ?_)
  exact hp i ▸ (hgood _ (hlt hi) (hp_good i (hlt hi))).2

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

/-- **Càdlàg functions are characterised by their modulus.** For complete `E`, a function
`f : ℝ≥0 → E` is càdlàg iff `w'(f, δ, T) → 0` as `δ ↓ 0` for every `T > 0`. -/
theorem isCadlag_iff_forall_tendsto_cadlagModulus [CompleteSpace E] :
    IsCadlag f ↔ ∀ T, 0 < T → Tendsto (fun δ ↦ cadlagModulus f δ T) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun hf T hT ↦ (hf.tendsto_cadlagModulus hT).mono_left nhdsWithin_le_nhds,
    fun h ↦ isCadlag_of_forall_cadlagModulus_zero_eq_zero fun T hT ↦ ?_⟩
  exact nonpos_iff_eq_zero.1 <| ge_of_tendsto (h T hT) <|
    Eventually.of_forall fun δ ↦ monotone_cadlagModulus f T zero_le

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

/-- If the first exit time `0` is followed by a gap, then the threshold `r` is positive: for `r ≤ 0`
the next exit time would again be `0`. -/
private theorem pos_of_gap (hT : 0 < T) {r : ℝ}
    (hgap : ∀ n, oscillationExit f r n < (T : WithTop ℝ≥0) →
      oscillationExit f r n + (δ : WithTop ℝ≥0) < oscillationExit f r (n + 1)) : 0 < r := by
  by_contra! hr
  have hlt := le_self_add.trans_lt
    (hgap 0 ((oscillationExit_zero f r).trans_lt (WithTop.coe_lt_coe.2 hT)))
  rw [oscillationExit_succ] at hlt
  obtain ⟨t, ht₀, ht⟩ := WithTop.lt_iff_exists_coe_btwn.1 hlt
  exact ht.not_ge (oscillationExitAfter_le_coe_of_le_dist ht₀ (.inl (hr.trans dist_nonneg)))

/-- **Well-spaced oscillation exit times bound the modulus.** If some `r`-oscillation exit time of
`f` is at least `T`, and every one that is less than `T` is followed by a gap longer than `δ` before
the next one, then `w'(f, δ, T) ≤ 2 r`. For a càdlàg function the first condition holds
automatically, see `IsCadlag.cadlagModulus_le_of_oscillationExit`. -/
theorem cadlagModulus_le_of_le_oscillationExit (hT : 0 < T) {r : ℝ} {k : ℕ}
    (hk : (T : WithTop ℝ≥0) ≤ oscillationExit f r k)
    (hgap : ∀ n, oscillationExit f r n < (T : WithTop ℝ≥0) →
      oscillationExit f r n + (δ : WithTop ℝ≥0) < oscillationExit f r (n + 1)) :
    cadlagModulus f δ T ≤ ENNReal.ofReal (2 * r) := by
  have hr : 0 < r := pos_of_gap hT hgap
  obtain ⟨v, hTv, hmin⟩ : ∃ v, (T : WithTop ℝ≥0) ≤ oscillationExit f r v ∧
      ∀ n < v, oscillationExit f r n < T := by
    classical
    have h : ∃ v, (T : WithTop ℝ≥0) ≤ oscillationExit f r v := ⟨k, hk⟩
    exact ⟨Nat.find h, Nat.find_spec h, fun n hn ↦ not_le.1 (Nat.find_min h hn)⟩
  set τ := oscillationExit f r
  have hτ0 : τ 0 = ((0 : ℝ≥0) : WithTop ℝ≥0) := oscillationExit_zero f r
  have hv : 0 < v := Nat.pos_of_ne_zero fun hv ↦ by
    rw [hv, hτ0, WithTop.coe_le_coe] at hTv
    exact hT.not_ge hTv
  -- The partition consists of the exit times before `T` and the first one after `T`, which is
  -- replaced by `T + δ + 1` when it is infinite.
  let q : ℕ → ℝ≥0 := fun n ↦ (τ n).untopD (T + δ + 1)
  have hq {n : ℕ} (hn : τ n ≠ ⊤) : (q n : WithTop ℝ≥0) = τ n := by
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hn
    simp only [q, ← ht, WithTop.untopD_coe]
  have hq_le (n : ℕ) : (q n : WithTop ℝ≥0) ≤ τ n := by
    by_cases h : τ n = ⊤
    · exact h ▸ le_top
    · exact (hq h).le
  have hq_lt {n : ℕ} (hn : n < v) : q n < T :=
    WithTop.coe_lt_coe.1 ((hq_le n).trans_lt (hmin n hn))
  -- Each interval of the partition lies between two consecutive exit times.
  have hmem {i : ℕ} (hi : i < v) {s : ℝ≥0} (hs : s ∈ Ico (q i) (q (i + 1))) :
      (s : WithTop ℝ≥0) ∈ Ico (τ i) (oscillationExitAfter f r (τ i)) :=
    ⟨(hq (hmin i hi).ne_top).ge.trans (WithTop.coe_le_coe.2 hs.1),
      ((WithTop.coe_lt_coe.2 hs.2).trans_le (hq_le _)).trans_eq (oscillationExit_succ f r i)⟩
  refine (cadlagModulus_le (n := v) (p := q) (by simp [q, hτ0]) (fun i hi ↦ ?_)
    (hq_lt (by omega)) ?_).trans
      (iSup₂_le fun i hi ↦ ediam_image_le_iff.2 fun s hs t ht ↦ ?_)
  · by_cases h : τ (i + 1) = ⊤
    · have hqi : q (i + 1) = T + δ + 1 := by simp [q, h]
      rw [hqi]
      exact (add_lt_add_left (hq_lt hi) δ).trans (lt_add_one _)
    · have hgapi := hgap i (hmin i hi)
      rwa [← hq (hmin i hi).ne_top, ← hq h, ← WithTop.coe_add, WithTop.coe_lt_coe] at hgapi
  · by_cases h : τ v = ⊤
    · simp [q, h, add_assoc]
    · rwa [← hq h, WithTop.coe_le_coe] at hTv
  · rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal
      (dist_lt_two_mul_of_mem_Ico_oscillationExitAfter hr (hmem hi hs) (hmem hi ht)).le

/-- If every `r`-oscillation exit time of a càdlàg function that is less than `T` is followed by a
gap longer than `δ` before the next one, then `w'(f, δ, T) ≤ 2 r`. -/
theorem _root_.IsCadlag.cadlagModulus_le_of_oscillationExit (hf : IsCadlag f) (hT : 0 < T) {r : ℝ}
    (hgap : ∀ n, oscillationExit f r n < (T : WithTop ℝ≥0) →
      oscillationExit f r n + (δ : WithTop ℝ≥0) < oscillationExit f r (n + 1)) :
    cadlagModulus f δ T ≤ ENNReal.ofReal (2 * r) := by
  obtain ⟨v, hTv, -⟩ := hf.exists_le_oscillationExit_and_forall_lt (pos_of_gap hT hgap) T
  exact cadlagModulus_le_of_le_oscillationExit hT hTv hgap

end PseudoMetric

end TauCeti
