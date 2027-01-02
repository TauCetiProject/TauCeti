/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.MetricSeparated
public import Mathlib.Topology.Bases
import TauCeti.Data.Multiset.Filter

/-!
# Separated sets and separated parts of a finite family

A set `s` in a pseudo-extended-metric space is `ε`-separated (`Metric.IsSeparated ε s`) if any two
of its distinct points are at extended distance greater than `ε`. For `ε ≠ 0` such a set is
countable as soon as it is separable (`Metric.IsSeparated.countable_of_isSeparable`): each of its
points has a point of a fixed countable dense set within `ε / 2`, and two points of `s` sharing
that point are within `ε` of each other, hence equal.

Without separability this fails: in `ℓ^∞(ℕ)` the indicator functions of the subsets of `ℕ` form an
uncountable `1 / 2`-separated set. This is why a function with uncountably many values that are
pairwise far apart cannot be strongly measurable.

A finite family of points, given as a multiset, that is spread out splits into two parts far from
each other (`Multiset.exists_eq_add_and_forall_lt_dist`): if two of its points are further apart
than `(card s - 1) * δ`, then there is a partition separating them with the parts at distance
greater than `δ`.
-/

public section

open Set TopologicalSpace
open scoped ENNReal

namespace Metric

variable {X : Type*} [PseudoEMetricSpace X] {ε : ℝ≥0∞} {s : Set X}

/-- **A separable `ε`-separated set is countable**, for `ε ≠ 0`. -/
theorem IsSeparated.countable_of_isSeparable (hs : IsSeparated ε s) (hε : ε ≠ 0)
    (hsep : IsSeparable s) : s.Countable := by
  obtain ⟨c, hc, hsc⟩ := hsep
  have hε2 : ε / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hε, ENNReal.ofNat_ne_top⟩
  have hnear (x : s) : ∃ y ∈ c, edist (x : X) y < ε / 2 :=
    EMetric.mem_closure_iff.1 (hsc x.property) _ (pos_iff_ne_zero.2 hε2)
  choose y hyc hy using hnear
  have : Countable c := hc.to_subtype
  have hinj : Function.Injective fun x : s ↦ (⟨y x, hyc x⟩ : c) := by
    intro x x' hxx'
    have hyy : y x = y x' := congrArg Subtype.val hxx'
    by_contra hne
    have hlt : edist (x : X) x' < ε :=
      calc edist (x : X) x' ≤ edist (x : X) (y x) + edist (y x') (x' : X) := by
            rw [hyy]; exact edist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
            rw [edist_comm (y x')]; exact ENNReal.add_lt_add (hy x) (hy x')
        _ = ε := ENNReal.add_halves ε
    exact (hs x.property x'.property fun h ↦ hne (Subtype.ext h)).not_gt hlt
  have : Countable s := hinj.countable
  exact s.countable_coe_iff.1 this

end Metric

namespace Multiset

/-- If a real function `d` takes a nonpositive value and a value exceeding `n * δ` on a multiset of
at most `n + 1` points, then for some `k < n` it takes no value in `(k * δ, (k + 1) * δ]`. -/
private theorem exists_forall_lt_imp_lt {X : Type*} {s : Multiset X} {d : X → ℝ} {a b : X}
    (ha : a ∈ s) (hb : b ∈ s) {n : ℕ} (hn : card s ≤ n + 1) {δ : ℝ} (hδ : 0 ≤ δ) (hda : d a ≤ 0)
    (hdb : n * δ < d b) : ∃ k < n, ∀ x ∈ s, k * δ < d x → (k + 1) * δ < d x := by
  classical
  have : Nonempty X := ⟨a⟩
  by_contra! hcon
  choose! x hxs hlt hle using hcon
  have hmono {k l : ℕ} (hkl : k < l) : ((k : ℝ) + 1) * δ ≤ l * δ :=
    mul_le_mul_of_nonneg_right (mod_cast hkl) hδ
  have hne : a ≠ b := by
    rintro rfl
    exact (hdb.trans_le hda).not_ge (by positivity)
  -- the points `x k` are distinct, and differ from `a` and `b`
  have hcard : (Finset.range n).card ≤ ((s.toFinset.erase a).erase b).card := by
    refine Finset.card_le_card_of_injOn x (fun k hk ↦ ?_) fun k hk l hl hkl ↦ ?_
    · have hk := Finset.mem_range.1 hk
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, mem_toFinset,
        Set.mem_singleton_iff]
      refine ⟨⟨hxs k hk, fun h ↦ ?_⟩, fun h ↦ ?_⟩
      · exact ((h ▸ hlt k hk).trans_le hda).not_ge (by positivity)
      · exact (h ▸ (hle k hk).trans (hmono hk)).not_gt hdb
    · have hk := Finset.mem_range.1 hk
      have hl := Finset.mem_range.1 hl
      rcases lt_trichotomy k l with h | h | h
      · exact absurd (hkl ▸ hle k hk) ((hmono h).trans_lt (hlt l hl)).not_ge
      · exact h
      · exact absurd (hkl ▸ hlt k hk) ((hle l hl).trans (hmono h)).not_gt
  have h := toFinset_card_le s
  rw [Finset.card_range, Finset.card_erase_of_mem (by simp [hne.symm, hb]),
    Finset.card_erase_of_mem (by simpa using ha)] at hcard
  have := Finset.one_lt_card.2 ⟨a, mem_toFinset.2 ha, b, mem_toFinset.2 hb, hne⟩
  omega

/-- **Splitting a finite family of points at a gap.** If two points of a multiset `s` are further
apart than `(card s - 1) * δ`, then `s` is the sum of two parts, one containing each of them, with
every point of one part further than `δ` from every point of the other. Otherwise a chain of steps
of length at most `δ` through the points of `s` would join the two points. -/
theorem exists_eq_add_and_forall_lt_dist {X : Type*} [PseudoMetricSpace X] {s : Multiset X}
    {a b : X} (ha : a ∈ s) (hb : b ∈ s) {δ : ℝ} (hδ : 0 ≤ δ)
    (hab : ((card s : ℝ) - 1) * δ < dist a b) :
    ∃ A B, s = A + B ∧ a ∈ A ∧ b ∈ B ∧ ∀ x ∈ A, ∀ y ∈ B, δ < dist x y := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (card_pos_iff_exists_mem.2 ⟨a, ha⟩)
  rw [hn, Nat.cast_add_one, add_sub_cancel_right] at hab
  -- cut `s` where the distance to `a` skips an interval of length `δ`
  obtain ⟨k, hk, hgap⟩ := exists_forall_lt_imp_lt ha hb hn.le hδ (dist_self a).le hab
  obtain ⟨B, A, hs, hB, hA⟩ := exists_eq_add_forall_lt_and_forall_le s (dist a) ((k + 1) * δ)
  have hkn : ((k : ℝ) + 1) * δ ≤ n * δ := mul_le_mul_of_nonneg_right (mod_cast hk) hδ
  refine ⟨A, B, hs.trans (add_comm _ _), ?_, ?_, fun x hx y hy ↦ ?_⟩
  · refine (mem_add.1 (hs ▸ ha)).resolve_left fun h ↦ (hB a h).not_ge ?_
    rw [dist_self]
    positivity
  · exact (mem_add.1 (hs ▸ hb)).resolve_right fun h ↦ (hA b h).not_gt (hkn.trans_lt hab)
  · have hx' : dist a x ≤ k * δ := by
      by_contra! h
      exact (hA x hx).not_gt (hgap x (hs ▸ mem_add.2 (.inr hx)) h)
    linarith [hB y hy, dist_triangle a x y]

end Multiset
