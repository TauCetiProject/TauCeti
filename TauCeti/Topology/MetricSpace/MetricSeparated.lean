/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.MetricSeparated
public import Mathlib.Topology.Bases
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.Combinatorics.Pigeonhole.DisjointSets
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
each other (`Multiset.exists_eq_add_and_forall_lt_dist`): for `0 ≤ δ`, if two of its points are
further apart than `(n - 1) * δ`, where `n` is the number of distinct points, then there is a
partition separating them with the parts at distance greater than `δ`.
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

/-- **Splitting a finite family of points at a gap.** Let `0 ≤ δ`. If two points of a multiset `s`
are further apart than `(n - 1) * δ`, where `n` is the number of distinct points of `s`, then `s` is
the sum of two parts, one containing each of them, with every point of one part further than `δ`
from every point of the other. Otherwise a chain of steps of length at most `δ` through the points
of `s` would join the two points. -/
theorem exists_eq_add_and_forall_lt_dist {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {s : Multiset X} {a b : X} (ha : a ∈ s) (hb : b ∈ s) {δ : ℝ} (hδ : 0 ≤ δ)
    (hab : ((s.toFinset.card : ℝ) - 1) * δ < dist a b) :
    ∃ A B, s = A + B ∧ a ∈ A ∧ b ∈ B ∧ ∀ x ∈ A, ∀ y ∈ B, δ < dist x y := by
  have ha' := mem_toFinset.2 ha
  have hcard : 1 ≤ (s.toFinset.card : ℝ) := mod_cast Finset.card_pos.2 ⟨a, ha'⟩
  have hba : b ≠ a := by
    rintro rfl
    exact hab.not_ge ((dist_self b).trans_le (mul_nonneg (sub_nonneg.2 hcard) hδ))
  -- cut where the distance to `a` skips an interval `(k * δ, (k + 1) * δ]`
  have hmono : Monotone fun k : ℕ ↦ (k : ℝ) * δ := fun _ _ h ↦ by dsimp only; gcongr
  obtain ⟨k, hk, hgap⟩ := Finset.exists_mem_forall_notMem_of_card_lt
    (S := (s.toFinset.erase a).erase b) (T := Finset.range (s.toFinset.card - 1))
    (by
      rw [Finset.card_range, ← Finset.card_erase_of_mem ha']
      exact Finset.card_erase_lt_of_mem (Finset.mem_erase.2 ⟨hba, mem_toFinset.2 hb⟩))
    (I := fun k ↦ dist a ⁻¹' Set.Ioc (k * δ) ((k + 1 : ℕ) * δ)) fun _ _ _ _ h ↦
      (Monotone.pairwise_disjoint_on_Ioc_succ hmono h).preimage (dist a)
  rw [Finset.mem_range, Nat.lt_sub_iff_add_lt] at hk
  have hk' : (k : ℝ) + 1 ≤ s.toFinset.card - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hk
  simp only [Nat.cast_add_one, Set.mem_preimage, Set.mem_Ioc, not_and, not_le, Finset.mem_erase,
    mem_toFinset] at hgap
  have hkb : ((k : ℝ) + 1) * δ < dist a b := hab.trans_le' (by gcongr)
  obtain ⟨B, A, hs, hB, hA⟩ := exists_eq_add_forall_lt_and_forall_le s (dist a) ((k + 1) * δ)
  have ha0 : dist a a ≤ k * δ := (dist_self a).trans_le (by positivity)
  refine ⟨A, B, hs.trans (add_comm _ _), ?_, ?_, fun x hx y hy ↦ ?_⟩
  · refine (mem_add.1 (hs ▸ ha)).resolve_left fun h ↦ (hB a h).not_ge (ha0.trans ?_)
    gcongr
    simp
  · exact (mem_add.1 (hs ▸ hb)).resolve_right fun h ↦ (hA b h).not_gt hkb
  · have hx' : dist a x ≤ k * δ := by
      by_contra! h
      have hxa : x ≠ a := by
        rintro rfl
        exact h.not_ge ha0
      have hxb : x ≠ b := by
        rintro rfl
        exact (hA _ hx).not_gt hkb
      exact (hA x hx).not_gt (hgap x ⟨hxb, hxa, hs ▸ mem_add.2 (.inr hx)⟩ h)
    linarith [hB y hy, dist_triangle a x y]

end Multiset
