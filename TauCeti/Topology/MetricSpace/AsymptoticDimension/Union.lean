/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticDimension.CoarseEmbedding

/-!
# The finite union theorem for asymptotic dimension

For subsets `s` and `t` of a pseudometric space, `asdim (s ∪ t) = max (asdim s) (asdim t)`, and
likewise for finitely many subsets. In contrast to covering dimension, no closedness is needed.

The heart of the matter is a statement at one scale, `Metric.HasDimZeroAtScale.exists_union`. If
points of `s` joined by a chain of steps of length at most `r` in `s` are at distance at most `D`,
then a chain of steps of length at most `r` in `s ∪ t` makes excursions of length at most `D + 2 r`
between its visits to `t`. The visits thus form a chain at scale `D + 2 r` in `t`. So `s ∪ t` has
dimension zero at scale `r` as soon as `t` has dimension zero at the larger scale `D + 2 r`.

## Main statements

* `Metric.HasDimZeroAtScale.exists_union`: the union theorem for dimension zero at a scale.
* `Metric.asdim_union`: `asdim (s ∪ t) = max (asdim s) (asdim t)`.
* `Metric.asdim_biUnion`, `Metric.asdim_iUnion`: the versions for finitely many subsets.

## References

* G. Bell and A. Dranishnikov, *Asymptotic dimension*, Topology Appl. 155 (2008), 1265–1296, the
  finite union theorem.
* G. Bell, *Asymptotic dimension*, Office Hour 11 of M. Clay and D. Margalit (eds.),
  *Office Hours with a Geometric Group Theorist*, Princeton University Press (2017), Project 7.
-/

public section

open Set Relation
open scoped NNReal

namespace Metric

variable {X : Type*} [PseudoMetricSpace X] {s t : Set X} {r : ℝ≥0} {n : ℕ}

/-- If `s` has dimension zero at scale `r`, there is a scale `R`, depending only on `s` and `r`,
such that `s ∪ t` has dimension zero at scale `r` for every `t` of dimension zero at scale `R`. -/
theorem HasDimZeroAtScale.exists_union (hs : HasDimZeroAtScale s r) :
    ∃ R : ℝ≥0, ∀ t : Set X, HasDimZeroAtScale t R → HasDimZeroAtScale (s ∪ t) r := by
  obtain ⟨D, hD⟩ := hasDimZeroAtScale_iff_reflTransGen.1 hs
  refine ⟨D + 2 * r, fun t ht ↦ ?_⟩
  obtain ⟨E, hE⟩ := hasDimZeroAtScale_iff_reflTransGen.1 ht
  refine hasDimZeroAtScale_iff_reflTransGen.2 ⟨E + 2 * D + 2 * r, fun x hx y hy hxy ↦ ?_⟩
  clear hy
  have hr := r.coe_nonneg
  have hD0 := D.coe_nonneg
  have hE0 := E.coe_nonneg
  set S : X → X → Prop := fun a b ↦ a ∈ s ∧ b ∈ s ∧ dist a b ≤ r
  set T : X → X → Prop := fun a b ↦ a ∈ t ∧ b ∈ t ∧ dist a b ≤ (D + 2 * r : ℝ≥0)
  -- Either the chain stays in `s`, or it first enters `t` at a point `p` near `x`; then its last
  -- visit `q` to `t` is joined to `p` in `t`, and the chain has since stayed in `s`.
  have key : (x ∈ s ∧ y ∈ s ∧ ReflTransGen S x y) ∨ ∃ p ∈ t, ∃ q ∈ t, dist x p ≤ D + r ∧
      ReflTransGen T p q ∧ (y = q ∨ ∃ a ∈ s, y ∈ s ∧ dist q a ≤ r ∧ ReflTransGen S a y) := by
    induction hxy with
    | refl =>
      refine hx.imp (fun hx ↦ ⟨hx, hx, .refl⟩) fun hx ↦ ⟨x, hx, x, hx, ?_, .refl, .inl rfl⟩
      rw [dist_self]
      positivity
    | @tail y z _ hyz ih =>
      obtain ⟨-, hz, hyz⟩ := hyz
      rcases ih with ⟨hxs, hy, hxy⟩ | ⟨p, hp, q, hq, hxp, hpq, rfl | ⟨a, ha, hy, hqa, hay⟩⟩
      · refine hz.imp (fun hz ↦ ⟨hxs, hz, hxy.tail ⟨hy, hz, hyz⟩⟩) fun hz ↦
          ⟨z, hz, z, hz, ?_, .refl, .inl rfl⟩
        linarith [dist_triangle x y z, hD x hxs y hy hxy]
      · refine .inr ⟨p, hp, ?_⟩
        rcases hz with hz | hz
        · exact ⟨y, hq, hxp, hpq, .inr ⟨z, hz, hz, hyz, .refl⟩⟩
        · refine ⟨z, hz, hxp, hpq.tail ⟨hq, hz, ?_⟩, .inl rfl⟩
          push_cast
          linarith
      · refine .inr ⟨p, hp, ?_⟩
        rcases hz with hz | hz
        · exact ⟨q, hq, hxp, hpq, .inr ⟨a, ha, hz, hqa, hay.tail ⟨hy, hz, hyz⟩⟩⟩
        · refine ⟨z, hz, hxp, hpq.tail ⟨hq, hz, ?_⟩, .inl rfl⟩
          push_cast
          linarith [dist_triangle4 q a y z, hD a ha y hy hay]
  push_cast
  rcases key with ⟨hxs, hy, hxy⟩ | ⟨p, hp, q, hq, hxp, hpq, rfl | ⟨a, ha, hy, hqa, hay⟩⟩
  · linarith [hD x hxs y hy hxy]
  · linarith [dist_triangle x p y, hE p hp y hq hpq]
  · linarith [dist_triangle4 x p q y, dist_triangle q a y, hE p hp q hq hpq, hD a ha y hy hay]

/-- A union of two subsets has asymptotic dimension at most `n` if both have. -/
theorem AsdimLE.union (hs : AsdimLE s n) (ht : AsdimLE t n) : AsdimLE ↥(s ∪ t) n := by
  refine asdimLE_coe_iff.2 fun r ↦ ?_
  obtain ⟨c, hc, hcr⟩ := asdimLE_coe_iff.1 hs r
  choose R hR using fun i ↦ (hcr i).exists_union
  obtain ⟨d, hd, hdR⟩ := asdimLE_coe_iff.1 ht (Finset.univ.sup R)
  refine ⟨fun i ↦ c i ∪ d i, ?_, fun i ↦
    hR i _ ((hdR i).anti (Finset.le_sup (f := R) (Finset.mem_univ i)))⟩
  rw [iUnion_union_distrib]
  exact union_subset_union hc hd

/-- A union of two subsets has asymptotic dimension at most `n` if and only if both have. -/
@[simp]
theorem asdimLE_union_iff : AsdimLE ↥(s ∪ t) n ↔ AsdimLE s n ∧ AsdimLE t n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.1.union h.2⟩
  simp only [← asdim_le_iff] at h ⊢
  exact ⟨(asdim_mono subset_union_left).trans h, (asdim_mono subset_union_right).trans h⟩

/-- **The finite union theorem.** The asymptotic dimension of the union of two subsets is the
larger of their asymptotic dimensions. -/
@[simp]
theorem asdim_union (s t : Set X) : asdim ↥(s ∪ t) = max (asdim s) (asdim t) := by
  refine le_antisymm ?_ (max_le (asdim_mono subset_union_left) (asdim_mono subset_union_right))
  rcases eq_or_ne (max (asdim s) (asdim t)) ⊤ with h | h
  · exact h ▸ le_top
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
    rw [← hn]
    have hs : AsdimLE s n := asdim_le_iff.1 ((le_max_left _ _).trans hn.ge)
    have ht : AsdimLE t n := asdim_le_iff.1 ((le_max_right _ _).trans hn.ge)
    exact asdim_le_iff.2 (hs.union ht)

/-- The asymptotic dimension of a union indexed by a finite set is the largest asymptotic
dimension of a member, and `0` for the empty union. -/
theorem asdim_biUnion {ι : Type*} {I : Set ι} (hI : I.Finite) (s : ι → Set X) :
    asdim ↥(⋃ i ∈ I, s i) = ⨆ i ∈ I, asdim (s i) := by
  induction I, hI using Set.Finite.induction_on with
  | empty => rw [biUnion_empty, asdim_eq_zero_of_boundedSpace, iSup_emptyset, bot_eq_zero]
  | insert _ _ ih => rw [biUnion_insert, asdim_union, ih, iSup_insert]

/-- The asymptotic dimension of a finite union is the largest asymptotic dimension of a member,
and `0` for the empty union. -/
@[simp]
theorem asdim_iUnion {ι : Type*} [Finite ι] (s : ι → Set X) :
    asdim ↥(⋃ i, s i) = ⨆ i, asdim (s i) := by
  rw [← biUnion_univ, asdim_biUnion finite_univ, iSup_univ]

end Metric
