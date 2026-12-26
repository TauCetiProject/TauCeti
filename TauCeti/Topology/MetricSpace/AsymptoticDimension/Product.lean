/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import TauCeti.Topology.MetricSpace.AsymptoticDimension.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ENat.BigOperators
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Topology.MetricSpace.AsymptoticDimension.Kolmogorov

/-!
# Asymptotic dimension of products

The asymptotic dimension of a product is at most the sum of the asymptotic dimensions of the
factors. Products carry the maximum of the distances of the coordinates.

Colouring a product by pairs of colours only gives the bound `(m + 1) * (n + 1) - 1` for factors
of asymptotic dimension at most `m` and `n`. The bound `m + n` uses the Kolmogorov form,
`Metric.asdimLE_iff_encard_notMem_le`, with the same `m + n + 1` colours for both factors: a point
is missed by at most `m` of them in the first coordinate and by at most `n` in the second, so
some colour contains both coordinates.

## Main statements

* `Metric.HasDimZeroAtScale.prod`, `Metric.HasDimZeroAtScale.pi`: a finite product of sets of
  dimension zero at scale `r` has dimension zero at scale `r`.
* `Metric.asdim_prod_le`: `asdim (X × Y) ≤ asdim X + asdim Y`.
* `Metric.asdim_pi_le`: `asdim (∀ i, X i) ≤ ∑ i, asdim (X i)` for finitely many spaces.

## References

* G. Bell and A. Dranishnikov, *Asymptotic dimension*, Topology Appl. 155 (2008), 1265–1296.
* N. Brodskiy, J. Dydak, M. Levin and A. Mitra, *A Hurewicz theorem for the Assouad–Nagata
  dimension*, J. London Math. Soc. 77 (2008), 741–756, §2.
* G. Bell, *Asymptotic dimension*, Office Hour 11 of M. Clay and D. Margalit (eds.),
  *Office Hours with a Geometric Group Theorist*, Princeton University Press (2017).
-/

public section

open Set
open scoped NNReal

namespace Metric

section Prod

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {r : ℝ≥0} {m n : ℕ}

/-- The product of two sets of dimension zero at scale `r` has dimension zero at scale `r`. -/
theorem HasDimZeroAtScale.prod {s : Set X} {t : Set Y} (hs : HasDimZeroAtScale s r)
    (ht : HasDimZeroAtScale t r) : HasDimZeroAtScale (s ×ˢ t) r := by
  obtain ⟨D, 𝒰, hcov, hD, hdisj⟩ := hasDimZeroAtScale_iff.1 hs
  obtain ⟨E, 𝒱, hcov', hE, hdisj'⟩ := hasDimZeroAtScale_iff.1 ht
  refine hasDimZeroAtScale_iff.2 ⟨max D E, image2 (· ×ˢ ·) 𝒰 𝒱, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨U, hU, hxU⟩ := hcov hx
    obtain ⟨V, hV, hyV⟩ := hcov' hy
    exact ⟨_, mem_image2_of_mem hU hV, hxU, hyV⟩
  · rintro _ ⟨U, hU, V, hV, rfl⟩ p hp q hq
    exact max_le_max (hD U hU _ hp.1 _ hq.1) (hE V hV _ hp.2 _ hq.2)
  · rintro _ ⟨U, hU, V, hV, rfl⟩ _ ⟨U', hU', V', hV', rfl⟩ hne p hp q hq
    rw [Prod.dist_eq, lt_max_iff]
    by_cases hUU' : U = U'
    · refine .inr (hdisj' hV hV' ?_ _ hp.2 _ hq.2)
      rintro rfl
      exact hne (by rw [hUU'])
    · exact .inl (hdisj hU hU' hUU' _ hp.1 _ hq.1)

/-- If `X` and `Y` have asymptotic dimension at most `m` and `n`, then `X × Y` has asymptotic
dimension at most `m + n`. -/
theorem AsdimLE.prod (hX : AsdimLE X m) (hY : AsdimLE Y n) : AsdimLE (X × Y) (m + n) := by
  refine (asdimLE_iff_encard_notMem_le (ι := Fin (m + n + 1)) (by simp)).2 fun r ↦ ?_
  obtain ⟨s, hs, hs'⟩ := hX.exists_encard_notMem_le (Fin (m + n + 1)) r
  obtain ⟨t, ht, ht'⟩ := hY.exists_encard_notMem_le (Fin (m + n + 1)) r
  refine ⟨fun i ↦ s i ×ˢ t i, fun i ↦ (hs i).prod (ht i), fun p ↦ ?_⟩
  have : {i | p ∉ s i ×ˢ t i} = {i | p.1 ∉ s i} ∪ {i | p.2 ∉ t i} := by
    ext i
    simp only [mem_prod, mem_ofPred_eq, mem_union, not_and_or]
  rw [this, Nat.cast_add]
  exact (encard_union_le _ _).trans (add_le_add (hs' _) (ht' _))

/-- **Product theorem.** The asymptotic dimension of a product is at most the sum of the
asymptotic dimensions of the factors. -/
theorem asdim_prod_le : asdim (X × Y) ≤ asdim X + asdim Y := by
  obtain hX | hX := eq_or_ne (asdim X) ⊤
  · simp [hX]
  obtain hY | hY := eq_or_ne (asdim Y) ⊤
  · simp [hY]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hX
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hY
  rw [← hm, ← hn]
  exact_mod_cast ((asdim_le_iff.1 hm.ge).prod (asdim_le_iff.1 hn.ge)).asdim_le

end Prod

section Pi

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] {r : ℝ≥0}

/-- A finite product of sets of dimension zero at scale `r` has dimension zero at scale `r`. -/
theorem HasDimZeroAtScale.pi {s : ∀ i, Set (X i)} (hs : ∀ i, HasDimZeroAtScale (s i) r) :
    HasDimZeroAtScale (univ.pi s) r := by
  obtain ⟨D, 𝒰, hcov, hD, hdisj⟩ := forall_hasDimZeroAtScale_iff.1 hs
  refine hasDimZeroAtScale_iff.2 ⟨D, univ.pi '' {U | ∀ i, U i ∈ 𝒰 i}, ?_, ?_, ?_⟩
  · intro x hx
    choose U hU hxU using fun i ↦ hcov i (hx i (mem_univ i))
    exact ⟨_, mem_image_of_mem _ hU, fun i _ ↦ hxU i⟩
  · rintro _ ⟨U, hU, rfl⟩ x hx y hy
    refine (dist_pi_le_iff NNReal.zero_le_coe).2 fun i ↦ ?_
    exact hD i (U i) (hU i) _ (hx i (mem_univ i)) _ (hy i (mem_univ i))
  · rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ hne x hx y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne_of_apply_ne _ hne)
    exact (hdisj i (hU i) (hV i) hi _ (hx i (mem_univ i)) _ (hy i (mem_univ i))).trans_le
      (dist_le_pi_dist x y i)

/-- If the finitely many spaces `X i` have asymptotic dimension at most `n i`, then their product
has asymptotic dimension at most `∑ i, n i`. -/
theorem AsdimLE.pi {n : ι → ℕ} (h : ∀ i, AsdimLE (X i) (n i)) :
    AsdimLE (∀ i, X i) (∑ i, n i) := by
  refine (asdimLE_iff_encard_notMem_le (ι := Fin (∑ i, n i + 1)) (by simp)).2 fun r ↦ ?_
  choose s hs hcard using fun i ↦ (h i).exists_encard_notMem_le (Fin (∑ i, n i + 1)) r
  refine ⟨fun j ↦ univ.pi fun i ↦ s i j, fun j ↦ .pi fun i ↦ hs i j, fun x ↦ ?_⟩
  have : {j | x ∉ univ.pi fun i ↦ s i j} = ⋃ i, {j | x i ∉ s i j} := by
    ext j
    simp
  rw [this, Nat.cast_sum]
  exact (encard_iUnion_le_of_fintype _).trans (Finset.sum_le_sum fun i _ ↦ hcard i (x i))

/-- The asymptotic dimension of a finite product is at most the sum of the asymptotic dimensions
of the factors. -/
theorem asdim_pi_le : asdim (∀ i, X i) ≤ ∑ i, asdim (X i) := by
  by_cases h : ∃ i, asdim (X i) = ⊤
  · exact le_top.trans_eq (ENat.sum_eq_top.2 (by simpa using h)).symm
  push Not at h
  choose n hn using fun i ↦ ENat.ne_top_iff_exists.1 (h i)
  simp_rw [← hn, ← Nat.cast_sum]
  exact (AsdimLE.pi fun i ↦ asdim_le_iff.1 (hn i).ge).asdim_le

end Pi

end Metric
