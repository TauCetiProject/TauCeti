/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.LeastConcaveMajorant
public import TauCeti.Statistics.Samples.EmpiricalCdf
import Mathlib.Analysis.Convex.Deriv

/-!
# The Grenander estimator

Let `x : Fin n → ℝ` be a sample of positive numbers. The *Grenander estimator*
`TauCeti.grenander x` is the left derivative of the least concave majorant on `[0, ∞)` of the
empirical distribution function. This file proves that it is the maximum likelihood estimator of a
nonincreasing density: it is a nonincreasing probability density on `[0, ∞)`, constant between
consecutive observations, and it maximizes the likelihood `∏ f (x i)` among all nonincreasing
densities on `[0, ∞)`. The maximizer is unique at every `t > 0`; its value at `0` does not enter
the likelihood.

The proof compares likelihood ratios. For an ordered sample with nodes `y₀ = 0 ≤ y₁ ≤ ⋯ ≤ yₙ`, the
majorant is affine on every `[yₖ, yₖ₊₁]`, and its slope changes only at nodes where it touches the
empirical distribution function. A summation by parts then shows that `f (x i) / grenander x (x i)`
has sample mean at most `∫ f = 1` for a nonincreasing density `f`, and `r ≤ exp (r - 1)` gives the
inequality of the products, with equality only if all the ratios are `1`.

## Main definitions

* `TauCeti.grenander`: the Grenander estimator.

## Main results

* `TauCeti.antitoneOn_grenander`, `TauCeti.grenander_nonneg`, `TauCeti.integral_grenander`: it is a
  nonincreasing probability density.
* `TauCeti.grenander_eq_of_forall_notMem_Ico`: it is constant between observations.
* `TauCeti.sum_div_grenander_le`: the bound for the likelihood ratios.
* `TauCeti.eq_grenander_of_forall_eq`: a nonincreasing density is determined on `(0, ∞)` by having
  the values of the estimator at the observations.
* `TauCeti.grenander_isMaxLikelihood`, `TauCeti.grenander_isMaxLogLikelihood`: the estimator
  maximizes the likelihood, uniquely on `(0, ∞)`, and the log-likelihood.

The file is written for Tau Ceti with AI assistance (Claude). The maximum likelihood property is
`grenanderEstimator_isMaximumLikelihood` in `CKSD/Nonparametric/Density/Grenander.lean` of B.
Braams, `lean-CKSD`, without the uniqueness; the proof there also sums by parts over a grid of
observations.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Lemma 24.5.
* P. Groeneboom and G. Jongbloed, *Nonparametric Estimation under Shape Constraints*, Cambridge
  University Press, 2014, Lemma 2.2.
-/

public section

open MeasureTheory Set
open scoped Finset Interval Topology

namespace TauCeti

variable {n : ℕ} {x : Fin n → ℝ} {s t u : ℝ}

/-- The **Grenander estimator** of a nonincreasing density on `[0, ∞)`: the left derivative at
`t > 0` of the least concave majorant of the empirical distribution function, its right derivative
at `t = 0`, and `0` for `t < 0`. Only values of the majorant on `[0, ∞)` enter. -/
noncomputable def grenander (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then derivWithin (leastConcaveMajorant (empiricalCdf x)) (Iio t) t
  else if t = 0 then derivWithin (leastConcaveMajorant (empiricalCdf x)) (Ici 0) 0 else 0

/-- At `t > 0` the Grenander estimator is a left derivative. -/
theorem grenander_of_pos (x : Fin n → ℝ) (ht : 0 < t) :
    grenander x t = derivWithin (leastConcaveMajorant (empiricalCdf x)) (Iio t) t := by
  rw [grenander, ite_eq_left ht]

/-- At `0` the Grenander estimator is a right derivative. -/
theorem grenander_zero (x : Fin n → ℝ) :
    grenander x 0 = derivWithin (leastConcaveMajorant (empiricalCdf x)) (Ici 0) 0 := by
  simp [grenander]

/-- The Grenander estimator vanishes at negative arguments. -/
theorem grenander_of_neg (x : Fin n → ℝ) (ht : t < 0) : grenander x t = 0 := by
  simp [grenander, ht.not_gt, ht.ne]

/-- The Grenander estimator does not depend on the order of the observations. -/
@[simp]
theorem grenander_comp_equiv {m : ℕ} (e : Fin m ≃ Fin n) (x : Fin n → ℝ) :
    grenander (x ∘ e) = grenander x := by
  ext t
  simp only [grenander, empiricalCdf_comp_equiv]

/-! ### The least concave majorant of the empirical distribution function -/

/-- The empirical distribution function has an affine majorant. -/
private theorem exists_affine_empiricalCdf_le (x : Fin n → ℝ) :
    ∃ a b : ℝ, ∀ s, 0 ≤ s → empiricalCdf x s ≤ a + b * s :=
  ⟨1, 0, fun s _ ↦ by simpa using empiricalCdf_le_one x s⟩

/-- The majorant is at most `1`. -/
private theorem majorant_le_one (x : Fin n → ℝ) (ht : 0 ≤ t) :
    leastConcaveMajorant (empiricalCdf x) t ≤ 1 := by
  simpa using leastConcaveMajorant_le (a := 1) (b := 0)
    (fun s _ ↦ by simpa using empiricalCdf_le_one x s) ht

/-- The majorant is `1` from the largest observation on. -/
private theorem majorant_eq_one (hn : 0 < n) (ht : 0 ≤ t) (h : ∀ i, x i ≤ t) :
    leastConcaveMajorant (empiricalCdf x) t = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (majorant_le_one x ht).antisymm ?_
  rw [← empiricalCdf_eq_one_iff.2 h]
  exact le_leastConcaveMajorant (exists_affine_empiricalCdf_le x) ht

/-- No observation lies between `0` and some `w ∈ (0, t]`. -/
private theorem exists_first_gap (x : Fin n → ℝ) (ht : 0 < t) :
    ∃ w, 0 < w ∧ w ≤ t ∧ ∀ i, x i < w → x i ≤ 0 := by
  have h : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ i, x i < w → x i ≤ 0 := by
    refine Filter.eventually_all.2 fun i ↦ ?_
    rcases le_or_gt (x i) 0 with h | h
    · exact .of_forall fun _ _ ↦ h
    · filter_upwards [Ioo_mem_nhdsGT h] with w hw hi
      exact absurd hi hw.2.not_gt
  obtain ⟨w, hw, hwt⟩ := (h.and (Ioo_mem_nhdsGT ht)).exists
  exact ⟨w, hwt.1, hwt.2.le, hw⟩

/-- The majorant vanishes at `0` for a positive sample. -/
private theorem majorant_zero (hx : ∀ i, 0 < x i) :
    leastConcaveMajorant (empiricalCdf x) 0 = 0 := by
  obtain ⟨m, hm, -, hgap⟩ := exists_first_gap x one_pos
  have hxm (i : Fin n) : m ≤ x i := not_lt.1 fun h ↦ (hx i).not_ge (hgap i h)
  refine le_antisymm ?_ ((empiricalCdf_nonneg x 0).trans
    (le_leastConcaveMajorant (exists_affine_empiricalCdf_le x) le_rfl))
  refine (leastConcaveMajorant_le (a := 0) (b := m⁻¹) (fun s hs ↦ ?_) le_rfl).trans_eq (by simp)
  rcases lt_or_ge s m with h | h
  · rw [empiricalCdf_eq_zero_iff.2 fun i ↦ h.trans_le (hxm i)]
    positivity
  · refine (empiricalCdf_le_one x s).trans ?_
    rw [zero_add, inv_mul_eq_div]
    exact (one_le_div hm).2 h

/-- The majorant is less than `1` before the largest observation. -/
private theorem majorant_lt_one (ht : 0 ≤ t) {j : Fin n} (hj : t < x j) :
    leastConcaveMajorant (empiricalCdf x) t < 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast j.pos
  have : Nonempty (Fin n) := ⟨j⟩
  have hM : 0 < x j := ht.trans_lt hj
  refine (leastConcaveMajorant_le (a := 1 - (n : ℝ)⁻¹) (b := (n : ℝ)⁻¹ * (x j)⁻¹)
    (fun s hs ↦ ?_) ht).trans_lt ?_
  · rcases lt_or_ge s (x j) with h | h
    · have hcard : (#{i | x i ≤ s} : ℝ) + 1 ≤ n := by
        have h1 : #{i | x i ≤ s} < Fintype.card (Fin n) := by
          refine (Finset.card_le_univ _).lt_of_ne fun h' ↦ ?_
          rw [Finset.card_eq_iff_eq_univ, Finset.filter_eq_self] at h'
          exact (h' j (Finset.mem_univ j)).not_gt h
        rw [Fintype.card_fin] at h1
        exact_mod_cast h1
      rw [empiricalCdf_eq_card_filter_div, Fintype.card_fin]
      calc (#{i | x i ≤ s} : ℝ) / n ≤ (n - 1) / n := by gcongr; linarith
        _ = 1 - (n : ℝ)⁻¹ := by field_simp
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · refine (empiricalCdf_le_one x s).trans ?_
      have h1 : 1 ≤ (x j)⁻¹ * s := by rwa [inv_mul_eq_div, one_le_div hM]
      nlinarith [mul_le_mul_of_nonneg_left h1 (inv_pos.2 hn).le]
  · have h1 : (x j)⁻¹ * t < 1 := by rwa [inv_mul_eq_div, div_lt_one hM]
    nlinarith [mul_lt_mul_of_pos_left h1 (inv_pos.2 hn)]

/-- The empirical distribution function is constant between consecutive observations. -/
private theorem empiricalCdf_eq_of_gap (h : ∀ i, x i < t → x i ≤ u) {r : ℝ} (hr : r ∈ Ico u t) :
    empiricalCdf x r = empiricalCdf x u := by
  simp only [empiricalCdf_eq_card_filter_div]
  congr 3
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hi ↦ h i (hi.trans_lt hr.2), fun hi ↦ hi.trans hr.1⟩

/-- Before every `t > 0` there is a gap in the sample, which starts at `0` or an observation. -/
private theorem exists_gap (x : Fin n → ℝ) (ht : 0 < t) :
    ∃ u, 0 ≤ u ∧ u < t ∧ (∀ i, x i < t → x i ≤ u) ∧ (u = 0 ∨ ∃ i, u = x i) := by
  classical
  set S : Finset ℝ := insert 0 (({i | x i < t} : Finset (Fin n)).image x) with hS
  have hmem {s : ℝ} : s ∈ S ↔ s = 0 ∨ ∃ i, x i < t ∧ x i = s := by simp [hS]
  have hne : S.Nonempty := ⟨0, hmem.2 (Or.inl rfl)⟩
  refine ⟨S.max' hne, S.le_max' 0 (hmem.2 (Or.inl rfl)), (S.max'_lt_iff hne).2 fun s hs ↦ ?_,
    fun i hi ↦ S.le_max' _ (hmem.2 (Or.inr ⟨i, hi, rfl⟩)),
    (hmem.1 (S.max'_mem hne)).imp_right fun ⟨i, _, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  rcases hmem.1 hs with rfl | ⟨i, hi, rfl⟩
  exacts [ht, hi]

/-! ### The Grenander estimator as a step function -/

/-- Where the majorant is affine, the Grenander estimator is its slope. -/
private theorem grenander_eq_of_affine {a b w r : ℝ} (hu : 0 ≤ u)
    (h : ∀ s ∈ Icc u w, leastConcaveMajorant (empiricalCdf x) s = a + b * s) (hr : r ∈ Ioc u w) :
    grenander x r = b := by
  rw [grenander_of_pos x (hu.trans_lt hr.1)]
  have hd : HasDerivWithinAt (fun s ↦ a + b * s) b (Iio r) r := by
    simpa using ((hasDerivAt_id r).const_mul b).const_add a |>.hasDerivWithinAt
  refine (hd.congr_of_eventuallyEq ?_ (h r ⟨hr.1.le, hr.2⟩)).derivWithin (uniqueDiffWithinAt_Iio r)
  filter_upwards [Ioo_mem_nhdsLT hr.1] with s hs
  exact h s ⟨hs.1.le, hs.2.le.trans hr.2⟩

/-- Where the majorant is affine from `0` on, the Grenander estimator at `0` is its slope. -/
private theorem grenander_zero_eq_of_affine {a b w : ℝ} (hw : 0 < w)
    (h : ∀ s ∈ Icc 0 w, leastConcaveMajorant (empiricalCdf x) s = a + b * s) :
    grenander x 0 = b := by
  rw [grenander_zero]
  have hd : HasDerivWithinAt (fun s ↦ a + b * s) b (Ici 0) 0 := by
    simpa using ((hasDerivAt_id 0).const_mul b).const_add a |>.hasDerivWithinAt
  refine (hd.congr_of_eventuallyEq ?_ (h 0 ⟨le_rfl, hw.le⟩)).derivWithin
    (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici)
  filter_upwards [Ico_mem_nhdsGE hw] with s hs
  exact h s ⟨hs.1, hs.2.le⟩

/-- The majorant is affine on a gap in the sample. -/
private theorem exists_affine_majorant_of_gap (hu : 0 ≤ u) (hut : u ≤ t)
    (h : ∀ i, x i < t → x i ≤ u) :
    ∃ a b : ℝ, ∀ s ∈ Icc u t, leastConcaveMajorant (empiricalCdf x) s = a + b * s :=
  exists_affine_eqOn_leastConcaveMajorant_of_le hu
    (fun _ hs ↦ (empiricalCdf_eq_of_gap h hs).le) (monotone_empiricalCdf x hut)

/-- On a gap in the sample the majorant has the slope given by the Grenander estimator. -/
private theorem majorant_sub_eq_of_gap (hu : 0 ≤ u) (hut : u ≤ t) (h : ∀ i, x i < t → x i ≤ u) :
    leastConcaveMajorant (empiricalCdf x) t - leastConcaveMajorant (empiricalCdf x) u =
      grenander x t * (t - u) := by
  rcases hut.eq_or_lt with rfl | hut
  · simp
  obtain ⟨a, b, hab⟩ := exists_affine_majorant_of_gap hu hut.le h
  rw [grenander_eq_of_affine hu hab ⟨hut, le_rfl⟩, hab t ⟨hut.le, le_rfl⟩, hab u ⟨le_rfl, hut.le⟩]
  ring

/-- **The Grenander estimator is constant between observations**: it takes the same value at `s` and
`t`, `0 ≤ s ≤ t`, if there is no observation in `[s, t)`. -/
theorem grenander_eq_of_forall_notMem_Ico (hs : 0 ≤ s) (hst : s ≤ t) (h : ∀ i, x i ∉ Ico s t) :
    grenander x s = grenander x t := by
  rcases hst.eq_or_lt with rfl | hst
  · rfl
  rcases hs.eq_or_lt with rfl | hs
  · obtain ⟨a, b, hab⟩ := exists_affine_majorant_of_gap (x := x) le_rfl hst.le fun i hi ↦
      (not_le.1 fun hi0 ↦ h i ⟨hi0, hi⟩).le
    rw [grenander_zero_eq_of_affine hst hab, grenander_eq_of_affine le_rfl hab ⟨hst, le_rfl⟩]
  obtain ⟨u, hu, hut, hgap, hux⟩ := exists_gap x (hs.trans hst)
  have hus : u < s := by
    rcases hux with rfl | ⟨i, rfl⟩
    · exact hs
    · exact not_le.1 fun hsi ↦ h i ⟨hsi, hut⟩
  obtain ⟨a, b, hab⟩ := exists_affine_majorant_of_gap hu hut.le hgap
  rw [grenander_eq_of_affine hu hab ⟨hus, hst.le⟩, grenander_eq_of_affine hu hab ⟨hut, le_rfl⟩]

/-- The Grenander estimator takes the same value at `t` and at the end `w` of the gap after `t` if
the majorant does not touch the empirical distribution function at `t`. -/
private theorem grenander_eq_of_lt_majorant {w : ℝ} (ht : 0 < t) (htw : t ≤ w)
    (h : ∀ i, x i < w → x i ≤ t)
    (hlt : empiricalCdf x t < leastConcaveMajorant (empiricalCdf x) t) :
    grenander x t = grenander x w := by
  rcases htw.eq_or_lt with rfl | htw
  · rfl
  obtain ⟨u, hu, hut, hgap, -⟩ := exists_gap x ht
  obtain ⟨a, b, hab⟩ := exists_affine_eqOn_leastConcaveMajorant hu hut.le
    (fun _ hs ↦ (empiricalCdf_eq_of_gap hgap hs).le)
    (fun _ hs ↦ (empiricalCdf_eq_of_gap h hs).le.trans (le_max_right _ _))
    (monotone_empiricalCdf x (hut.trans htw).le) (monotone_empiricalCdf x htw.le) (Or.inr hlt)
  rw [grenander_eq_of_affine hu hab ⟨hut, htw.le⟩,
    grenander_eq_of_affine hu hab ⟨hut.trans htw, le_rfl⟩]

/-- The Grenander estimator is nonincreasing on `[0, ∞)`. -/
theorem antitoneOn_grenander (x : Fin n → ℝ) : AntitoneOn (grenander x) (Ici 0) := by
  have hpos {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : grenander x t ≤ grenander x s := by
    have h := (concaveOn_leastConcaveMajorant (empiricalCdf x)).neg.monotoneOn_leftDeriv
      (a := s) (b := t) (by simpa using hs) (by simpa using hs.trans_le hst) hst
    have hd (r : ℝ) : derivWithin (-leastConcaveMajorant (empiricalCdf x)) (Iio r) r =
        -derivWithin (leastConcaveMajorant (empiricalCdf x)) (Iio r) r := derivWithin.neg
    simp only [hd, neg_le_neg_iff] at h
    rwa [grenander_of_pos x hs, grenander_of_pos x (hs.trans_le hst)]
  intro s hs t _ hst
  rcases (mem_Ici.1 hs).eq_or_lt with rfl | hs
  · rcases hst.eq_or_lt with rfl | ht
    · rfl
    obtain ⟨w, hw, hwt, hgap⟩ := exists_first_gap x ht
    obtain ⟨a, b, hab⟩ := exists_affine_majorant_of_gap le_rfl hw.le hgap
    rw [grenander_zero_eq_of_affine hw hab, ← grenander_eq_of_affine le_rfl hab ⟨hw, le_rfl⟩]
    exact hpos hw hwt
  · exact hpos hs hst

/-- The Grenander estimator vanishes beyond the largest observation. -/
theorem grenander_eq_zero_of_forall_lt (h : ∀ i, x i < t) : grenander x t = 0 := by
  rcases lt_or_ge t 0 with ht | ht0
  · exact grenander_of_neg x ht
  wlog ht : 0 < t generalizing t
  · obtain rfl := ht0.antisymm (not_lt.1 ht)
    rw [grenander_eq_of_forall_notMem_Ico le_rfl zero_le_one fun i hi ↦ (h i).not_ge hi.1]
    exact this (fun i ↦ (h i).trans one_pos) zero_le_one one_pos
  obtain ⟨u, hu, hut, hgap, -⟩ := exists_gap x ht
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 (s : ℝ) (hs : 0 ≤ s) : leastConcaveMajorant (empiricalCdf x) s = 0 := by
      refine le_antisymm ?_ ((empiricalCdf_nonneg x s).trans
        (le_leastConcaveMajorant (exists_affine_empiricalCdf_le x) hs))
      simpa using leastConcaveMajorant_le (F := empiricalCdf x) (a := 0) (b := 0) (by simp) hs
    have h1 := majorant_sub_eq_of_gap hu hut.le hgap
    rw [h0 t ht.le, h0 u hu, sub_self, eq_comm, mul_eq_zero] at h1
    exact h1.resolve_right (sub_pos.2 hut).ne'
  · have h1 := majorant_sub_eq_of_gap hu hut.le hgap
    rw [majorant_eq_one hn ht.le fun i ↦ (h i).le, majorant_eq_one hn hu fun i ↦ hgap i (h i),
      sub_self, eq_comm, mul_eq_zero] at h1
    exact h1.resolve_right (sub_pos.2 hut).ne'

/-- The Grenander estimator is nonnegative. -/
theorem grenander_nonneg (x : Fin n → ℝ) (t : ℝ) : 0 ≤ grenander x t := by
  rcases lt_or_ge t 0 with ht | ht
  · exact (grenander_of_neg x ht).ge
  obtain ⟨M, hM⟩ := (finite_range x).bddAbove
  have hlt : t < max t M + 1 := (le_max_left t M).trans_lt (lt_add_one _)
  rw [← grenander_eq_zero_of_forall_lt fun i ↦
    ((hM (mem_range_self i)).trans (le_max_right t M)).trans_lt (lt_add_one _)]
  exact antitoneOn_grenander x ht (ht.trans hlt.le) hlt.le

/-- The Grenander estimator is positive on `[0, x j]` for every positive observation `x j`. -/
theorem grenander_pos (ht : 0 ≤ t) {j : Fin n} (hj : 0 < x j) (htj : t ≤ x j) :
    0 < grenander x t := by
  have : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨k, hk⟩ := Finite.exists_max x
  have hxk := hj.trans_le (hk j)
  refine lt_of_lt_of_le ?_ (antitoneOn_grenander x ht hxk.le (htj.trans (hk j)))
  obtain ⟨u, hu, hut, hgap, -⟩ := exists_gap x hxk
  have h1 := majorant_sub_eq_of_gap hu hut.le hgap
  rw [majorant_eq_one j.pos hxk.le hk] at h1
  have h2 := majorant_lt_one hu hut
  exact pos_of_mul_pos_left (h1 ▸ sub_pos.2 h2) (sub_pos.2 hut).le

/-! ### Ordered samples -/

/-- The nodes `0, x 0, …, x (n - 1)` of an ordered sample, extended by `0`. -/
private noncomputable def node (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : 0 < k ∧ k ≤ n then x ⟨k - 1, by omega⟩ else 0

/-- The first node is `0`. -/
private theorem node_zero (x : Fin n → ℝ) : node x 0 = 0 := by
  simp [node]

/-- The node with index `k + 1` is the observation `x k`. -/
private theorem node_succ (x : Fin n → ℝ) {k : ℕ} (hk : k < n) : node x (k + 1) = x ⟨k, hk⟩ := by
  simp [node, hk]

/-- The nodes of a positive sample are nonnegative. -/
private theorem node_nonneg (hx : ∀ i, 0 < x i) (k : ℕ) : 0 ≤ node x k := by
  rw [node]
  split_ifs
  exacts [(hx _).le, le_rfl]

/-- The nodes of a positive ordered sample increase. -/
private theorem node_le_node_succ (hx : ∀ i, 0 < x i) (hmono : Monotone x) {k : ℕ} (hk : k < n) :
    node x k ≤ node x (k + 1) := by
  rcases k with _ | k
  · exact (node_zero x).trans_le (node_nonneg hx _)
  · rw [node_succ x hk, node_succ x (by omega)]
    exact hmono (by simp)

/-- The last node is the largest observation. -/
private theorem le_node_last (hmono : Monotone x) (i : Fin n) : x i ≤ node x n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt i.isLt)
  rw [node_succ x m.lt_succ_self]
  exact hmono (Fin.le_last i)

/-- There is no observation between consecutive nodes. -/
private theorem node_gap (hmono : Monotone x) {k : ℕ} (hk : k < n) (i : Fin n)
    (hi : x i < node x (k + 1)) : x i ≤ node x k := by
  rw [node_succ x hk] at hi
  have hik : (i : ℕ) < k := not_le.1 fun h ↦ hi.not_ge (hmono (Fin.mk_le_of_le_val h))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hik)
  rw [node_succ x (by omega)]
  exact hmono (Fin.le_def.2 (Nat.lt_succ_iff.1 hik))

/-- At the node with index `k` the empirical distribution function is at least `k / n`. -/
private theorem div_le_empiricalCdf_node (hmono : Monotone x) {k : ℕ} (hk : k ≤ n) :
    (k : ℝ) / n ≤ empiricalCdf x (node x k) := by
  rw [empiricalCdf_eq_card_filter_div, Fintype.card_fin]
  gcongr
  calc k = #{i : Fin n | (i : ℕ) < k} := by rw [Fin.card_filter_val_lt, min_eq_right hk]
    _ ≤ _ := Finset.card_le_card fun i hi ↦ by
      have hik : (i : ℕ) < k := by simpa using hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hik)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [node_succ x (by omega)]
      exact hmono (Fin.le_def.2 (Nat.lt_succ_iff.1 hik))

/-- At the node with index `k` the empirical distribution function is at most `k / n`, if the next
node is larger. -/
private theorem empiricalCdf_node_le (hmono : Monotone x) {k : ℕ} (hk : k < n)
    (h : node x k < node x (k + 1)) : empiricalCdf x (node x k) ≤ (k : ℝ) / n := by
  rw [empiricalCdf_eq_card_filter_div, Fintype.card_fin]
  gcongr
  calc #{i | x i ≤ node x k} ≤ #{i : Fin n | (i : ℕ) < k} := Finset.card_le_card fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [node_succ x hk] at h
        exact not_le.1 fun hki ↦ (hi.trans_lt h).not_ge (hmono (Fin.mk_le_of_le_val hki))
    _ = k := by rw [Fin.card_filter_val_lt, min_eq_right hk.le]

/-- The lower Riemann sum of a nonincreasing function over the nodes. -/
private theorem sum_mul_sub_node_le_integral (hx : ∀ i, 0 < x i) (hmono : Monotone x) {f : ℝ → ℝ}
    (hf : AntitoneOn f (Ici 0)) :
    ∑ k ∈ Finset.range n, f (node x (k + 1)) * (node x (k + 1) - node x k) ≤
      ∫ t in 0..node x n, f t := by
  have hint {k : ℕ} (hk : k < n) : IntervalIntegrable f volume (node x k) (node x (k + 1)) :=
    (hf.mono (uIcc_of_le (node_le_node_succ hx hmono hk) ▸
      Icc_subset_Ici_self.trans (Ici_subset_Ici.2 (node_nonneg hx k)))).intervalIntegrable
  rw [← node_zero x,
    ← intervalIntegral.sum_integral_adjacent_intervals (a := node x) fun k hk ↦ hint hk]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk := Finset.mem_range.1 hk
  have hle := node_le_node_succ hx hmono hk
  calc f (node x (k + 1)) * (node x (k + 1) - node x k)
      = ∫ _ in node x k..node x (k + 1), f (node x (k + 1)) := by simp [mul_comm]
    _ ≤ _ := intervalIntegral.integral_mono_on hle (by simp) (hint hk) fun t ht ↦
      hf ((node_nonneg hx k).trans ht.1) (node_nonneg hx _) ht.2

/-- **Summation by parts.** If `d ≥ 0`, `d 0 = 0` and `e` does not increase at an index where `d` is
not `0`, then `∑ (d (k + 1) - d k) e k` is bounded below by its last boundary term. -/
private theorem mul_le_sum_sub_mul {d e : ℕ → ℝ} (h0 : d 0 = 0) {K : ℕ}
    (h : ∀ k < K, 0 ≤ d (k + 1) * (e k - e (k + 1))) :
    d (K + 1) * e K ≤ ∑ k ∈ Finset.range (K + 1), (d (k + 1) - d k) * e k := by
  induction K with
  | zero => simp [h0]
  | succ K ih =>
    rw [Finset.sum_range_succ]
    linarith [ih fun k hk ↦ h k (by omega), h K (by omega)]

/-- The Grenander estimator takes the same value at two consecutive nodes if the majorant does not
touch at the first one. -/
private theorem grenander_node_eq_of_lt (hx : ∀ i, 0 < x i) (hmono : Monotone x) {k : ℕ}
    (hk : k + 1 < n)
    (h : ((k + 1 : ℕ) : ℝ) / n < leastConcaveMajorant (empiricalCdf x) (node x (k + 1))) :
    grenander x (node x (k + 1)) = grenander x (node x (k + 1 + 1)) := by
  have hle := node_le_node_succ hx hmono hk
  rcases hle.eq_or_lt with h' | h'
  · rw [← h']
  · refine grenander_eq_of_lt_majorant ?_ hle (node_gap hmono hk)
      ((empiricalCdf_node_le hmono hk h').trans_lt h)
    rw [node_succ x (by omega)]
    exact hx _

/-- The likelihood ratio of a nonincreasing function against the Grenander estimator has sample mean
at most the integral of the function: the ordered case. -/
private theorem sum_div_grenander_le_of_monotone (hn : 0 < n) (hx : ∀ i, 0 < x i)
    (hmono : Monotone x) {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 0)) :
    ∑ i, f (x i) / grenander x (x i) ≤ n * ∫ t in 0..node x n, f t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set y := node x with hy
  set G := leastConcaveMajorant (empiricalCdf x)
  set d : ℕ → ℝ := fun k ↦ G (y k) - k / n with hd
  set e : ℕ → ℝ := fun k ↦ f (y (k + 1)) / grenander x (y (k + 1)) with he
  have hpos {k : ℕ} (hk : k < n) : 0 < grenander x (y (k + 1)) := by
    rw [hy, node_succ x hk]
    exact grenander_pos (hx _).le (hx _) le_rfl
  have hd0 : d 0 = 0 := by simp [hd, hy, node_zero, G, majorant_zero hx]
  have hdnonneg {k : ℕ} (hk : k ≤ n) : 0 ≤ d k := sub_nonneg.2
    ((div_le_empiricalCdf_node hmono hk).trans
      (le_leastConcaveMajorant (exists_affine_empiricalCdf_le x) (node_nonneg hx k)))
  -- The slope of the majorant changes only at nodes where it touches.
  have hstep (k : ℕ) (hk : k < n - 1) : 0 ≤ d (k + 1) * (e k - e (k + 1)) := by
    have hk2 : k + 1 < n := by omega
    rcases (hdnonneg hk2.le).eq_or_lt with h | h
    · rw [← h, zero_mul]
    simp only [he, hy, grenander_node_eq_of_lt hx hmono hk2 (sub_pos.1 h), ← sub_div]
    exact mul_nonneg h.le (div_nonneg (sub_nonneg.2 (hf (node_nonneg hx _) (node_nonneg hx _)
      (node_le_node_succ hx hmono hk2))) (hpos hk2).le)
  have habel := mul_le_sum_sub_mul hd0 hstep
  rw [Nat.sub_add_cancel hn] at habel
  have hdn : d n = 0 := by
    simp only [hd, G, hy, majorant_eq_one hn (node_nonneg hx n) (le_node_last hmono),
      div_self hn'.ne', sub_self]
  have hterm : ∀ k ∈ Finset.range n, (n : ℝ)⁻¹ * e k =
      f (y (k + 1)) * (y (k + 1) - y k) - (d (k + 1) - d k) * e k := by
    intro k hk
    have hk := Finset.mem_range.1 hk
    have hG : G (y (k + 1)) - G (y k) = grenander x (y (k + 1)) * (y (k + 1) - y k) :=
      majorant_sub_eq_of_gap (node_nonneg hx k) (node_le_node_succ hx hmono hk) (node_gap hmono hk)
    have hce : grenander x (y (k + 1)) * e k = f (y (k + 1)) := mul_div_cancel₀ _ (hpos hk).ne'
    have hdk : d (k + 1) - d k = grenander x (y (k + 1)) * (y (k + 1) - y k) - (n : ℝ)⁻¹ := by
      rw [← hG]
      simp only [hd]
      push_cast
      ring
    rw [hdk]
    linear_combination (y (k + 1) - y k) * hce
  have hsum : ∑ i, f (x i) / grenander x (x i) = ∑ k ∈ Finset.range n, e k := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hy, node_succ x i.isLt]
  have h := (Finset.sum_congr rfl hterm).trans_le ((Finset.sum_sub_distrib _ _).trans_le
    (sub_le_sub (sum_mul_sub_node_le_integral hx hmono hf) habel))
  rwa [hdn, zero_mul, sub_zero, ← Finset.mul_sum, inv_mul_le_iff₀ hn', ← hsum] at h

/-- The integral of the Grenander estimator up to the last node, for an ordered sample. -/
private theorem integral_grenander_of_monotone (hn : 0 < n) (hx : ∀ i, 0 < x i)
    (hmono : Monotone x) : ∫ t in 0..node x n, grenander x t = 1 := by
  have hae {k : ℕ} (hk : k < n) : EqOn (grenander x) (fun _ ↦ grenander x (node x (k + 1)))
      (Ι (node x k) (node x (k + 1))) := by
    intro t ht
    rw [uIoc_of_le (node_le_node_succ hx hmono hk)] at ht
    exact grenander_eq_of_forall_notMem_Ico ((node_nonneg hx k).trans ht.1.le) ht.2 fun i hi ↦
      ((node_gap hmono hk i hi.2).trans_lt ht.1).not_ge hi.1
  have hint {k : ℕ} (hk : k < n) :
      IntervalIntegrable (grenander x) volume (node x k) (node x (k + 1)) :=
    (intervalIntegrable_const (c := grenander x (node x (k + 1)))).congr fun t ht ↦ (hae hk ht).symm
  rw [← node_zero x,
    ← intervalIntegral.sum_integral_adjacent_intervals (a := node x) fun k hk ↦ hint hk]
  have hterm : ∀ k ∈ Finset.range n, ∫ t in node x k..node x (k + 1), grenander x t =
      leastConcaveMajorant (empiricalCdf x) (node x (k + 1)) -
        leastConcaveMajorant (empiricalCdf x) (node x k) := by
    intro k hk
    have hk := Finset.mem_range.1 hk
    rw [majorant_sub_eq_of_gap (node_nonneg hx k) (node_le_node_succ hx hmono hk)
      (node_gap hmono hk), intervalIntegral.integral_congr_ae (.of_forall fun t ht ↦ hae hk ht)]
    simp [mul_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub fun k ↦
    leastConcaveMajorant (empiricalCdf x) (node x k), node_zero, majorant_zero hx, sub_zero]
  exact majorant_eq_one hn (node_nonneg hx n) (le_node_last hmono)

/-! ### Maximum likelihood -/

/-- **The Grenander estimator is a density**: it has integral `1` for a nonempty positive sample. -/
theorem integral_grenander (hn : 0 < n) (hx : ∀ i, 0 < x i) :
    ∫ t in Ioi 0, grenander x t = 1 := by
  have hmono := Tuple.monotone_sort x
  have hx' (i : Fin n) : 0 < (x ∘ Tuple.sort x) i := hx _
  rw [← integral_grenander_of_monotone hn hx' hmono, grenander_comp_equiv,
    intervalIntegral.integral_of_le (node_nonneg hx' n)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun t ht ↦ ?_
  have hlt : node (x ∘ Tuple.sort x) n < t := not_le.1 fun h ↦ ht.2 ⟨ht.1, h⟩
  rw [← grenander_comp_equiv (Tuple.sort x)]
  exact grenander_eq_zero_of_forall_lt fun i ↦ (le_node_last hmono i).trans_lt hlt

/-- An integrable function that does not increase on `[0, ∞)` is nonnegative there. -/
private theorem nonneg_of_antitoneOn_of_integrableOn {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 0))
    (hfi : IntegrableOn f (Ioi 0)) (ht : 0 ≤ t) : 0 ≤ f t := by
  by_contra! hlt
  have h : IntegrableOn (fun _ ↦ f t) (Ioi t) :=
    Integrable.mono (hfi.mono_set (Ioi_subset_Ioi ht)) aestronglyMeasurable_const
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs ↦ by
        have hs : f s ≤ f t := hf ht (ht.trans (le_of_lt hs)) (le_of_lt hs)
        rw [Real.norm_of_nonpos hlt.le, Real.norm_of_nonpos (hs.trans hlt.le)]
        exact neg_le_neg hs))
  simp [integrableOn_const_iff, hlt.ne] at h

/-- The likelihood ratios of an integrable function that does not increase on `[0, ∞)` against the
Grenander estimator have sample mean at most the integral of the function. -/
theorem sum_div_grenander_le (hx : ∀ i, 0 < x i) {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 0))
    (hfi : IntegrableOn f (Ioi 0)) :
    ∑ i, f (x i) / grenander x (x i) ≤ n * ∫ t in Ioi 0, f t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hx' (i : Fin n) : 0 < (x ∘ Tuple.sort x) i := hx _
  have h := sum_div_grenander_le_of_monotone hn hx' (Tuple.monotone_sort x) hf
  rw [grenander_comp_equiv, intervalIntegral.integral_of_le (node_nonneg hx' n)] at h
  rw [← Equiv.sum_comp (Tuple.sort x)]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ n.cast_nonneg)
  exact setIntegral_mono_set hfi ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun _ ht ↦
    nonneg_of_antitoneOn_of_integrableOn hf hfi (le_of_lt ht)))
    (.of_forall fun _ ht ↦ Ioc_subset_Ioi_self ht)

/-- Nonnegative numbers with sum at most their number have product at most `1`, with equality only
if all are `1`. -/
private theorem prod_le_one_of_sum_le_card {ι : Type*} [Fintype ι] {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    (h : ∑ i, r i ≤ Fintype.card ι) : ∏ i, r i ≤ 1 ∧ (∏ i, r i = 1 → ∀ i, r i = 1) := by
  constructor
  · calc ∏ i, r i ≤ ∏ i, Real.exp (r i - 1) := Finset.prod_le_prod₀ (fun i _ ↦ hr i) fun i _ ↦ by
          linarith [Real.add_one_le_exp (r i - 1)]
      _ = Real.exp (∑ i, r i - Fintype.card ι) := by simp [← Real.exp_sum]
      _ ≤ 1 := Real.exp_le_one_iff.2 (sub_nonpos.2 h)
  · intro h1 i
    have hpos (i : ι) : 0 < r i := (hr i).lt_of_ne' fun h0 ↦ by
      simp [Finset.prod_eq_zero (Finset.mem_univ i) h0] at h1
    have hlog : ∑ i, Real.log (r i) = 0 := by
      rw [← Real.log_prod fun i _ ↦ (hpos i).ne', h1, Real.log_one]
    have hterm (i : ι) : 0 ≤ r i - 1 - Real.log (r i) :=
      sub_nonneg.2 (Real.log_le_sub_one_of_pos (hpos i))
    have hsum : ∑ i, (r i - 1 - Real.log (r i)) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun i _ ↦ hterm i)
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hlog]
      simpa using h
    by_contra hne
    exact (Real.log_lt_sub_one_of_pos (hpos i) hne).ne'
      (sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm i).1 hsum i
        (Finset.mem_univ i)))

/-- A density that does not increase on `[0, ∞)` and takes the values of the Grenander estimator at
the observations is the Grenander estimator on `(0, ∞)`. -/
theorem eq_grenander_of_forall_eq (hn : 0 < n) (hx : ∀ i, 0 < x i) {f : ℝ → ℝ}
    (hf : AntitoneOn f (Ici 0)) (hf1 : ∫ t in Ioi 0, f t = 1)
    (h : ∀ i, f (x i) = grenander x (x i)) (ht : 0 < t) : f t = grenander x t := by
  have hfi : IntegrableOn f (Ioi 0) := .of_integral_ne_zero (by rw [hf1]; exact one_ne_zero)
  -- `f` is at least the estimator, which is constant up to the next observation.
  have hle {t : ℝ} (ht : 0 < t) : grenander x t ≤ f t := by
    by_cases hlt : ∀ i, x i < t
    · exact (grenander_eq_zero_of_forall_lt hlt).trans_le
        (nonneg_of_antitoneOn_of_integrableOn hf hfi ht.le)
    push Not at hlt
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image ({i | t ≤ x i} : Finset (Fin n)) x
      (by simpa [Finset.Nonempty] using hlt)
    have hi : t ≤ x i := by simpa using hi
    rw [grenander_eq_of_forall_notMem_Ico ht.le hi fun j hj ↦
      (hmin j (by simpa using hj.1)).not_gt hj.2, ← h i]
    exact hf ht.le (hx i).le hi
  have hae : grenander x =ᵐ[volume.restrict (Ioi 0)] f :=
    (integral_eq_iff_of_ae_le
      (.of_integral_ne_zero (by rw [integral_grenander hn hx]; exact one_ne_zero))
      hfi ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun _ ↦ hle))).1
      ((integral_grenander hn hx).trans hf1.symm)
  -- They agree at some point `s < t` of the interval on which the estimator is constant.
  obtain ⟨u, hu, hut, hgap, -⟩ := exists_gap x ht
  have : (ae (volume.restrict (Ioo u t))).NeBot := ae_restrict_neBot.2 (by simp [hut])
  have hsub : Ioo u t ⊆ Ioi 0 := Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hu)
  obtain ⟨s, hs, hsu⟩ := ((ae_restrict_of_ae_restrict_of_subset hsub hae).and
    (ae_restrict_mem measurableSet_Ioo)).exists
  have hs0 : 0 < s := hu.trans_lt hsu.1
  refine le_antisymm ?_ (hle ht)
  rw [← grenander_eq_of_forall_notMem_Ico hs0.le hsu.2.le fun i hi ↦
    ((hgap i hi.2).trans_lt hsu.1).not_ge hi.1, hs]
  exact hf hs0.le ht.le hsu.2.le

/-- **The Grenander estimator is the maximum likelihood estimator of a nonincreasing density.**
For a nonempty sample `x` of positive numbers, `grenander x` is a nonincreasing probability
density on `[0, ∞)`, constant between consecutive observations, and it maximizes the likelihood
`∏ f (x i)` among the functions `f` that do not increase on `[0, ∞)` and have integral `1` there.
Such an `f` is nonnegative. A maximizer agrees with `grenander x` at every `t > 0`. -/
theorem grenander_isMaxLikelihood (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    AntitoneOn (grenander x) (Ici 0) ∧ (∀ t, 0 ≤ grenander x t) ∧
      ∫ t in Ioi 0, grenander x t = 1 ∧
      (∀ s t, 0 ≤ s → s ≤ t → (∀ i, x i ∉ Ico s t) → grenander x s = grenander x t) ∧
      ∀ f : ℝ → ℝ, AntitoneOn f (Ici 0) → ∫ t in Ioi 0, f t = 1 →
        ∏ i, f (x i) ≤ ∏ i, grenander x (x i) ∧
        (∏ i, f (x i) = ∏ i, grenander x (x i) → ∀ t, 0 < t → f t = grenander x t) := by
  refine ⟨antitoneOn_grenander x, grenander_nonneg x, integral_grenander hn hx,
    fun s t hs hst h ↦ grenander_eq_of_forall_notMem_Ico hs hst h, fun f hf hf1 ↦ ?_⟩
  have hfi : IntegrableOn f (Ioi 0) := .of_integral_ne_zero (by rw [hf1]; exact one_ne_zero)
  have hpos (i : Fin n) : 0 < grenander x (x i) := grenander_pos (hx i).le (hx i) le_rfl
  have hprod : 0 < ∏ i, grenander x (x i) := Finset.prod_pos fun i _ ↦ hpos i
  have hsum := sum_div_grenander_le hx hf hfi
  rw [hf1, mul_one] at hsum
  have h := prod_le_one_of_sum_le_card (fun i ↦ div_nonneg
    (nonneg_of_antitoneOn_of_integrableOn hf hfi (hx i).le) (hpos i).le)
    (by simpa using hsum)
  rw [Finset.prod_div_distrib, div_le_one hprod, div_eq_one_iff_eq hprod.ne'] at h
  exact ⟨h.1, fun heq t ht ↦ eq_grenander_of_forall_eq hn hx hf hf1
    (fun i ↦ (div_eq_one_iff_eq (hpos i).ne').1 (h.2 heq i)) ht⟩

/-- **Log-likelihood form.** The Grenander estimator is positive at every observation, and it
maximizes `∑ log f (x i)` among the nonincreasing densities on `[0, ∞)` that are positive at every
observation. Without positivity the convention `log 0 = 0` would give another problem: for the
sample `(1, 3)` a density that vanishes on `[1, ∞)` has the value `0`, more than
`log (1/2) + log (1/4)`. -/
theorem grenander_isMaxLogLikelihood (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    (∀ i, 0 < grenander x (x i)) ∧
      ∀ f : ℝ → ℝ, AntitoneOn f (Ici 0) → ∫ t in Ioi 0, f t = 1 →
        (∀ i, 0 < f (x i)) →
          ∑ i, Real.log (f (x i)) ≤ ∑ i, Real.log (grenander x (x i)) := by
  have hpos (i : Fin n) : 0 < grenander x (x i) := grenander_pos (hx i).le (hx i) le_rfl
  refine ⟨hpos, fun f hf hf1 hfx ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← Real.log_prod fun i _ ↦ (hfx i).ne', ← Real.log_prod fun i _ ↦ (hpos i).ne']
  exact Real.log_le_log (Finset.prod_pos fun i _ ↦ hfx i)
    ((grenander_isMaxLikelihood hn x hx).2.2.2.2 f hf hf1).1

end TauCeti
