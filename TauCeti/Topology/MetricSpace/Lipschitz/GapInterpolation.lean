/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Affine.Convex
import TauCeti.Topology.Order.Interval.Gap

/-!
# Lipschitz interpolation across gaps

Adjoining the actual endpoint values of a function preserves an increment bound
from a nonempty subset of an interval. Filling the gaps of closed data by chords
then gives an interpolant with the same Lipschitz constant.

This construction follows the slice argument of Gray and Morris, *When Is a Function
That Satisfies the Cauchy–Riemann Equations Analytic?*, Amer. Math. Monthly 85 (1978),
Appendix, Lemma 1, pp. 252–254.
-/

public section

open Set
open scoped NNReal

variable {a b : ℝ} {s : Set ℝ} {K : ℝ≥0}

/-- If the data meet the interval, bounds on increments from the data suffice
after adjoining both endpoints with their actual values. -/
theorem Set.Nonempty.lipschitzOnWith_insert_endpoints {X : Type*} [PseudoMetricSpace X]
    {f : ℝ → X} (hne : (s ∩ Icc a b).Nonempty)
    (hf : ∀ x ∈ s, ∀ y ∈ insert a (insert b s), dist (f x) (f y) ≤ K * dist x y) :
    LipschitzOnWith K f (insert a (insert b s)) := by
  obtain ⟨z, hz, haz, hzb⟩ := hne
  have hrev (x : ℝ) (hx : x ∈ insert a (insert b s)) (y : ℝ) (hy : y ∈ s) :
      dist (f x) (f y) ≤ K * dist x y := by
    rw [dist_comm, dist_comm x]
    exact hf y hy x hx
  have he : dist (f a) (f b) ≤ K * dist a b := by
    refine (dist_triangle _ (f z) _).trans ((add_le_add (hrev a (mem_insert _ _) z hz)
      (hf z hz b (mem_insert_of_mem _ (mem_insert _ _)))).trans_eq ?_)
    rw [← mul_add, (Wbtw.of_le_of_le haz hzb).dist_add_dist]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  by_cases hxs : x ∈ s
  · exact hf x hxs y hy
  by_cases hys : y ∈ s
  · exact hrev x hx y hys
  simp only [mem_insert_iff, hxs, hys, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp
  · exact he
  · rwa [dist_comm, dist_comm x]
  · simp

namespace Set

variable {x y : ℝ}

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : ℝ → E}

/-- Interpolate the data on `s` by chords. Intended on the interval spanned by a closed
set. The formula uses the supremum of data sites at or below the argument and the
infimum of those at or above it, including the usual totalized extrema outside the span. -/
noncomputable def gapInterpolate (s : Set ℝ) (f : ℝ → E) (x : ℝ) : E :=
  let l := sSup (s ∩ Iic x)
  let r := sInf (s ∩ Ici x)
  f l + (x - l) • slope f l r

/-- Evaluate the interpolant at an arbitrary point using the two order cuts. -/
theorem gapInterpolate_apply (s : Set ℝ) (f : ℝ → E) (x : ℝ) :
    s.gapInterpolate f x =
      let l := sSup (s ∩ Iic x)
      let r := sInf (s ∩ Ici x)
      f l + (x - l) • slope f l r := (rfl)

/-- Interpolation preserves each prescribed value. -/
@[simp] theorem gapInterpolate_of_mem (hx : x ∈ s) : s.gapInterpolate f x = f x := by
  have h : IsGreatest (s ∩ Iic x) x := ⟨⟨hx, le_rfl⟩, fun _ hy ↦ hy.2⟩
  simp [gapInterpolate_apply, h.csSup_eq]

/-- On a closed gap the interpolant is the affine function with the prescribed end values. -/
theorem gapInterpolate_eq_of_gap (ha : a ∈ s) (hb : b ∈ s)
    (hgap : ∀ z ∈ s, z ≤ a ∨ b ≤ z) (hx : x ∈ Icc a b) :
    s.gapInterpolate f x = f a + (x - a) • slope f a b := by
  rcases hx.1.eq_or_lt with rfl | hl
  · simp [ha]
  rcases hx.2.eq_or_lt with rfl | hr
  · simp [hb, sub_smul_slope]
  have h₁ : IsGreatest (s ∩ Iic x) a :=
    ⟨⟨ha, hl.le⟩, fun z hz ↦ (hgap z hz.1).resolve_right (not_le.mpr (lt_of_le_of_lt hz.2 hr))⟩
  have h₂ : IsLeast (s ∩ Ici x) b :=
    ⟨⟨hb, hr.le⟩, fun z hz ↦ (hgap z hz.1).resolve_left (not_le.mpr (hl.trans_le hz.2))⟩
  simp only [gapInterpolate_apply, h₁.csSup_eq, h₂.csInf_eq]

end Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

private theorem dist_gapInterpolate_le_of_gap (hf : LipschitzOnWith K f s)
    (ha : a ∈ s) (hb : b ∈ s) (hgap : ∀ z ∈ s, z ≤ a ∨ b ≤ z)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    dist (s.gapInterpolate f x) (s.gapInterpolate f y) ≤ K * dist x y := by
  have h : ‖slope f a b‖ ≤ K := by
    rcases eq_or_ne b a with rfl | hne
    · simp
    rw [slope_def_module, norm_smul, norm_inv]
    apply (inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr
    simpa only [dist_eq_norm, mul_comm (K : ℝ)] using hf.dist_le_mul b hb a ha
  simp only [gapInterpolate_eq_of_gap ha hb hgap hx, gapInterpolate_eq_of_gap ha hb hgap hy,
    dist_add_left]
  rw [dist_eq_norm, ← sub_smul, sub_sub_sub_cancel_right, norm_smul,
    dist_eq_norm, mul_comm (K : ℝ)]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

/-- Filling the gaps preserves the Lipschitz constant of the data. -/
theorem _root_.LipschitzOnWith.gapInterpolate (hf : LipschitzOnWith K f s)
    (hs : IsClosed s) (ha : a ∈ s) (hb : b ∈ s) :
    LipschitzOnWith K (s.gapInterpolate f) (Icc a b) := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x]
    exact this y hy x hx (le_of_not_ge hxy)
  obtain ⟨l, hl, r, hr, _, _, hxr, hgap⟩ := hs.exists_gap_of_mem_Icc ha hb hx
  by_cases hyr : y ≤ r
  · exact dist_gapInterpolate_le_of_gap hf hl hr hgap hxr ⟨hxr.1.trans hxy, hyr⟩
  -- Travel along the first chord, between two data sites, and along the last chord.
  obtain ⟨u, hu, v, hv, hru, _, hyv, hlast⟩ :=
    hs.exists_gap_of_mem_Icc hr hb (x := y) ⟨le_of_not_ge hyr, hy.2⟩
  have hmid : dist (s.gapInterpolate f r) (s.gapInterpolate f u) ≤ K * dist r u := by
    simpa only [gapInterpolate_of_mem hr, gapInterpolate_of_mem hu] using hf.dist_le_mul r hr u hu
  have h₁ := dist_gapInterpolate_le_of_gap hf hl hr hgap hxr (right_mem_Icc.mpr (hxr.1.trans hxr.2))
  have h₂ := dist_gapInterpolate_le_of_gap hf hu hv hlast (left_mem_Icc.mpr (hyv.1.trans hyv.2)) hyv
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add h₁ hmid) h₂).trans ?_)
  rw [← mul_add, ← mul_add, (Wbtw.of_le_of_le hxr.2 hru).dist_add_dist,
    (Wbtw.of_le_of_le (hxr.2.trans hru) hyv.1).dist_add_dist]

end Set
