/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.CodedTree
public import TauCeti.Topology.MetricSpace.RealTree.Star
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Topology.Order.IntermediateValue.Unimodal

/-!
# Segments and stars as coded trees

Let `g` be a continuous function on `I = [0, 1]`, and `T_g` the tree coded by `g`, with the
projection `p_g : I → T_g` and the root `p_g(0)`.

If `g` goes up on `[0, m]` and then down on `[m, 1]`, then `T_g` is a segment: `p_g(s)` is
determined by its height `g s`, and the heights fill the interval from the smaller of `g 0` and
`g 1` to `g m`. When `g 0 ≤ g 1`, the root is an end of this segment.

If `[0, 1]` is cut at times `0 = r 0 ≤ ⋯ ≤ r k = 1` at which `g` takes the value `g 0`, and `g` goes
up and then down between any two consecutive ones, then `T_g` is a star with `k` arms, rooted at its
centre. The arm `i` is coded by `g` on `[r i, r (i + 1)]`, and its length `ℓ i` is the largest value
of `g - g 0` there. A piece on which `g` is constant gives an arm of length `0`, reduced to the
centre. The function `g` need not be strictly monotone: it may be constant on some intervals, in
particular around its maxima.

So a function that returns to its starting value between its bumps codes a tree that can branch at
the root only.

## Main statements

* `MonotoneOn.exists_isometryEquiv_codedTree_Icc_of_antitoneOn`: a unimodal function codes a
  segment.
* `TauCeti.CodedTree.exists_isometryEquiv_starTree`: finitely many unimodal pieces, put one after
  the other, code a star tree.

## References

* J.-F. Le Gall, *Random trees and applications*, Probability Surveys 2 (2005), 245–311, §2.2,
  p. 272, for coded trees.
-/

public section

open Set unitInterval
open scoped NNReal

namespace TauCeti.CodedTree

variable {g : C(I, ℝ)}

/-- **A unimodal function codes a segment.** If `g` is monotone on `[0, m]` and antitone on
`[m, 1]`, then `T_g` is isometric to the interval `[min (g 0) (g 1), g m]`, and `p_g(s)` is the
point `g s` of this interval. So the root is the point `g 0`, an end of the interval when
`g 0 ≤ g 1`. -/
theorem _root_.MonotoneOn.exists_isometryEquiv_codedTree_Icc_of_antitoneOn {m : I}
    (hmono : MonotoneOn g (Iic m)) (hanti : AntitoneOn g (Ici m)) :
    ∃ e : CodedTree g ≃ᵢ Icc (min (g 0) (g 1)) (g m), ∀ s, (e (proj g s) : ℝ) = g s := by
  have hmono' : MonotoneOn g (Icc 0 m) := hmono.mono Icc_subset_Iic_self
  have hanti' : AntitoneOn g (Icc m 1) := hanti.mono Icc_subset_Ici_self
  have himage := g.continuous.continuousOn.image_Icc_of_monotoneOn_of_antitoneOn nonneg' le_one'
    hmono' hanti'
  have hI (s : I) : s ∈ Icc 0 1 := ⟨nonneg', le_one'⟩
  have hsurj : Function.Surjective fun s ↦
      (⟨g s, himage.subset (mem_image_of_mem g (hI s))⟩ : Icc (min (g 0) (g 1)) (g m)) :=
    fun ⟨x, hx⟩ ↦ by
      obtain ⟨s, -, hs⟩ := himage.superset hx
      exact ⟨s, Subtype.ext hs⟩
  refine ⟨isometryEquiv g _ (fun s t ↦ ?_) hsurj, fun s ↦ by rw [isometryEquiv_proj]⟩
  rw [hmono'.codingDist_eq_abs_sub_of_antitoneOn hanti' (hI s) (hI t), Subtype.dist_eq,
    Real.dist_eq]

/-- **Consecutive unimodal pieces code a star.** Let `0 = r 0 ≤ ⋯ ≤ r k = 1` be times at which `g`
takes the value `g 0`, and suppose that `g` is monotone on `[r i, m i]` and antitone on
`[m i, r (i + 1)]` for each `i < k`. Then `T_g` is isometric to the star tree with `k` arms of
lengths `ℓ i = g (m i) - g 0`. The root is sent to the centre and, for `s` in the piece
`[r i, r (i + 1)]`, the point `p_g(s)` is sent to the point of the arm `i` at distance `g s - g 0`
from the centre. An arm has length `0` when `g` is constant on its piece. The hypotheses
`r 0 = 0` and `r k = 1` force `k ≥ 1`. -/
theorem exists_isometryEquiv_starTree {k : ℕ} {r : Fin (k + 1) → I} {m : Fin k → I}
    {ℓ : Fin k → ℝ≥0} (h0 : r 0 = 0) (h1 : r (Fin.last k) = 1) (hr : ∀ j, g (r j) = g 0)
    (hm : ∀ i, m i ∈ Icc (r i.castSucc) (r i.succ))
    (hmono : ∀ i, MonotoneOn g (Icc (r i.castSucc) (m i)))
    (hanti : ∀ i, AntitoneOn g (Icc (m i) (r i.succ))) (hℓ : ∀ i, (ℓ i : ℝ) = g (m i) - g 0) :
    ∃ e : CodedTree g ≃ᵢ StarTree ℓ, e (root g) = .center ℓ ∧
      ∀ i, ∀ s ∈ Icc (r i.castSucc) (r i.succ), ∃ h : g s - g 0 ∈ Icc (0 : ℝ) (ℓ i),
        e (proj g s) = .arm i ⟨g s - g 0, h⟩ := by
  have himage (i : Fin k) : g '' Icc (r i.castSucc) (r i.succ) = Icc (g 0) (g (m i)) := by
    rw [g.continuous.continuousOn.image_Icc_of_monotoneOn_of_antitoneOn (hm i).1 (hm i).2 (hmono i)
      (hanti i), hr, hr, min_self]
  have hmem {i : Fin k} {s : I} (hs : s ∈ Icc (r i.castSucc) (r i.succ)) :
      g s - g 0 ∈ Icc (0 : ℝ) (ℓ i) := by
    simpa [hℓ] using (himage i).subset (mem_image_of_mem g hs)
  -- every time `s` belongs to a piece `c s`
  choose c hc using fun s : I ↦ exists_mem_Icc_castSucc_succ_of_map_zero_of_map_last
    zero_ne_one h0 h1 (x := s) ⟨nonneg', le_one'⟩
  -- two different pieces are separated by a time at which `g` takes its smallest value `g 0`
  have hsep {i j : Fin k} (hij : i ≠ j) {s t : I} (hs : s ∈ Icc (r i.castSucc) (r i.succ))
      (ht : t ∈ Icc (r j.castSucc) (r j.succ)) : ∃ u ∈ uIcc s t, g u = g 0 := by
    have hmonor : Monotone r := Fin.monotone_iff_le_succ.2 fun i ↦ (hm i).1.trans (hm i).2
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨_, Icc_subset_uIcc ⟨hs.2, (hmonor (Fin.succ_le_castSucc_iff.2 h)).trans ht.1⟩, hr _⟩
    · exact ⟨_, Icc_subset_uIcc' ⟨ht.2, (hmonor (Fin.succ_le_castSucc_iff.2 h)).trans hs.1⟩, hr _⟩
  let P (s : I) : StarTree ℓ := .arm (c s) ⟨g s - g 0, hmem (hc s)⟩
  have hP {i : Fin k} {s : I} (hs : s ∈ Icc (r i.castSucc) (r i.succ)) :
      P s = .arm i ⟨g s - g 0, hmem hs⟩ := by
    by_cases h : c s = i
    · subst h
      rfl
    -- a time in two pieces is sent to the centre
    obtain ⟨u, hu, hgu⟩ := hsep h (hc s) hs
    rw [uIcc_self, mem_singleton_iff] at hu
    have hs0 : g s - g 0 = 0 := by rw [← hu, hgu, sub_self]
    exact (StarTree.arm_eq_center_iff.2 hs0).trans (StarTree.arm_eq_center_iff.2 hs0).symm
  have hdist (s t : I) : codingDist g s t = dist (P s) (P t) := by
    by_cases h : c s = c t
    · have ht : t ∈ Icc (r (c s).castSucc) (r (c s).succ) := h ▸ hc t
      rw [(hmono _).codingDist_eq_abs_sub_of_antitoneOn (hanti _) (hc s) ht, hP ht,
        StarTree.dist_arm_arm, sub_sub_sub_cancel_right]
    obtain ⟨u, hu, hgu⟩ := hsep h (hc s) (hc t)
    have hmin : IsMinOn g (uIcc s t) u :=
      isMinOn_iff.2 fun v _ ↦ hgu ▸ sub_nonneg.1 (hmem (hc v)).1
    rw [codingDist_def, hmin.codingMin_eq hu, StarTree.dist_arm_arm_of_ne h, hgu]
    ring
  have hsurj : Function.Surjective P := fun x ↦ by
    have : Nonempty (Fin k) := ⟨c 0⟩
    obtain ⟨i, ⟨x, hx⟩, rfl⟩ := StarTree.exists_arm_eq x
    obtain ⟨s, hs, hgs⟩ : x + g 0 ∈ g '' Icc (r i.castSucc) (r i.succ) := by
      simpa [himage, hℓ, le_sub_iff_add_le] using hx
    exact ⟨s, by simp only [hP hs, hgs, add_sub_cancel_right]⟩
  exact ⟨isometryEquiv g P hdist hsurj,
    (isometryEquiv_root ..).trans (StarTree.arm_eq_center_iff.2 (sub_self _)),
    fun i s hs ↦ ⟨hmem hs, (isometryEquiv_proj ..).trans (hP hs)⟩⟩

end TauCeti.CodedTree
