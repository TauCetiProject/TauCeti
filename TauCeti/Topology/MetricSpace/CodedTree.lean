/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.GromovHausdorff
public import TauCeti.Topology.ContinuousMap.RunningInf
public import TauCeti.Topology.MetricSpace.Length
import Mathlib.Algebra.Order.Group.CompleteLattice
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval.OpenPos
import TauCeti.Order.Monotone.Unimodal
import TauCeti.Topology.ContinuousMap.Compact
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.MetricSpace.GromovHausdorff.Diameter
import TauCeti.Topology.MetricSpace.Length.Dyadic
import TauCeti.Topology.Order.IntermediateValue

/-!
# Trees coded by continuous functions

A continuous function `g : C(I, ℝ)` on `I = [0, 1]` codes a compact metric space `T_g`, the tree
coded by `g`. For `s, t ∈ I`, let `m_g(s, t)` be the minimum of `g` on the interval between `s`
and `t`, and put `d_g(s, t) = g s + g t - 2 m_g(s, t)`. This is a pseudometric on `I` for every
continuous `g`, and `T_g` is its separation quotient. The projection `p_g : I → T_g` is continuous
and onto, so `T_g` is compact; it carries the root `p_g(0)` and the mass measure, the image of
Lebesgue measure on `I` under `p_g`, which charges every nonempty open set of `T_g`.

The minima of `g` satisfy `m_g(s, u) ≥ min (m_g(s, t), m_g(t, u))`, with equality for `t` between
`s` and `u`, and a four-point inequality, from which `T_g` is shown to be a real tree in
`TauCeti.Topology.MetricSpace.RealTree.CodedTree`. Any two times `s, t` have a time `u` with
`d_g(s, u) = d_g(u, t) = d_g(s, t) / 2`: walking from the time of the larger of `g s` and `g t`
towards a time where `g` is smallest between them, `u` is where `g` has first descended by
`d_g(s, t) / 2`. So the compact space `T_g` is a geodesic space.

For two coding functions, `|d_g(s, t) - d_h(s, t)| ≤ 4 ‖g - h‖`, so the correspondence
`{(p_g t, p_h t)}` bounds the Gromov-Hausdorff distance of `T_g` and `T_h` by `2 ‖g - h‖`. Adding a
constant `c` to `g` does not change `d_g`, so `2 ‖g + c - h‖` is also a bound.

## Main definitions

* `TauCeti.codingMin g s t`: the minimum `m_g(s, t)` of `g` on `Set.uIcc s t`.
* `TauCeti.codingDist g s t`: `d_g(s, t) = g s + g t - 2 m_g(s, t)`.
* `TauCeti.CodingPseudo g`: the type `I` with the pseudometric `d_g`.
* `TauCeti.CodedTree g`: the tree `T_g` coded by `g`, the separation quotient of `CodingPseudo g`.
* `TauCeti.CodedTree.proj g`, `TauCeti.CodedTree.root g`, `TauCeti.CodedTree.mass g`: the
  projection `p_g`, the root `p_g(0)` and the mass measure, a probability measure.
* `TauCeti.CodedTree.lift g f hf`: the descent to `T_g` of a function `f` on `I` with `f s = f t`
  whenever `d_g(s, t) = 0`; `lift_proj` computes it on `p_g` and `lift_unique` makes it unique.
* `TauCeti.CodedTree.isometryEquiv g P hP hsurj`: the isometry of `T_g` onto a metric space `X`
  given by a map `P` of `I` onto `X` with `d_g(s, t) = dist (P s) (P t)`. It sends the mass measure
  to the image of Lebesgue measure under `P` (`measurePreserving_isometryEquiv`).

## Main statements

* `TauCeti.le_codingMin_iff`: `c ≤ m_g(s, t)` exactly when `c ≤ g` between `s` and `t`.
* `IsMinOn.codingMin_eq`: `m_g(s, t) = g r` when `g` is smallest between `s` and `t` at
  the time `r`.
* `TauCeti.codingMin_eq_min_of_mem_uIcc`: `m_g(s, u) = min (m_g(s, t), m_g(t, u))` for `t` between
  `s` and `u`.
* `TauCeti.min_codingMin_add_codingMin_le`: the four-point inequality
  `min (m_g(x, z) + m_g(y, w)) (m_g(x, w) + m_g(y, z)) ≤ m_g(x, y) + m_g(z, w)`.
* `TauCeti.exists_mem_uIcc_apply_eq_and_codingMin_eq`: every value `a` with `g r ≤ a ≤ g s` is a
  running minimum of `g` from `s` towards `r`.
* `TauCeti.codingDist_nonneg`, `TauCeti.codingDist_triangle`: `d_g ≥ 0` and the triangle
  inequality for `d_g`.
* `TauCeti.exists_codingDist_eq_half`: midpoints for `d_g`.
* `MonotoneOn.codingDist_eq_abs_sub_of_antitoneOn`: `d_g(s, t) = |g s - g t|` for `s` and `t` in
  an interval on which `g` goes up and then down.
* `TauCeti.codingDist_smul`, `TauCeti.iSup_codingDist_smul`: `d_{a g} = a d_g` for `a ≥ 0`, and the
  same for the largest values.
* `TauCeti.codingMin_add_const`, `TauCeti.codingDist_add_const`,
  `TauCeti.abs_codingMin_sub_codingMin_le`: `m_{g + c} = m_g + c` and `d_{g + c} = d_g` for a
  constant `c`, and `|m_g(s, t) - m_h(s, t)| ≤ ‖g - h‖`.
* `TauCeti.abs_codingDist_sub_codingDist_le`: `|d_g(s, t) - d_h(s, t)| ≤ 4 ‖g - h‖`.
* `Continuous.codingMin`, `Continuous.codingDist`: `m_g(s, t)` and `d_g(s, t)` are jointly
  continuous in `g`, `s` and `t`.
* `TauCeti.codingMin_interpolate`: the minima of a piecewise linear function between grid points.
* `TauCeti.codingDist_interpolate_of_mem_Icc`: `d_g` on a grid interval of a piecewise linear
  function.
* `TauCeti.codingDist_zero_one_eq_zero_iff`: `d_g(0, 1) = 0` exactly when `g` is smallest at `0`
  and `g 0 = g 1`.
* `TauCeti.codingMin_add_codingMin_eq_min_of_le`, `TauCeti.codingDist_add_codingDist_eq_max_of_le`:
  among the three pairings of four ordered times, the crossing one has the smallest sum of minima
  and the largest sum of distances.
* `TauCeti.CodedTree.proj_eq_proj_iff`: `p_g s = p_g t` exactly when `d_g(s, t) = 0`.
* `TauCeti.CodedTree.continuous_proj`: `p_g` is continuous; so `T_g` is compact.
* `TauCeti.CodedTree.dist_proj`: `dist (p_g s) (p_g t) = d_g(s, t)`.
* `TauCeti.CodedTree.dist_root_proj`: when `g` is smallest at `0`, the distance from the root to
  `p_g(s)` is `g s - g 0`; so the largest distance to the root is `max g - g 0`
  (`TauCeti.CodedTree.iSup_dist_root`).
* `TauCeti.CodedTree.diam_univ`: the diameter of `T_g` is the largest value of `d_g(s, t)`, and it
  is attained at some `s ≤ t` (`TauCeti.CodedTree.exists_le_codingDist_eq_diam`).
* `TauCeti.CodedTree.instIsGeodesicSpace`: `T_g` is a geodesic space.
* `TauCeti.CodedTree.isOpenPosMeasure_mass`: the mass measure charges every nonempty open set, so
  its support is all of `T_g` (`MeasureTheory.Measure.support_eq_univ`).
* `TauCeti.ghDist_codedTree_le`: `d_GH(T_g, T_h) ≤ 2 ‖g - h‖`, for the distance without roots. So
  the diameter of `T_g` is a `4`-Lipschitz function of `g`
  (`TauCeti.lipschitzWith_iSup_codingDist`).
* `ContinuousMap.ghDist_codedTree_le_two_mul_norm_add_const_sub`: `d_GH(T_g, T_h) ≤ 2 ‖g + c - h‖`
  for every constant `c`.

## References

* J.-F. Le Gall, Random trees and applications, *Probability Surveys* 2 (2005), 245-311,
  §2.2, p. 272, and Lemma 2.4, p. 276.
* J.-F. Le Gall and G. Miermont, Scaling limits of random trees and planar maps, Clay
  Mathematics Proceedings 15 (2012), 155-211, arXiv:1101.4856v2, §3.2, pp. 16-17, Remark 3.4,
  p. 19, for the four-point inequality, and Corollary 3.7, p. 20.
* R. Abraham, J.-F. Delmas and P. Hoscheit, A note on the Gromov-Hausdorff-Prokhorov distance
  between (locally) compact metric measure spaces, *Electronic Journal of Probability* 18 (2013),
  no. 14, arXiv:1202.5464v1, p. 6.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  module `BGW.ContinuumTrees.CodingRealTree`, theorem `Coding.hasMidpoints`: an earlier
  formalization of midpoints for `d_g`, which finds them from a running interval minimum of `g`
  rather than from a first or last crossing of `g`. Its module `BGW.ContinuumTrees.CodingScaling`
  has the scaling of `d_g`, and its module `BGW.ContinuumTrees.CodingGH`, theorem
  `Coding.ghDist_le_two_mul_norm`, the bound `2 ‖g - h‖`.
-/

public noncomputable section

open Set MeasureTheory unitInterval

namespace TauCeti

/-! ### The minimum of a coding function and the pseudometric `d_g` -/

/-- `m_g(s, t)`: the minimum of `g` on the interval `Set.uIcc s t` between `s` and `t`. -/
def codingMin (g : C(I, ℝ)) (s t : I) : ℝ :=
  g.uIccInf s t

/-- `d_g(s, t) = g s + g t - 2 m_g(s, t)`, the pseudometric coded by `g`. -/
def codingDist (g : C(I, ℝ)) (s t : I) : ℝ :=
  g s + g t - 2 * codingMin g s t

/-- The defining formula of `codingMin`. -/
theorem codingMin_def (g : C(I, ℝ)) (s t : I) : codingMin g s t = sInf (g '' uIcc s t) :=
  g.uIccInf_def s t

/-- `m_g(s, t)` is the general infimum `ContinuousMap.uIccInf` of a continuous map between two
times. -/
theorem codingMin_eq_uIccInf (g : C(I, ℝ)) (s t : I) : codingMin g s t = g.uIccInf s t :=
  (rfl)

/-- The defining formula of `codingDist`. -/
theorem codingDist_def (g : C(I, ℝ)) (s t : I) :
    codingDist g s t = g s + g t - 2 * codingMin g s t :=
  (rfl)

/-- `m_g(s, t)` is at most the value of `g` at each point between `s` and `t`. -/
theorem codingMin_le (g : C(I, ℝ)) {s t r : I} (hr : r ∈ uIcc s t) : codingMin g s t ≤ g r :=
  g.uIccInf_le hr

/-- `g` attains its minimum `m_g(s, t)` between `s` and `t`. -/
theorem exists_mem_uIcc_eq_codingMin (g : C(I, ℝ)) (s t : I) :
    ∃ r ∈ uIcc s t, g r = codingMin g s t :=
  g.exists_mem_uIcc_eq_uIccInf s t

/-- The minimum of `g` on `[s, s]` is `g s`. -/
@[simp]
theorem codingMin_self (g : C(I, ℝ)) (s : I) : codingMin g s s = g s :=
  g.uIccInf_self s

/-- `m_g(0, t)` is the running infimum of `g` at `t`. -/
theorem _root_.ContinuousMap.codingMin_zero_left (g : C(I, ℝ)) (t : I) :
    codingMin g 0 t = g.runningInf t := by
  rw [codingMin_eq_uIccInf, ← bot_eq_zero, ContinuousMap.uIccInf_bot_left]

/-- `m_g(s, t)` does not depend on the order of `s` and `t`. -/
theorem codingMin_comm (g : C(I, ℝ)) (s t : I) : codingMin g s t = codingMin g t s :=
  g.uIccInf_comm s t

/-- The key inequality behind the triangle inequality of `d_g`:
`m_g(s, t) + m_g(t, u) ≤ m_g(s, u) + g t`. -/
theorem codingMin_add_codingMin_le (g : C(I, ℝ)) (s t u : I) :
    codingMin g s t + codingMin g t u ≤ codingMin g s u + g t := by
  obtain ⟨r, hr, hgr⟩ := exists_mem_uIcc_eq_codingMin g s u
  rcases uIcc_subset_uIcc_union_uIcc hr with hr | hr
  · linarith [codingMin_le g hr, codingMin_le g (left_mem_uIcc : t ∈ uIcc t u)]
  · linarith [codingMin_le g hr, codingMin_le g (right_mem_uIcc : t ∈ uIcc s t)]

/-- `c ≤ m_g(s, t)` exactly when `c ≤ g r` for every `r` between `s` and `t`. -/
theorem le_codingMin_iff (g : C(I, ℝ)) {s t : I} {c : ℝ} :
    c ≤ codingMin g s t ↔ ∀ r ∈ uIcc s t, c ≤ g r :=
  ContinuousMap.le_uIccInf_iff

/-- If `g` attains its minimum between `s` and `t` at `r`, then `m_g(s, t) = g r`. -/
theorem _root_.IsMinOn.codingMin_eq {g : C(I, ℝ)} {s t r : I} (h : IsMinOn g (uIcc s t) r)
    (hr : r ∈ uIcc s t) : codingMin g s t = g r :=
  h.uIccInf_eq hr

/-- The minimum over a larger interval is smaller. -/
theorem codingMin_le_codingMin (g : C(I, ℝ)) {s t s' t' : I} (h : uIcc s t ⊆ uIcc s' t') :
    codingMin g s' t' ≤ codingMin g s t :=
  g.uIccInf_le_uIccInf h

/-- `m_g(s, u) ≥ min (m_g(s, t), m_g(t, u))` for all `s, t, u`. -/
theorem min_codingMin_le_codingMin (g : C(I, ℝ)) (s t u : I) :
    min (codingMin g s t) (codingMin g t u) ≤ codingMin g s u :=
  g.min_uIccInf_le_uIccInf s t u

/-- For `t` between `s` and `u`, `m_g(s, u) = min (m_g(s, t), m_g(t, u))`. -/
theorem codingMin_eq_min_of_mem_uIcc (g : C(I, ℝ)) {s t u : I} (ht : t ∈ uIcc s u) :
    codingMin g s u = min (codingMin g s t) (codingMin g t u) :=
  g.uIccInf_eq_min_of_mem_uIcc ht

/-- **Running minima.** Every value `a` with `g r ≤ a ≤ g s` is the value of `g` at a time `u`
between `s` and `r` where it is also the minimum of `g` between `s` and `u`. -/
theorem exists_mem_uIcc_apply_eq_and_codingMin_eq (g : C(I, ℝ)) {s r : I} {a : ℝ}
    (hr : g r ≤ a) (hs : a ≤ g s) : ∃ u ∈ uIcc s r, g u = a ∧ codingMin g s u = a := by
  suffices ∃ u ∈ uIcc s r, g u = a ∧ ∀ v ∈ uIcc s u, a ≤ g v by
    obtain ⟨u, hu, hgu, hle⟩ := this
    exact ⟨u, hu, hgu,
      ((isMinOn_iff.2 fun v hv ↦ hgu.trans_le (hle v hv)).codingMin_eq right_mem_uIcc).trans hgu⟩
  rcases le_total s r with hsr | hrs
  · -- walking from `s` up to `r`, take the first time at which `g` reaches `a`
    obtain ⟨u, hu, hgu, hle⟩ := g.continuous.continuousOn.exists_first_eq_of_le_of_le hsr hs hr
    exact ⟨u, Icc_subset_uIcc hu, hgu, by rwa [uIcc_of_le hu.1]⟩
  · -- walking from `s` down to `r`, take the last time before `s` at which `g` equals `a`
    obtain ⟨u, hu, hgu, hle⟩ := g.continuous.continuousOn.exists_last_eq_of_le_of_le hrs hr hs
    exact ⟨u, Icc_subset_uIcc' hu, hgu, by rwa [uIcc_of_ge hu.2]⟩

/-- **Crossing pairs of times.** For four ordered times `x ≤ y ≤ z ≤ w`, the crossing sum
`m_g(x, z) + m_g(y, w)` is the smaller of the two other sums `m_g(x, y) + m_g(z, w)` and
`m_g(x, w) + m_g(y, z)`. -/
theorem codingMin_add_codingMin_eq_min_of_le (g : C(I, ℝ)) {x y z w : I} (hxy : x ≤ y) (hyz : y ≤ z)
    (hzw : z ≤ w) :
    codingMin g x z + codingMin g y w =
      min (codingMin g x y + codingMin g z w) (codingMin g x w + codingMin g y z) := by
  rw [codingMin_eq_min_of_mem_uIcc g (mem_uIcc_of_le hxy hyz),
    codingMin_eq_min_of_mem_uIcc g (mem_uIcc_of_le hyz hzw),
    codingMin_eq_min_of_mem_uIcc g (mem_uIcc_of_le hxy (hyz.trans hzw)),
    codingMin_eq_min_of_mem_uIcc g (mem_uIcc_of_le hyz hzw)]
  simp only [min_def]
  split_ifs <;> linarith

/-- **The four-point inequality for the minima of `g`**: for all `x, y, z, w`,
`min (m_g(x, z) + m_g(y, w)) (m_g(x, w) + m_g(y, z)) ≤ m_g(x, y) + m_g(z, w)`. -/
theorem min_codingMin_add_codingMin_le (g : C(I, ℝ)) (x y z w : I) :
    min (codingMin g x z + codingMin g y w) (codingMin g x w + codingMin g y z) ≤
      codingMin g x y + codingMin g z w := by
  -- the statement is invariant under `x ↔ y`, `z ↔ w` and `(x, y) ↔ (z, w)`
  wlog hxy : x ≤ y generalizing x y
  · simpa only [codingMin_comm g y x, min_comm, add_comm] using this y x (le_of_not_ge hxy)
  wlog hzw : z ≤ w generalizing z w
  · simpa only [codingMin_comm g w z, min_comm, add_comm] using this w z (le_of_not_ge hzw)
  wlog hxz : x ≤ z generalizing x y z w
  · simpa only [codingMin_comm g z x, codingMin_comm g w y, codingMin_comm g w x,
      codingMin_comm g z y, add_comm, min_comm] using
      this (x := z) (y := w) (z := x) (w := y) (hxy := hzw) (hzw := hxy) (le_of_not_ge hxz)
  -- now `x` is the first of the four times; the position of `y` decides which pairing is on
  -- the right
  rcases le_total y z with hyz | hzy
  · exact (min_le_left _ _).trans
      ((codingMin_add_codingMin_eq_min_of_le g hxy hyz hzw).trans_le (min_le_left _ _))
  rcases le_total y w with hyw | hwy
  · rw [codingMin_comm g y z]
    exact (codingMin_add_codingMin_eq_min_of_le g hxz hzy hyw).ge
  · rw [codingMin_comm g y z, codingMin_comm g y w, min_comm]
    exact (min_le_left _ _).trans
      ((codingMin_add_codingMin_eq_min_of_le g hxz hzw hwy).trans_le (min_le_right _ _))

/-- `d_g(s, s) = 0`. -/
@[simp]
theorem codingDist_self (g : C(I, ℝ)) (s : I) : codingDist g s s = 0 := by
  rw [codingDist_def, codingMin_self]
  ring

/-- `d_g` is symmetric. -/
theorem codingDist_comm (g : C(I, ℝ)) (s t : I) : codingDist g s t = codingDist g t s := by
  rw [codingDist_def, codingDist_def, codingMin_comm]
  ring

/-- The triangle inequality for `d_g` (Le Gall, §2.2, p. 272). -/
theorem codingDist_triangle (g : C(I, ℝ)) (s t u : I) :
    codingDist g s u ≤ codingDist g s t + codingDist g t u := by
  have := codingMin_add_codingMin_le g s t u
  simp only [codingDist_def]
  linarith

/-- `d_g` is nonnegative. -/
theorem codingDist_nonneg (g : C(I, ℝ)) (s t : I) : 0 ≤ codingDist g s t := by
  rw [codingDist_def]
  linarith [codingMin_le g (left_mem_uIcc : s ∈ uIcc s t),
    codingMin_le g (right_mem_uIcc : t ∈ uIcc s t)]

/-- The value of `g` at any time `r` between `s` and `t` bounds `d_g(s, t)` from below. -/
theorem _root_.ContinuousMap.sub_two_mul_le_codingDist (g : C(I, ℝ)) {s t r : I}
    (hr : r ∈ uIcc s t) : g s + g t - 2 * g r ≤ codingDist g s t := by
  rw [codingDist_def]
  linarith [codingMin_le g hr]

/-- **Midpoints for `d_g`.** Any two times `s, t` have a time `u` with
`d_g(s, u) = d_g(u, t) = d_g(s, t) / 2`. -/
theorem exists_codingDist_eq_half (g : C(I, ℝ)) (s t : I) :
    ∃ u, codingDist g s u = codingDist g s t / 2 ∧ codingDist g u t = codingDist g s t / 2 := by
  wlog hts : g t ≤ g s generalizing s t
  · obtain ⟨u, hsu, hut⟩ := this t s (le_of_not_ge hts)
    exact ⟨u, by rw [codingDist_comm, hut, codingDist_comm],
      by rw [codingDist_comm, hsu, codingDist_comm]⟩
  -- `u` is a time between `s` and a minimum time `r` at which `g` has descended by `d_g(s, t) / 2`
  obtain ⟨r, hr, hgr⟩ := exists_mem_uIcc_eq_codingMin g s t
  have hD := codingDist_def g s t
  obtain ⟨u, hu, hgu, hsu⟩ := exists_mem_uIcc_apply_eq_and_codingMin_eq g (s := s) (r := r)
    (a := g s - codingDist g s t / 2) (by linarith) (by linarith [codingDist_nonneg g s t])
  -- the minimum of `g` between `u` and `t` is still attained at `r`
  have hrut : r ∈ uIcc u t := by
    rw [mem_uIcc] at hu hr ⊢
    rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;>
      first | (left; constructor <;> order) | (right; constructor <;> order)
  have hm : codingMin g u t = codingMin g s t :=
    le_antisymm (hgr ▸ codingMin_le g hrut) (codingMin_le_codingMin g
      (uIcc_subset_uIcc (uIcc_subset_uIcc_left hr hu) right_mem_uIcc))
  refine ⟨u, ?_, ?_⟩
  · rw [codingDist_def, hgu, hsu]
    ring
  · rw [codingDist_def, hgu, hm]
    linarith

/-- If neither `g s` nor `g t` exceeds a value of `g` between `s` and `t` by more than `ε`, then
`d_g(s, t) ≤ 2 ε`. -/
theorem codingDist_le_of_forall_le_add (g : C(I, ℝ)) {s t : I} {ε : ℝ}
    (hs : ∀ r ∈ uIcc s t, g s ≤ g r + ε) (ht : ∀ r ∈ uIcc s t, g t ≤ g r + ε) :
    codingDist g s t ≤ 2 * ε := by
  obtain ⟨r, hr, hgr⟩ := exists_mem_uIcc_eq_codingMin g s t
  rw [codingDist_def, ← hgr]
  linarith [hs r hr, ht r hr]

/-- `d_g(0, 1) = 0` exactly when `g` is smallest at `0` and takes the same value at `1`. -/
theorem codingDist_zero_one_eq_zero_iff (g : C(I, ℝ)) :
    codingDist g 0 1 = 0 ↔ (∀ s, g 0 ≤ g s) ∧ g 0 = g 1 := by
  have h0 := codingMin_le g (left_mem_uIcc : (0 : I) ∈ uIcc 0 1)
  have h1 := codingMin_le g (right_mem_uIcc : (1 : I) ∈ uIcc 0 1)
  rw [codingDist_def]
  refine ⟨fun h ↦ ⟨fun s ↦ ?_, by linarith⟩, fun ⟨h, h01⟩ ↦ ?_⟩
  · linarith [codingMin_le g (r := s) (mem_uIcc_of_le unitInterval.nonneg' unitInterval.le_one')]
  · linarith [(le_codingMin_iff g).2 fun s (_ : s ∈ uIcc 0 1) ↦ h s, h01]

/-- **Crossing pairs of times.** For four ordered times `x ≤ y ≤ z ≤ w`, the crossing sum
`d_g(x, z) + d_g(y, w)` is the larger of the two other sums `d_g(x, y) + d_g(z, w)` and
`d_g(x, w) + d_g(y, z)`. -/
theorem codingDist_add_codingDist_eq_max_of_le (g : C(I, ℝ)) {x y z w : I} (hxy : x ≤ y)
    (hyz : y ≤ z) (hzw : z ≤ w) :
    codingDist g x z + codingDist g y w =
      max (codingDist g x y + codingDist g z w) (codingDist g x w + codingDist g y z) := by
  have h := codingMin_add_codingMin_eq_min_of_le g hxy hyz hzw
  simp only [codingDist_def]
  grind

/-- One side of the bound `|m_g(s, t) - m_h(s, t)| ≤ ‖g - h‖`. -/
theorem codingMin_le_codingMin_add_norm_sub (g h : C(I, ℝ)) (s t : I) :
    codingMin g s t ≤ codingMin h s t + ‖g - h‖ := by
  obtain ⟨r, hr, hhr⟩ := exists_mem_uIcc_eq_codingMin h s t
  have hgh := (g - h).apply_le_norm r
  rw [sub_apply] at hgh
  linarith [codingMin_le g hr]

/-- `|m_g(s, t) - m_h(s, t)| ≤ ‖g - h‖`. -/
theorem abs_codingMin_sub_codingMin_le (g h : C(I, ℝ)) (s t : I) :
    |codingMin g s t - codingMin h s t| ≤ ‖g - h‖ := by
  have h₁ := codingMin_le_codingMin_add_norm_sub g h s t
  have h₂ := codingMin_le_codingMin_add_norm_sub h g s t
  rw [norm_sub_rev] at h₂
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- `m_g(s, t)` is `1`-Lipschitz in `g` for the uniform norm. -/
theorem lipschitzWith_codingMin (s t : I) : LipschitzWith 1 fun g : C(I, ℝ) ↦ codingMin g s t :=
  LipschitzWith.of_dist_le_mul fun g h ↦ by
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    exact abs_codingMin_sub_codingMin_le g h s t

/-- `d_g(s, t)` is `4`-Lipschitz in `g` for the uniform norm. -/
theorem abs_codingDist_sub_codingDist_le (g h : C(I, ℝ)) (s t : I) :
    |codingDist g s t - codingDist h s t| ≤ 4 * ‖g - h‖ := by
  rw [codingDist_def, codingDist_def]
  exact g.abs_add_sub_two_mul_sub_le h s t (abs_codingMin_sub_codingMin_le g h s t)

/-- `d_g(s, t)` is `|g s - g t|` exactly when `g` is at least the smaller of `g s` and `g t` between
`s` and `t`; for instance when `g` is monotone or antitone there. -/
theorem codingDist_eq_abs_sub_iff (g : C(I, ℝ)) {s t : I} :
    codingDist g s t = |g s - g t| ↔ ∀ r ∈ uIcc s t, min (g s) (g t) ≤ g r := by
  have hs := codingMin_le g (left_mem_uIcc : s ∈ uIcc s t)
  have ht := codingMin_le g (right_mem_uIcc : t ∈ uIcc s t)
  rw [← le_codingMin_iff, codingDist_def]
  rcases le_total (g s) (g t) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]
    constructor <;> intro <;> linarith
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
    constructor <;> intro <;> linarith

/-- If `g` is monotone on `[a, m]` and antitone on `[m, b]`, then `d_g(s, t) = |g s - g t|` for all
`s, t ∈ [a, b]`. -/
theorem _root_.MonotoneOn.codingDist_eq_abs_sub_of_antitoneOn {g : C(I, ℝ)} {a m b s t : I}
    (hmono : MonotoneOn g (Icc a m)) (hanti : AntitoneOn g (Icc m b)) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : codingDist g s t = |g s - g t| := by
  refine (codingDist_eq_abs_sub_iff g).2 fun r hr ↦ ?_
  rcases mem_uIcc.1 hr with h | h
  · exact (hmono.mono (Icc_subset_Icc_left hs.1)).inf_le_of_antitoneOn
      (hanti.mono (Icc_subset_Icc_right ht.2)) h
  · rw [min_comm]
    exact (hmono.mono (Icc_subset_Icc_left ht.1)).inf_le_of_antitoneOn
      (hanti.mono (Icc_subset_Icc_right hs.2)) h

open scoped Pointwise in
/-- `m_{a g} = a m_g` for `a ≥ 0`. -/
theorem codingMin_smul {a : ℝ} (ha : 0 ≤ a) (g : C(I, ℝ)) (s t : I) :
    codingMin (a • g) s t = a * codingMin g s t := by
  have himage : (a • g) '' uIcc s t = a • g '' uIcc s t := by
    rw [← image_smul, image_image]
    exact image_congr fun r _ ↦ by rw [smul_apply]
  rw [codingMin_def, codingMin_def, himage, Real.sInf_smul_of_nonneg ha, smul_eq_mul]

/-- `d_{a g} = a d_g` for `a ≥ 0`. -/
theorem codingDist_smul {a : ℝ} (ha : 0 ≤ a) (g : C(I, ℝ)) (s t : I) :
    codingDist (a • g) s t = a * codingDist g s t := by
  simp only [codingDist_def, codingMin_smul ha, smul_apply, smul_eq_mul]
  ring

/-- The largest value of `d_{a g}` is `a` times that of `d_g`, for `a ≥ 0`. -/
theorem iSup_codingDist_smul {a : ℝ} (ha : 0 ≤ a) (g : C(I, ℝ)) :
    ⨆ p : I × I, codingDist (a • g) p.1 p.2 = a * ⨆ p : I × I, codingDist g p.1 p.2 := by
  simp only [codingDist_smul ha, Real.mul_iSup_of_nonneg ha]

/-- `m_{g + c} = m_g + c` for a constant `c`. -/
@[simp]
theorem codingMin_add_const (g : C(I, ℝ)) (c : ℝ) (s t : I) :
    codingMin (g + ContinuousMap.const I c) s t = codingMin g s t + c := by
  obtain ⟨r, hr, hgr⟩ := exists_mem_uIcc_eq_codingMin g s t
  refine le_antisymm ?_ ((le_codingMin_iff _).2 fun r' hr' ↦ ?_)
  · simpa [hgr] using codingMin_le (g + ContinuousMap.const I c) hr
  · simpa using codingMin_le g hr'

/-- `d_{g + c} = d_g` for a constant `c`. -/
@[simp]
theorem codingDist_add_const (g : C(I, ℝ)) (c : ℝ) (s t : I) :
    codingDist (g + ContinuousMap.const I c) s t = codingDist g s t := by
  simp only [codingDist_def, codingMin_add_const, add_apply, ContinuousMap.const_apply]
  ring

/-- The function `0` puts all times at distance `0`. -/
@[simp]
theorem codingDist_zero (s t : I) : codingDist 0 s t = 0 := by
  simpa using codingDist_smul le_rfl (0 : C(I, ℝ)) s t

/-! ### Piecewise linear coding functions -/

/-- For the linear interpolation of `f 0, …, f n`, the minimum between the grid points `j / n` and
`k / n` with `j ≤ k` is the least of the terms `f j, …, f k`. -/
theorem codingMin_interpolate {n j k : ℕ} {f : ℕ → ℝ} {m : ℝ} (h : IsLeast (f '' Icc j k) m)
    {s t : I} (hs : (n : ℝ) * s = j) (ht : (n : ℝ) * t = k) :
    codingMin (interpolate n f) s t = m := by
  obtain ⟨⟨i, hi, rfl⟩, hle⟩ := h
  have hji : (j : ℝ) ≤ i := by exact_mod_cast hi.1
  have hik : (i : ℝ) ≤ k := by exact_mod_cast hi.2
  have hle' : ∀ l ∈ Icc j k, f i ≤ f l := fun l hl ↦ hle (mem_image_of_mem f hl)
  have hmono {r r' : I} (h : (r : ℝ) ≤ r') : (n : ℝ) * r ≤ n * r' :=
    mul_le_mul_of_nonneg_left h n.cast_nonneg
  -- a time between `s` and `t` at which the interpolation takes the value `f i`
  obtain ⟨r, hr, hri⟩ : ∃ r ∈ uIcc s t, (n : ℝ) * r = i := by
    rcases n.eq_zero_or_pos with rfl | hn
    · refine ⟨s, left_mem_uIcc, ?_⟩
      simp only [Nat.cast_zero, zero_mul] at hs ht ⊢
      linarith
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hin : i ≤ n := by
        have : (i : ℝ) ≤ n := hik.trans (ht ▸ mul_le_of_le_one_right n.cast_nonneg (le_one t))
        exact_mod_cast this
      have hr := natCast_mul_projIcc_div hin
      refine ⟨_, mem_uIcc_of_le ?_ ?_, hr⟩ <;>
        exact Subtype.coe_le_coe.1 (le_of_mul_le_mul_left (by linarith) hn')
  rw [← interpolate_apply_of_mul_eq f hri] at hle' ⊢
  refine (isMinOn_iff.2 fun u hu ↦ ?_).codingMin_eq hr
  rcases mem_uIcc.1 hu with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    exact le_interpolate_apply hle' (by linarith [hmono h₁, hmono h₂])
      (by linarith [hmono h₁, hmono h₂])

/-- For the linear interpolation of `f 0, …, f n`, the distance `d_g` between two times in the same
grid interval `[k / n, (k + 1) / n]`: the interpolation has slope `n (f (k + 1) - f k)` there. -/
theorem codingDist_interpolate_of_mem_Icc {n k : ℕ} (f : ℕ → ℝ) {s t : I}
    (hs : (n : ℝ) * s ∈ Icc (k : ℝ) (k + 1)) (ht : (n : ℝ) * t ∈ Icc (k : ℝ) (k + 1)) :
    codingDist (interpolate n f) s t = |(n : ℝ) * s - n * t| * |f (k + 1) - f k| := by
  have hmono : Monotone fun r : I ↦ (n : ℝ) * r :=
    (Subtype.val_monotone _).const_mul n.cast_nonneg
  rw [(codingDist_eq_abs_sub_iff _).2 fun r hrst ↦ ?_]
  · rw [interpolate_apply_of_mem_Icc f hs, interpolate_apply_of_mem_Icc f ht, ← abs_mul]
    ring_nf
  · rw [interpolate_apply_of_mem_Icc f hs, interpolate_apply_of_mem_Icc f ht,
      interpolate_apply_of_mem_Icc f (uIcc_subset_Icc hs ht (hmono.mapsTo_uIcc hrst)), min_le_iff]
    rcases mem_uIcc.1 (hmono.mapsTo_uIcc hrst) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rcases le_total (f k) (f (k + 1)) with h | h <;>
      first | (left; nlinarith) | (right; nlinarith)

/-! ### The coded tree -/

/-- `[0, 1]` with the pseudometric `d_g` (a type synonym of `I`). -/
def CodingPseudo (_g : C(I, ℝ)) : Type :=
  I

/-- The identity of `[0, 1]`, as a map to `CodingPseudo g`. -/
def CodingPseudo.equiv (g : C(I, ℝ)) : I ≃ CodingPseudo g :=
  Equiv.refl I

/-- The pseudometric `d_g` on `CodingPseudo g`. -/
instance (g : C(I, ℝ)) : PseudoMetricSpace (CodingPseudo g) where
  dist s t := codingDist g ((CodingPseudo.equiv g).symm s) ((CodingPseudo.equiv g).symm t)
  dist_self _ := codingDist_self g _
  dist_comm _ _ := codingDist_comm g _ _
  dist_triangle _ _ _ := codingDist_triangle g _ _ _

/-- The distance of `CodingPseudo g` is `d_g`. -/
@[simp]
theorem CodingPseudo.dist_equiv (g : C(I, ℝ)) (s t : I) :
    dist (CodingPseudo.equiv g s) (CodingPseudo.equiv g t) = codingDist g s t :=
  (rfl)

/-- **The tree `T_g` coded by `g`**: the separation quotient of `([0, 1], d_g)`. -/
def CodedTree (g : C(I, ℝ)) : Type :=
  SeparationQuotient (CodingPseudo g)

instance (g : C(I, ℝ)) : MetricSpace (CodedTree g) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (CodingPseudo g)))

namespace CodedTree

/-- The canonical projection `p_g : [0, 1] → T_g`. -/
def proj (g : C(I, ℝ)) (s : I) : CodedTree g :=
  SeparationQuotient.mk (CodingPseudo.equiv g s)

/-- The root `p_g(0)` of `T_g`. -/
def root (g : C(I, ℝ)) : CodedTree g :=
  proj g 0

/-- The root is the image of `0`. -/
theorem root_def (g : C(I, ℝ)) : root g = proj g 0 :=
  (rfl)

instance (g : C(I, ℝ)) : Nonempty (CodedTree g) :=
  ⟨root g⟩

/-- Distances in `T_g` are read from `g`: `dist (p_g s) (p_g t) = d_g(s, t)`. -/
@[simp]
theorem dist_proj (g : C(I, ℝ)) (s t : I) : dist (proj g s) (proj g t) = codingDist g s t :=
  (SeparationQuotient.dist_mk _ _).trans (CodingPseudo.dist_equiv g s t)

/-- When `g` is smallest at `0`, the distance from the root to `p_g(s)` is `g s - g 0`; for an
excursion (`g ≥ 0` and `g 0 = 0`) this is `g s`. -/
theorem dist_root_proj {g : C(I, ℝ)} (h : ∀ u, g 0 ≤ g u) (s : I) :
    dist (root g) (proj g s) = g s - g 0 := by
  rw [root_def, dist_proj, codingDist_def,
    (isMinOn_iff.2 fun r _ ↦ h r).codingMin_eq left_mem_uIcc]
  ring

/-- Every point of `T_g` is the image of a point of `[0, 1]`. -/
theorem surjective_proj (g : C(I, ℝ)) : Function.Surjective (proj g) :=
  SeparationQuotient.surjective_mk.comp (CodingPseudo.equiv g).surjective

/-- When `g` is smallest at `0`, the largest distance of a point of `T_g` to the root is
`max g - g 0`; for an excursion this is `max g`. -/
theorem iSup_dist_root {g : C(I, ℝ)} (h : ∀ u, g 0 ≤ g u) :
    ⨆ x, dist (root g) x = (⨆ s, g s) - g 0 := by
  simp only [← (surjective_proj g).iSup_comp, dist_root_proj h]
  exact (ciSup_sub (isCompact_range g.continuous).bddAbove _).symm

/-- Two points of `[0, 1]` have the same image in `T_g` exactly when `d_g(s, t) = 0`. -/
theorem proj_eq_proj_iff (g : C(I, ℝ)) (s t : I) : proj g s = proj g t ↔ codingDist g s t = 0 :=
  dist_eq_zero.symm.trans (by rw [dist_proj])

/-- The tree coded by `0` is a point. -/
instance : Subsingleton (CodedTree (0 : C(I, ℝ))) :=
  ⟨(surjective_proj 0).forall₂.2 fun s t ↦
    (proj_eq_proj_iff 0 s t).2 (codingDist_zero s t)⟩

/-- The descent of a function `f` on `[0, 1]` to `T_g`, when `f s = f t` whenever
`d_g(s, t) = 0`. -/
def lift (g : C(I, ℝ)) {α : Type*} (f : I → α) (hf : ∀ s t, codingDist g s t = 0 → f s = f t) :
    CodedTree g → α :=
  SeparationQuotient.lift (fun x ↦ f ((CodingPseudo.equiv g).symm x)) fun _ _ hxy ↦
    hf _ _ (Metric.inseparable_iff.1 hxy)

/-- The descent of `f` to `T_g` takes the value `f s` at `p_g(s)`. -/
@[simp]
theorem lift_proj (g : C(I, ℝ)) {α : Type*} (f : I → α)
    (hf : ∀ s t, codingDist g s t = 0 → f s = f t) (s : I) : lift g f hf (proj g s) = f s :=
  SeparationQuotient.lift_mk _ _

/-- The descent of `f` to `T_g` is the only map `F` with `F (p_g s) = f s` for all `s`. -/
theorem lift_unique (g : C(I, ℝ)) {α : Type*} (f : I → α)
    (hf : ∀ s t, codingDist g s t = 0 → f s = f t)
    {F : CodedTree g → α} (hF : ∀ s, F (proj g s) = f s) : F = lift g f hf :=
  funext fun x ↦ by
    obtain ⟨s, rfl⟩ := surjective_proj g x
    rw [hF, lift_proj]

/-- **Recognizing a coded tree.** If `P` maps `[0, 1]` onto a metric space `X` and
`d_g(s, t) = dist (P s) (P t)` for all `s, t`, then `p_g(s) ↦ P s` is an isometry of `T_g` onto
`X`. -/
def isometryEquiv (g : C(I, ℝ)) {X : Type*} [MetricSpace X] (P : I → X)
    (hP : ∀ s t, codingDist g s t = dist (P s) (P t)) (hsurj : Function.Surjective P) :
    CodedTree g ≃ᵢ X :=
  IsometryEquiv.mk' (lift g P fun s t h ↦ dist_eq_zero.1 ((hP s t).symm.trans h))
    (fun x ↦ proj g (Function.surjInv hsurj x))
    (fun x ↦ (lift_proj ..).trans (Function.surjInv_eq hsurj x))
    (Isometry.of_dist_eq fun x y ↦ by
      obtain ⟨s, rfl⟩ := surjective_proj g x
      obtain ⟨t, rfl⟩ := surjective_proj g y
      rw [lift_proj, lift_proj, dist_proj, hP])

/-- The isometry `isometryEquiv g P` sends `p_g(s)` to `P s`. -/
@[simp]
theorem isometryEquiv_proj (g : C(I, ℝ)) {X : Type*} [MetricSpace X] (P : I → X)
    (hP : ∀ s t, codingDist g s t = dist (P s) (P t)) (hsurj : Function.Surjective P) (s : I) :
    isometryEquiv g P hP hsurj (proj g s) = P s :=
  lift_proj g P (fun s t h ↦ dist_eq_zero.1 ((hP s t).symm.trans h)) s

/-- The isometry `isometryEquiv g P` sends the root to `P 0`. -/
@[simp]
theorem isometryEquiv_root (g : C(I, ℝ)) {X : Type*} [MetricSpace X] (P : I → X)
    (hP : ∀ s t, codingDist g s t = dist (P s) (P t)) (hsurj : Function.Surjective P) :
    isometryEquiv g P hP hsurj (root g) = P 0 := by
  rw [root_def, isometryEquiv_proj]

/-- The projection `p_g` is continuous for the usual topology of `[0, 1]`: by uniform continuity
of `g`, `d_g(s, t)` is small when `s` and `t` are close. -/
@[fun_prop, continuity]
theorem continuous_proj (g : C(I, ℝ)) : Continuous (proj g) := by
  refine (Metric.uniformContinuous_iff.2 fun ε hε ↦ ?_).continuous
  obtain ⟨δ, hδ, hg⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun {s t} hst ↦ ?_⟩
  have hdist {r r' : I} (hr : r ∈ uIcc s t) (hr' : r' ∈ uIcc s t) : dist r r' ≤ dist s t :=
    Real.dist_le_of_mem_uIcc ((Subtype.val_monotone _).mapsTo_uIcc hr)
      ((Subtype.val_monotone _).mapsTo_uIcc hr')
  have hle {r r' : I} (hr : r ∈ uIcc s t) (hr' : r' ∈ uIcc s t) : g r ≤ g r' + ε / 3 := by
    linarith [Real.sub_le_dist (g r) (g r'), hg ((hdist hr hr').trans_lt hst)]
  rw [dist_proj]
  have := codingDist_le_of_forall_le_add g (fun r hr ↦ hle left_mem_uIcc hr)
    fun r hr ↦ hle right_mem_uIcc hr
  linarith

/-- `T_g` is compact, as a continuous image of `[0, 1]`. -/
instance (g : C(I, ℝ)) : CompactSpace (CodedTree g) :=
  Function.Surjective.compactSpace (continuous_proj g) (surjective_proj g)

/-- No value of `d_g` exceeds the diameter of `T_g`. -/
theorem codingDist_le_diam (g : C(I, ℝ)) (s t : I) :
    codingDist g s t ≤ Metric.diam (univ : Set (CodedTree g)) := by
  rw [← dist_proj]
  exact Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (mem_univ _) (mem_univ _)

/-- The diameter of `T_g` is the value of `d_g` at some pair of times `s ≤ t`. -/
theorem exists_le_codingDist_eq_diam (g : C(I, ℝ)) :
    ∃ s t, s ≤ t ∧ codingDist g s t = Metric.diam (univ : Set (CodedTree g)) := by
  obtain ⟨x, -, y, -, h⟩ :=
    (isCompact_univ (X := CodedTree g)).exists_mem_diam_eq_dist univ_nonempty
  obtain ⟨s, rfl⟩ := surjective_proj g x
  obtain ⟨t, rfl⟩ := surjective_proj g y
  rw [dist_proj] at h
  rcases le_total s t with hst | hts
  · exact ⟨s, t, hst, h.symm⟩
  · exact ⟨t, s, hts, by rw [codingDist_comm, h]⟩

/-- **The diameter of a coded tree** is the largest value of
`d_g(s, t) = g s + g t - 2 m_g(s, t)`. The maximum is attained, at times `s ≤ t`
(`TauCeti.CodedTree.exists_le_codingDist_eq_diam`). -/
theorem diam_univ (g : C(I, ℝ)) :
    Metric.diam (univ : Set (CodedTree g)) = ⨆ p : I × I, codingDist g p.1 p.2 := by
  obtain ⟨s, t, -, h⟩ := exists_le_codingDist_eq_diam g
  have hg : IsGreatest (range fun p : I × I ↦ codingDist g p.1 p.2)
      (Metric.diam (univ : Set (CodedTree g))) :=
    ⟨⟨(s, t), h⟩, forall_mem_range.2 fun p ↦ codingDist_le_diam g p.1 p.2⟩
  exact hg.isLUB.iSup_eq.symm

/-- `T_g` is a geodesic space: any two of its points are joined by a geodesic segment. -/
instance instIsGeodesicSpace (g : C(I, ℝ)) : IsGeodesicSpace (CodedTree g) :=
  IsGeodesicSpace.of_exists_midpoint fun x y ↦ by
    obtain ⟨s, rfl⟩ := surjective_proj g x
    obtain ⟨t, rfl⟩ := surjective_proj g y
    obtain ⟨u, hsu, hut⟩ := exists_codingDist_eq_half g s t
    exact ⟨proj g u, by rw [dist_proj, dist_proj, hsu], by rw [dist_proj, dist_proj, hut]⟩

instance (g : C(I, ℝ)) : MeasurableSpace (CodedTree g) :=
  borel _

instance (g : C(I, ℝ)) : BorelSpace (CodedTree g) :=
  ⟨rfl⟩

/-- The mass measure of `T_g`: the image of Lebesgue measure on `[0, 1]` under `p_g`. -/
def mass (g : C(I, ℝ)) : ProbabilityMeasure (CodedTree g) :=
  ⟨(volume : Measure I).map (proj g), inferInstance⟩

/-- The mass measure, as a measure, is the image of `volume` under `p_g`. -/
@[simp]
theorem coe_mass (g : C(I, ℝ)) :
    (mass g : Measure (CodedTree g)) = (volume : Measure I).map (proj g) :=
  (rfl)

/-- The projection `p_g` sends Lebesgue measure on `[0, 1]` to the mass measure. -/
theorem measurePreserving_proj (g : C(I, ℝ)) :
    MeasurePreserving (proj g) volume (mass g : Measure (CodedTree g)) :=
  ⟨(continuous_proj g).measurable, (coe_mass g).symm⟩

/-- **Recognizing a measured coded tree.** If `P` maps `[0, 1]` onto `X` with
`d_g(s, t) = dist (P s) (P t)` and sends Lebesgue measure to `μ`, the isometry `isometryEquiv g P`
of `T_g` onto `X` sends the mass measure to `μ`. -/
theorem measurePreserving_isometryEquiv (g : C(I, ℝ)) {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {P : I → X}
    (hP : ∀ s t, codingDist g s t = dist (P s) (P t)) (hsurj : Function.Surjective P)
    (hμ : MeasurePreserving P volume μ) :
    MeasurePreserving (isometryEquiv g P hP hsurj) (mass g : Measure (CodedTree g)) μ := by
  have hcomp : isometryEquiv g P hP hsurj ∘ proj g = P :=
    funext (isometryEquiv_proj g P hP hsurj)
  have hp := (measurePreserving_proj g).measurable
  rw [← hcomp] at hμ
  rw [coe_mass]
  exact .map_of_comp hμ
    ((hp.measurable_comp_iff_of_surjective (surjective_proj g)).1 hμ.measurable) hp

/-- The mass measure charges every nonempty open set of `T_g`, so its support is all of `T_g`
(`MeasureTheory.Measure.support_eq_univ`). -/
instance isOpenPosMeasure_mass (g : C(I, ℝ)) :
    (mass g : Measure (CodedTree g)).IsOpenPosMeasure := by
  rw [coe_mass]
  exact (continuous_proj g).isOpenPosMeasure_map (surjective_proj g)

end CodedTree

/-- `m_g(s, t)` is jointly continuous in the coding function `g` and the two times `s` and `t`. -/
@[fun_prop]
theorem _root_.Continuous.codingMin {X : Type*} [TopologicalSpace X] {f : X → C(I, ℝ)}
    {s t : X → I} (hf : Continuous f) (hs : Continuous s) (ht : Continuous t) :
    Continuous fun x ↦ TauCeti.codingMin (f x) (s x) (t x) :=
  hf.uIccInf hs ht

/-- `d_g(s, t)` is jointly continuous in the coding function `g` and the two times `s` and `t`. -/
@[fun_prop]
theorem _root_.Continuous.codingDist {X : Type*} [TopologicalSpace X] {f : X → C(I, ℝ)}
    {s t : X → I} (hf : Continuous f) (hs : Continuous s) (ht : Continuous t) :
    Continuous fun x ↦ TauCeti.codingDist (f x) (s x) (t x) := by
  simp only [codingDist_def]
  fun_prop

/-- **The Gromov-Hausdorff bound up to a constant.** Since adding a constant `c` to `g` does not
change `d_g`, the trees coded by `g` and `h` are at distance at most `2 ‖g + c - h‖`. -/
theorem _root_.ContinuousMap.ghDist_codedTree_le_two_mul_norm_add_const_sub (g h : C(I, ℝ))
    (c : ℝ) : GromovHausdorff.ghDist (CodedTree g) (CodedTree h) ≤ 2 * ‖g + .const I c - h‖ := by
  have := (CodedTree.surjective_proj g).denseRange.ghDist_le_div_two
    (CodedTree.surjective_proj h).denseRange (r := 4 * ‖g + .const I c - h‖) fun s t ↦ by
      simpa using abs_codingDist_sub_codingDist_le (g + .const I c) h s t
  linarith

/-- **The Gromov-Hausdorff bound** for coded trees: `d_GH(T_g, T_h) ≤ 2 ‖g - h‖`, where `d_GH` is
the distance between metric spaces without roots. Le Gall, Lemma 2.4, p. 276, has the same bound for
the distance between rooted trees, defined by the correspondences that contain the pair of roots
(his formula (18)). That distance is at least `d_GH`, so his conclusion is stronger, but he assumes
`g, h ≥ 0` and `g 0 = h 0 = 0`, which is not needed here. -/
theorem ghDist_codedTree_le (g h : C(I, ℝ)) :
    GromovHausdorff.ghDist (CodedTree g) (CodedTree h) ≤ 2 * ‖g - h‖ := by
  simpa using g.ghDist_codedTree_le_two_mul_norm_add_const_sub h 0

/-- The largest value of `d_g`, which is the diameter of `T_g` (`TauCeti.CodedTree.diam_univ`), is a
`4`-Lipschitz function of `g` for the uniform norm. -/
theorem lipschitzWith_iSup_codingDist :
    LipschitzWith 4 fun g : C(I, ℝ) ↦ ⨆ p : I × I, codingDist g p.1 p.2 :=
  .of_dist_le_mul fun g h ↦ by
    have h₁ := abs_diam_sub_diam_le_two_mul_ghDist (CodedTree g) (CodedTree h)
    have h₂ := ghDist_codedTree_le g h
    rw [CodedTree.diam_univ, CodedTree.diam_univ] at h₁
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_ofNat]
    linarith

/-- The coding pseudometric `codingDist g s t` is jointly continuous in `(g, s, t)`. -/
@[fun_prop, continuity]
theorem continuous_codingDist :
    Continuous fun p : C(I, ℝ) × I × I ↦ codingDist p.1 p.2.1 p.2.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀, s₀, t₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hst_cont : Continuous (fun q : I × I ↦ codingDist g₀ q.1 q.2) := by
    have heq : (fun q : I × I ↦ codingDist g₀ q.1 q.2) =
        fun q ↦ dist (CodedTree.proj g₀ q.1) (CodedTree.proj g₀ q.2) :=
      funext fun q ↦ (CodedTree.dist_proj g₀ q.1 q.2).symm
    rw [heq]
    exact (CodedTree.continuous_proj g₀).comp continuous_fst |>.dist
      ((CodedTree.continuous_proj g₀).comp continuous_snd)
  obtain ⟨δ₁, hδ₁, hst⟩ := Metric.continuousAt_iff.1 hst_cont.continuousAt (ε / 2) (by linarith)
  refine ⟨min δ₁ (ε / 8), lt_min hδ₁ (by linarith), ?_⟩
  rintro ⟨g, s, t⟩ hdist
  have hdist_g : ‖g - g₀‖ < ε / 8 := by
    rw [← dist_eq_norm]
    exact (le_max_left _ _ |>.trans_lt hdist).trans_le (min_le_right _ _)
  have hdist_st : dist (s, t) (s₀, t₀) < δ₁ :=
    (le_max_right _ _ |>.trans_lt hdist).trans_le (min_le_left _ _)
  have h1 : |codingDist g s t - codingDist g₀ s t| ≤ 4 * ‖g - g₀‖ :=
    abs_codingDist_sub_codingDist_le g g₀ s t
  have h2 : |codingDist g₀ s t - codingDist g₀ s₀ t₀| < ε / 2 := by
    simpa [Real.dist_eq] using hst hdist_st
  rw [Real.dist_eq]
  calc |codingDist g s t - codingDist g₀ s₀ t₀|
      ≤ |codingDist g s t - codingDist g₀ s t| + |codingDist g₀ s t - codingDist g₀ s₀ t₀| :=
        abs_sub_le _ _ _
    _ < 4 * (ε / 8) + ε / 2 := by linarith
    _ = ε := by ring

/-- The coding minimum `codingMin g s t` is jointly continuous in `(g, s, t)`. -/
@[fun_prop, continuity]
theorem continuous_codingMin :
    Continuous fun p : C(I, ℝ) × I × I ↦ codingMin p.1 p.2.1 p.2.2 := by
  have heq : (fun p : C(I, ℝ) × I × I ↦ codingMin p.1 p.2.1 p.2.2) =
      fun p ↦ (p.1 p.2.1 + p.1 p.2.2 - codingDist p.1 p.2.1 p.2.2) / 2 := by
    funext ⟨g, s, t⟩
    rw [codingDist_def]
    ring
  rw [heq]
  have h1 : Continuous fun p : C(I, ℝ) × I × I ↦ p.1 p.2.1 :=
    Continuous.eval continuous_fst (continuous_fst.comp continuous_snd)
  have h2 : Continuous fun p : C(I, ℝ) × I × I ↦ p.1 p.2.2 :=
    Continuous.eval continuous_fst (continuous_snd.comp continuous_snd)
  exact ((h1.add h2).sub continuous_codingDist).div_const 2

end TauCeti
