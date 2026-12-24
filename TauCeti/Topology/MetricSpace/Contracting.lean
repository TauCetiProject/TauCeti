/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Analysis.Normed.Group.RelativeApproximation

/-!
# Fixed points of families of contractions

A strict contraction on a closed ball has a fixed point there if the displacement of the
center is bounded by the contraction gap times the radius. Iteration from the center
converges to this fixed point.

In a normed group, the zero-centered version is stated in terms of norms. A family of
nonexpansive linear projections converging pointwise to the identity gives projected fixed
points converging to the original fixed point, with an error bound in terms of its projection.

For a uniformly contracting family on a nonempty complete metric space,
`TauCeti.fixedPointMap` sends each parameter to the unique fixed point of its slice.

Let `T r`, for `r` in a set `S` of a pseudometric space, be maps sending a complete nonempty set
`s` into itself, contracting on `s` with a common constant `K < 1`, and depending
Lipschitz-continuously on `r` with constant `C`, uniformly on `s`. By the Banach fixed-point theorem
each `T r` has a unique fixed point `y r` in `s`, and `r ↦ y r` is Lipschitz on `S` with constant
`C / (1 - K)` (`TauCeti.exists_lipschitzOnWith_forall_fixedPt`).

If instead a family of maps `F a`, for `a` in a set `S` of a topological space, contracts one set
`s` with one constant `K`, and `a ↦ F a y` is merely continuous on `S` for every `y ∈ s`, then the
fixed points of the maps `F a` depend continuously on `a`
(`TauCeti.continuousOn_of_forall_contractingWith`). The proof uses Mathlib's a posteriori estimate
`ContractingWith.dist_le_of_fixedPoint`. Mathlib's `ContractingWith.fixedPoint_lipschitz_in_map`
compares the fixed points of two contractions of a complete space; here the maps are restricted to
`s` and the family is indexed by a topological space.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace TauCeti

/-- A strict contraction on a closed ball in a complete metric space has a fixed point there
if the displacement of the center is at most `(1 - K) * r`. Its iterates from the center
converge to the fixed point. -/
theorem exists_fixedPoint_mem_closedBall {X : Type*} [MetricSpace X] [CompleteSpace X]
    (R : X → X) {x₀ : X} {r : ℝ} {K : ℝ≥0} (hK : K < 1)
    (hcenter : dist (R x₀) x₀ ≤ (1 - (K : ℝ)) * r)
    (hLip : ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      dist (R x) (R y) ≤ (K : ℝ) * dist x y) :
    ∃ x ∈ Metric.closedBall x₀ r, R x = x ∧ Tendsto (fun n : ℕ ↦ R^[n] x₀) atTop (𝓝 x) := by
  have hgap : 0 < 1 - (K : ℝ) := sub_pos.mpr (by exact_mod_cast hK)
  have hr := nonneg_of_mul_nonneg_right (dist_nonneg.trans hcenter) hgap
  have hx₀ : x₀ ∈ Metric.closedBall x₀ r := by
    simpa only [Metric.mem_closedBall, dist_self] using hr
  have hmaps : MapsTo R (Metric.closedBall x₀ r) (Metric.closedBall x₀ r) := by
    intro x hx
    rw [Metric.mem_closedBall]
    calc
      dist (R x) x₀ ≤ dist (R x) (R x₀) + dist (R x₀) x₀ := dist_triangle _ _ _
      _ ≤ (K : ℝ) * dist x x₀ + (1 - (K : ℝ)) * r :=
        add_le_add (hLip x hx x₀ hx₀) hcenter
      _ ≤ (K : ℝ) * r + (1 - (K : ℝ)) * r :=
        add_le_add (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) K.coe_nonneg) le_rfl
      _ = r := by ring
  have hcontract : ContractingWith K (hmaps.restrict R (Metric.closedBall x₀ r)
      (Metric.closedBall x₀ r)) :=
    ⟨hK, hmaps.lipschitzOnWith_iff_restrict.mp (LipschitzOnWith.of_dist_le_mul hLip)⟩
  obtain ⟨x, hx, hfix, hiter, _⟩ := hcontract.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps hx₀ (edist_ne_top _ _)
  exact ⟨x, hx, hfix, hiter⟩

section ProjectedFixedPoint

variable {E : Type*} [NormedAddCommGroup E] {r : ℝ} {K : ℝ≥0}

/-- A strict contraction on a closed norm ball has a fixed point in the ball if its
value at zero has norm at most the contraction gap times the radius. Iteration from zero
converges to the fixed point. -/
theorem exists_fixedPoint_norm_le [CompleteSpace E] (R : E → E) (hK : K < 1)
    (hzero : ‖R 0‖ ≤ (1 - (K : ℝ)) * r)
    (hLip : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖R x - R y‖ ≤ (K : ℝ) * ‖x - y‖) :
    ∃ x, ‖x‖ ≤ r ∧ R x = x ∧ Tendsto (fun n : ℕ ↦ R^[n] 0) atTop (𝓝 x) := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    exists_fixedPoint_mem_closedBall R (x₀ := 0) hK (by simpa only [dist_zero_right] using hzero)
      (by
        intro x hx y hy
        rw [Metric.mem_closedBall, dist_zero_right] at hx hy
        simpa only [dist_eq_norm] using hLip x y hx hy)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]

private theorem norm_projected_sub_le (R : E → E) (P : E →L[𝕜] E) (hP : ‖P‖ ≤ 1)
    (hLip : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖R x - R y‖ ≤ (K : ℝ) * ‖x - y‖)
    {x y : E} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖P (R x) - P (R y)‖ ≤ (K : ℝ) * ‖x - y‖ := by
  rw [← map_sub]
  have hnorm : ‖P (R x - R y)‖ ≤ ‖R x - R y‖ := by
    simpa only [one_mul] using P.le_of_opNorm_le hP (R x - R y)
  exact hnorm.trans (hLip x y hx hy)

/-- A nonexpansive linear projection of a strict contraction on a closed norm ball has
a fixed point in that ball and in the range of the projection. -/
theorem exists_projected_fixedPoint [CompleteSpace E] (R : E → E) (hK : K < 1)
    (hzero : ‖R 0‖ ≤ (1 - (K : ℝ)) * r)
    (hLip : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖R x - R y‖ ≤ (K : ℝ) * ‖x - y‖)
    (P : E →L[𝕜] E) (hP : ‖P‖ ≤ 1) (hPP : ∀ x, P (P x) = P x) :
    ∃ x, ‖x‖ ≤ r ∧ P (R x) = x ∧ P x = x := by
  have hz : ‖P (R 0)‖ ≤ ‖R 0‖ := by
    simpa only [one_mul] using P.le_of_opNorm_le hP (R 0)
  obtain ⟨x, hx, hfix, _⟩ := exists_fixedPoint_norm_le (fun x ↦ P (R x)) hK (hz.trans hzero)
    (fun _ _ ↦ norm_projected_sub_le R P hP hLip)
  exact ⟨x, hx, hfix, hfix ▸ hPP (R x)⟩

/-- The contraction gap times the distance between a fixed point and a projected fixed
point is bounded by the projection error of the original fixed point. -/
theorem mul_norm_sub_le_norm_projected_sub (R : E → E) (P : E →L[𝕜] E) (hP : ‖P‖ ≤ 1)
    {x y : E} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hfix : R x = x) (hproj : P (R y) = y)
    (hLip : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖R u - R v‖ ≤ (K : ℝ) * ‖u - v‖) :
    (1 - (K : ℝ)) * ‖y - x‖ ≤ ‖P x - x‖ := by
  have hdiff := norm_projected_sub_le R P hP hLip hy hx
  rw [hproj, hfix] at hdiff
  have hrelative : ‖(P x - x) - (y - x)‖ ≤ (K : ℝ) * ‖y - x‖ := by
    simpa only [sub_sub_sub_cancel_right, norm_sub_rev (P x) y] using hdiff
  exact (one_sub_mul_norm_le_and_norm_le_one_add_mul_norm hrelative).1

/-- If a family of nonexpansive linear projections converges pointwise to the identity,
its projected fixed points converge to the full fixed point with an error controlled by
the projection error of that full fixed point. -/
theorem exists_projected_fixedPoints [CompleteSpace E] {J : Type*} {l : Filter J}
    (R : E → E) (hK : K < 1) (hzero : ‖R 0‖ ≤ (1 - (K : ℝ)) * r)
    (hLip : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖R x - R y‖ ≤ (K : ℝ) * ‖x - y‖)
    (P : J → E →L[𝕜] E) (hP : ∀ n, ‖P n‖ ≤ 1) (hPP : ∀ n x, P n (P n x) = P n x)
    (hlim : ∀ x, Tendsto (fun n ↦ P n x) l (𝓝 x)) :
    ∃ (x : E) (y : J → E), ‖x‖ ≤ r ∧ R x = x ∧
      (∀ n, ‖y n‖ ≤ r ∧ P n (R (y n)) = y n ∧ P n (y n) = y n) ∧
      (∀ n, (1 - (K : ℝ)) * ‖y n - x‖ ≤ ‖P n x - x‖) ∧ Tendsto y l (𝓝 x) := by
  obtain ⟨x, hx, hfix, _⟩ := exists_fixedPoint_norm_le R hK hzero hLip
  choose y hy hyfix hysupport using fun n ↦ exists_projected_fixedPoint R hK hzero hLip
    (P n) (hP n) (hPP n)
  have herr (n : J) := mul_norm_sub_le_norm_projected_sub R (P n) (hP n)
    hx (hy n) hfix (hyfix n) hLip
  refine ⟨x, y, hx, hfix, fun n ↦ ⟨hy n, hyfix n, hysupport n⟩, herr, ?_⟩
  have hgap : 0 < 1 - (K : ℝ) := sub_pos.mpr (by exact_mod_cast hK)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (g := fun n ↦ ‖P n x - x‖ / (1 - (K : ℝ)))
    (fun n ↦ norm_nonneg (y n - x)) (fun n ↦ ?_) ?_
  · exact (le_div_iff₀ hgap).mpr (by simpa only [mul_comm] using herr n)
  · simpa only [sub_self, norm_zero, zero_div] using ((hlim x).sub_const x).norm.div_const
      (1 - (K : ℝ))

end ProjectedFixedPoint

section FixedPointMap

variable {P X : Type*} [MetricSpace X] [Nonempty X] [CompleteSpace X]
  (Φ : P × X → X) {q : ℝ≥0} (hc : ∀ t, ContractingWith q fun x ↦ Φ (t, x))

/-- The solution map of a family of contractions, sending each parameter to the unique fixed
point of the corresponding slice. -/
noncomputable def fixedPointMap (t : P) : X :=
  ContractingWith.fixedPoint (fun x ↦ Φ (t, x)) (hc t)

/-- Evaluation of the solution map in terms of the Banach fixed point. -/
theorem fixedPointMap_apply (t : P) :
    fixedPointMap Φ hc t = ContractingWith.fixedPoint (fun x ↦ Φ (t, x)) (hc t) :=
  (rfl)

/-- The solution map satisfies the fixed-point equation at each parameter. -/
theorem apply_fixedPointMap (t : P) : Φ (t, fixedPointMap Φ hc t) = fixedPointMap Φ hc t := by
  rw [fixedPointMap_apply]
  exact (hc t).fixedPoint_isFixedPt.eq

/-- A point is the value of the solution map exactly when it solves the fixed-point equation. -/
theorem eq_fixedPointMap_iff {t : P} {x : X} :
    x = fixedPointMap Φ hc t ↔ Φ (t, x) = x := by
  refine ⟨fun h ↦ h.symm ▸ apply_fixedPointMap Φ hc t, fun h ↦ ?_⟩
  rw [fixedPointMap_apply]
  exact (hc t).fixedPoint_unique h

end FixedPointMap

/-- **Fixed points of a Lipschitz family of contractions.** Let `T r`, for `r ∈ S`, send a complete
nonempty set `s` into itself, with `dist (T r x) (T r y) ≤ K * dist x y` on `s` for a common
`K < 1`, and `dist (T r x) (T r' x) ≤ C * dist r r'` on `s`. Then each `T r` has a unique fixed
point `y r` in `s`, and `y` is Lipschitz on `S` with constant `C / (1 - K)`. -/
theorem exists_lipschitzOnWith_forall_fixedPt {α P : Type*} [MetricSpace α]
    [PseudoMetricSpace P] {s : Set α} (hs : IsComplete s) (hsne : s.Nonempty) {S : Set P}
    {T : P → α → α} {K : ℝ≥0} {C : ℝ} (hK : K < 1) (hmaps : ∀ r ∈ S, MapsTo (T r) s s)
    (hT : ∀ r ∈ S, ∀ x ∈ s, ∀ y ∈ s, dist (T r x) (T r y) ≤ K * dist x y)
    (hTr : ∀ r ∈ S, ∀ r' ∈ S, ∀ x ∈ s, dist (T r x) (T r' x) ≤ C * dist r r') :
    ∃ y : P → α, LipschitzOnWith (C / (1 - K)).toNNReal y S ∧
      ∀ r ∈ S, y r ∈ s ∧ T r (y r) = y r ∧ ∀ v ∈ s, T r v = v → v = y r := by
  have hcontr (r : P) (hr : r ∈ S) : ContractingWith K ((hmaps r hr).restrict _ s s) :=
    ⟨hK, LipschitzWith.of_dist_le_mul fun x x' ↦ hT r hr x x.property x' x'.property⟩
  have hchoice (r : P) : ∃ y, r ∈ S → y ∈ s ∧ T r y = y := by
    by_cases hr : r ∈ S
    · obtain ⟨x, hx⟩ := hsne
      obtain ⟨y, hy, hfy, -⟩ :=
        (hcontr r hr).exists_fixedPoint' hs (hmaps r hr) hx (edist_ne_top _ _)
      exact ⟨y, fun _ ↦ ⟨hy, hfy⟩⟩
    · exact ⟨hsne.some, fun h ↦ absurd h hr⟩
  choose y hy using hchoice
  refine ⟨y, LipschitzOnWith.of_dist_le_mul fun r hr r' hr' ↦ ?_, fun r hr ↦
    ⟨(hy r hr).1, (hy r hr).2, fun v hv hfv ↦ ?_⟩⟩
  · -- The fixed points of the restrictions of `T r` and `T r'` to `s`, uniformly close.
    have h := (hcontr r hr).dist_fixedPoint_fixedPoint_of_dist_le'
      ((hmaps r' hr').restrict _ s s) (x := ⟨y r, (hy r hr).1⟩) (y := ⟨y r', (hy r' hr').1⟩)
      (Subtype.ext (hy r hr).2) (Subtype.ext (hy r' hr').2) fun v ↦ hTr r hr r' hr' v v.property
    rw [Subtype.dist_eq] at h
    calc dist (y r) (y r') ≤ C * dist r r' / (1 - K) := h
      _ = C / (1 - K) * dist r r' := by ring
      _ ≤ (C / (1 - K)).toNNReal * dist r r' :=
          mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg
  · exact congrArg Subtype.val ((hcontr r hr).fixedPoint_unique' (x := ⟨v, hv⟩)
      (y := ⟨y r, (hy r hr).1⟩) (Subtype.ext hfv) (Subtype.ext (hy r hr).2))

/-- **The fixed points of a uniformly contracting family depend continuously on the parameter.**
If every map `F a`, for `a ∈ S`, maps `s` to itself as a contraction with one constant `K` and
fixes a point `v a` of `s`, and `a ↦ F a y` is continuous on `S` for every `y ∈ s`, then `v` is
continuous on `S`: by the a posteriori estimate `ContractingWith.dist_le_of_fixedPoint`,
`dist (v a) (v a')` is at most `dist (F a (v a')) (F a' (v a')) / (1 - K)`. -/
theorem continuousOn_of_forall_contractingWith {α X : Type*} [TopologicalSpace α]
    [MetricSpace X] {S : Set α} {s : Set X} {F : α → X → X} {v : α → X} {K : ℝ≥0}
    (hmaps : ∀ a ∈ S, MapsTo (F a) s s)
    (hF : ∀ a (ha : a ∈ S), ContractingWith K ((hmaps a ha).restrict _ _ _))
    (hv : ∀ a ∈ S, v a ∈ s ∧ F a (v a) = v a)
    (hc : ∀ y ∈ s, ContinuousOn (fun a ↦ F a y) S) : ContinuousOn v S := by
  intro a' ha'
  have hdist : ∀ a ∈ S, dist (v a) (v a') ≤ dist (F a (v a')) (F a' (v a')) / (1 - K) := by
    intro a ha
    have h := (hF a ha).dist_le_of_fixedPoint ⟨v a', (hv a' ha').1⟩
      (y := ⟨v a, (hv a ha).1⟩) (Subtype.ext (hv a ha).2)
    rw [(hv a' ha').2, dist_comm, dist_comm (F a _)]
    simpa only [Subtype.dist_eq, MapsTo.val_restrict_apply] using h
  have hlim : Tendsto (fun a ↦ dist (F a (v a')) (F a' (v a')) / (1 - K)) (𝓝[S] a') (𝓝 0) := by
    simpa using ((hc _ (hv a' ha').1 a' ha').tendsto.dist
      (tendsto_const_nhds (x := F a' (v a')))).div_const (1 - K)
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg)
    (eventually_nhdsWithin_of_forall hdist) hlim)

end TauCeti
