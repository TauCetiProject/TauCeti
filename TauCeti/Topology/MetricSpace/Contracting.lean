/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Fixed points of contractions on sets and of families of contractions

For a uniformly contracting family on a nonempty complete metric space,
`TauCeti.fixedPointMap` sends each parameter to the unique fixed point of its slice.

Let `T r`, for `r` in a set `S` of a pseudometric space, be maps sending a complete nonempty set
`s` into itself, contracting on `s` with a common constant `K < 1`, and depending
Lipschitz-continuously on `r` with constant `C`, uniformly on `s`. By the Banach fixed-point theorem
each `T r` has a unique fixed point `y r` in `s`, and `r ↦ y r` is Lipschitz on `S` with constant
`C / (1 - K)` (`TauCeti.exists_lipschitzOnWith_forall_fixedPt`). If `S` and `s` are closed balls
about `r₀` and `x₀`, and `T r₀ x₀ = x₀`, then `T r` maps `s` into itself as soon as the constants
are small compared with the radii (`TauCeti.exists_lipschitzOnWith_closedBall_forall_fixedPt`).

If instead a family of maps `F a`, for `a` in a set `S` of a topological space, contracts one set
`s` with one constant `K`, and `a ↦ F a y` is merely continuous on `S` for every `y ∈ s`, then the
fixed points of the maps `F a` depend continuously on `a`
(`TauCeti.continuousOn_of_forall_contractingWith`). The proof uses Mathlib's a posteriori estimate
`ContractingWith.dist_le_of_fixedPoint`. Mathlib's `ContractingWith.fixedPoint_lipschitz_in_map`
compares the fixed points of two contractions of a complete space; here the maps are restricted to
`s` and the family is indexed by a topological space.

The Banach fixed-point theorem also holds for a map that contracts on a set it sends into a
complete subset of that set. If `f` is
`K`-Lipschitz on `s` with `K < 1` and sends a nonempty set `s` into a complete set `t ⊆ s`, then
`f` has exactly one fixed point in `s`, it lies in `t`, and the iterates of `f` from every point
of `s` converge to it (`LipschitzOnWith.exists_unique_isFixedPt_of_mapsTo`). Mathlib's
`ContractingWith.exists_fixedPoint'` asks for the contraction on a complete invariant set. It
gives a fixed point in that set and the convergence of the iterates from one given point of the
set, and it does not state uniqueness. Here `s` need not be complete: it may be a closed
ball of an incomplete space, with `t` its intersection with a compact set. Uniqueness on `s` is
`LipschitzOnWith.eq_of_isFixedPt`. The convergence, with the estimate
`dist (f^[n] x) z ≤ K ^ n * dist x z`, holds for any fixed point `z` of an invariant set on which
`f` contracts (`LipschitzOnWith.dist_iterate_le_of_isFixedPt`,
`LipschitzOnWith.tendsto_iterate_of_isFixedPt`).

In a complete normed group, `TauCeti.existsUnique_isFixedPt_of_eNorm_sub_le` is the form used for
semilinear evolution equations. There the map `F` is a linear solution operator applied to a
nonlinearity `Φ` with values in another normed group, and bounds for the two parts separately make
`F` a contraction of a closed ball.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace TauCeti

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

/-- If every slice is contracting with constant `0`, then every slice is constant, and its fixed
point is its value at any point. -/
theorem fixedPointMap_eq_apply_of_contractingWith_zero {P X : Type*} [MetricSpace X]
    [Nonempty X] [CompleteSpace X] {Φ : P × X → X} (hc : ∀ t, ContractingWith 0 fun x ↦ Φ (t, x))
    (t : P) (x : X) : fixedPointMap Φ hc t = Φ (t, x) :=
  ((eq_fixedPointMap_iff Φ hc).mpr
    ((LipschitzWith.zero_iff _).mp (hc t).toLipschitzWith _ _)).symm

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

/-- **Fixed points of a Lipschitz family of contractions of a closed ball.** Let `T r₀ x₀ = x₀`, and
let the maps `T r`, for `r` in the closed ball of radius `δ` about `r₀`, be contracting on the
closed ball of radius `ρ` about `x₀` with a common constant `K < 1`, and depend on `r` with
Lipschitz constant `C`. If `C δ + K ρ ≤ ρ`, then each `T r` has a unique fixed point `y r` in the
ball about `x₀`, and `y` is Lipschitz with constant `C / (1 - K)`. By uniqueness `y r₀ = x₀` if
`0 ≤ δ`. -/
theorem exists_lipschitzOnWith_closedBall_forall_fixedPt {α P : Type*} [MetricSpace α]
    [CompleteSpace α] [PseudoMetricSpace P] {T : P → α → α} {r₀ : P} {x₀ : α} {δ ρ C : ℝ} {K : ℝ≥0}
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hK : K < 1) (hCK : C * δ + K * ρ ≤ ρ) (h₀ : T r₀ x₀ = x₀)
    (hT : ∀ r ∈ closedBall r₀ δ, ∀ x ∈ closedBall x₀ ρ, ∀ y ∈ closedBall x₀ ρ,
      dist (T r x) (T r y) ≤ K * dist x y)
    (hTr : ∀ r ∈ closedBall r₀ δ, ∀ r' ∈ closedBall r₀ δ, ∀ x ∈ closedBall x₀ ρ,
      dist (T r x) (T r' x) ≤ C * dist r r') :
    ∃ y : P → α, LipschitzOnWith (C / (1 - K)).toNNReal y (closedBall r₀ δ) ∧
      ∀ r ∈ closedBall r₀ δ, y r ∈ closedBall x₀ ρ ∧ T r (y r) = y r ∧
        ∀ v ∈ closedBall x₀ ρ, T r v = v → v = y r := by
  have hx₀ : x₀ ∈ closedBall x₀ ρ := mem_closedBall_self hρ
  refine exists_lipschitzOnWith_forall_fixedPt isClosed_closedBall.isComplete ⟨x₀, hx₀⟩ hK
    (fun r hr x hx ↦ ?_) hT hTr
  have hr₀ : r₀ ∈ closedBall r₀ δ := mem_closedBall_self (dist_nonneg.trans hr)
  have h1 := hTr r hr r₀ hr₀ x hx
  have h2 := hT r₀ hr₀ x hx x₀ hx₀
  rw [h₀] at h2
  rw [mem_closedBall] at hr hx ⊢
  calc dist (T r x) x₀ ≤ C * dist r r₀ + K * dist x x₀ :=
        (dist_triangle _ (T r₀ x) _).trans (add_le_add h1 h2)
    _ ≤ C * δ + K * ρ := by gcongr
    _ ≤ ρ := hCK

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

namespace LipschitzOnWith

open Function

variable {X : Type*} {f : X → X} {K : ℝ≥0} {s t : Set X}

/-- A map that contracts on a set has at most one fixed point in that set. -/
theorem eq_of_isFixedPt [MetricSpace X] (hf : LipschitzOnWith K f s) (hK : K < 1) {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) (hfx : IsFixedPt f x) (hfy : IsFixedPt f y) : x = y := by
  have h := hf.dist_le_mul x hx y hy
  rw [hfx.eq, hfy.eq] at h
  have hK' : (K : ℝ) < 1 := NNReal.coe_lt_one.2 hK
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := x) (y := y)])

/-- If `f` is `K`-Lipschitz on a set that it maps into itself, then the `n`-th iterate of a point
`x` of the set is within `K ^ n * dist x z` of any fixed point `z` in the set. No bound on `K` is
assumed. -/
theorem dist_iterate_le_of_isFixedPt [PseudoMetricSpace X] (hf : LipschitzOnWith K f s)
    (hsf : MapsTo f s s) {x z : X} (hx : x ∈ s) (hz : z ∈ s) (hfz : IsFixedPt f z) (n : ℕ) :
    dist (f^[n] x) z ≤ K ^ n * dist x z := by
  simpa only [(hfz.iterate n).eq, NNReal.coe_pow] using (hf.iterate hsf n).dist_le_mul x hx z hz

/-- If `f` contracts on a set that it maps into itself, then its iterates from every point of
the set converge to any fixed point of `f` in the set. -/
theorem tendsto_iterate_of_isFixedPt [PseudoMetricSpace X] (hf : LipschitzOnWith K f s)
    (hK : K < 1) (hsf : MapsTo f s s) {x z : X} (hx : x ∈ s) (hz : z ∈ s) (hfz : IsFixedPt f z) :
    Tendsto (fun n ↦ f^[n] x) atTop (𝓝 z) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
    (hf.dist_iterate_le_of_isFixedPt hsf hx hz hfz) ?_)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one K.coe_nonneg
    (NNReal.coe_lt_one.2 hK)).mul_const (dist x z)

/-- **Banach fixed-point theorem for a contraction of a set into a complete subset.** If `f` is
`K`-Lipschitz on a nonempty set `s` with `K < 1` and maps `s` into a complete set `t ⊆ s`, then
`f` has a fixed point `z ∈ t`, it is the only fixed point of `f` in `s`, and the iterates of `f`
from every point of `s` converge to `z`. The set `s` itself need not be complete. -/
theorem exists_unique_isFixedPt_of_mapsTo [MetricSpace X] (hf : LipschitzOnWith K f s)
    (hK : K < 1) (hsf : MapsTo f s t) (hts : t ⊆ s) (ht : IsComplete t) (hs : s.Nonempty) :
    ∃ z ∈ t, IsFixedPt f z ∧ (∀ y ∈ s, IsFixedPt f y → y = z) ∧
      ∀ x ∈ s, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 z) := by
  obtain ⟨x, hx⟩ := hs
  have htt : MapsTo f t t := hsf.mono_left hts
  have hc : ContractingWith K (htt.restrict f t t) := ⟨hK, (hf.mono hts).mapsToRestrict htt⟩
  obtain ⟨z, hz, hfz, -⟩ := hc.exists_fixedPoint' ht htt (hsf hx) (edist_ne_top _ _)
  exact ⟨z, hz, hfz, fun y hy hfy ↦ hf.eq_of_isFixedPt hK hy (hts hz) hfy hfz,
    fun y hy ↦ hf.tendsto_iterate_of_isFixedPt hK (hsf.mono_right hts) hy (hts hz) hfz⟩

end LipschitzOnWith

namespace TauCeti

open Function
open scoped ENNReal

/-- **The contraction argument for a semilinear equation.** Let `F` be a map of a complete normed
group `X` with a companion map `Φ` into a normed group `Y`, as a Duhamel map and its nonlinearity
are. Suppose that on the closed ball of radius `2 C a` about `0`

`‖F v‖ ≤ C (a + ‖Φ v‖)`, `‖F v - F w‖ ≤ C ‖Φ v - Φ w‖`, `‖Φ v‖ ≤ K ‖v‖` and
`‖Φ v - Φ w‖ ≤ K ‖v - w‖`.

If `C K ≤ 1/2`, then `F` maps the ball into itself as a contraction with constant `1/2`, so it has
exactly one fixed point there. -/
theorem existsUnique_isFixedPt_of_eNorm_sub_le {X Y : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] [SeminormedAddCommGroup Y] {F : X → X} {Φ : X → Y} {C a K : ℝ≥0∞}
    (hF : ∀ v, ‖v‖ₑ ≤ 2 * (C * a) → ‖F v‖ₑ ≤ C * (a + ‖Φ v‖ₑ))
    (hFsub : ∀ v w, ‖v‖ₑ ≤ 2 * (C * a) → ‖w‖ₑ ≤ 2 * (C * a) →
      ‖F v - F w‖ₑ ≤ C * ‖Φ v - Φ w‖ₑ)
    (hΦ : ∀ v, ‖v‖ₑ ≤ 2 * (C * a) → ‖Φ v‖ₑ ≤ K * ‖v‖ₑ)
    (hΦsub : ∀ v w, ‖v‖ₑ ≤ 2 * (C * a) → ‖w‖ₑ ≤ 2 * (C * a) →
      ‖Φ v - Φ w‖ₑ ≤ K * ‖v - w‖ₑ)
    (hCK : C * K ≤ 2⁻¹) : ∃! v, ‖v‖ₑ ≤ 2 * (C * a) ∧ IsFixedPt F v := by
  set B := closedEBall (0 : X) (2 * (C * a))
  have hmem (v : X) : v ∈ B ↔ ‖v‖ₑ ≤ 2 * (C * a) := by rw [mem_closedEBall, edist_zero_right]
  have hmaps : MapsTo F B B := fun v hv ↦ by
    rw [hmem] at hv ⊢
    calc ‖F v‖ₑ ≤ C * (a + K * ‖v‖ₑ) := (hF v hv).trans (by grw [hΦ v hv])
      _ = C * a + C * K * ‖v‖ₑ := by ring
      _ ≤ C * a + 2⁻¹ * (2 * (C * a)) := by gcongr
      _ = 2 * (C * a) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
            two_mul]
  have hlip : LipschitzOnWith 2⁻¹ F B := fun v hv w hw ↦ by
    rw [hmem] at hv hw
    rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
    calc ‖F v - F w‖ₑ ≤ C * (K * ‖v - w‖ₑ) :=
          (hFsub v w hv hw).trans (by grw [hΦsub v w hv hw])
      _ = C * K * ‖v - w‖ₑ := by ring
      _ ≤ 2⁻¹ * ‖v - w‖ₑ := by gcongr
  obtain ⟨y, hy, hfy, huniq, -⟩ := hlip.exists_unique_isFixedPt_of_mapsTo (by norm_num) hmaps
    Subset.rfl isClosed_closedEBall.isComplete ⟨0, mem_closedEBall_self⟩
  exact ⟨y, ⟨(hmem y).1 hy, hfy⟩, fun z hz ↦ huniq z ((hmem z).2 hz.1) hz.2⟩

end TauCeti
