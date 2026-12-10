/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid.Defs
public import TauCeti.Topology.CompactOpen
public import TauCeti.Topology.PathSpace.Moore.Level
import TauCeti.Topology.Order.IntermediateValue

/-!
# Convergence of Moore paths parametrized by levels, and broken limits

A path `γ : ℝ → X` with a strictly antitone level function `φ` along it, with limits `L₀` and
`L₁` at `∓∞`, defines the Moore path `TauCeti.MoorePath.ofLevel` of length `L₀ - L₁` whose point at
the time `L₀ - φ s` is `γ s`. This is how a trajectory of a gradient-like flow, parametrized by the
values of the function that decreases along it (a Morse function, or the action of the loops of a
Floer cylinder), becomes a Moore path. This file describes when a family `p k` of such Moore paths,
for paths `γ k` and level functions `φ k`, converges along a filter to a Moore path `P`, and shows
that limits in which the paths **break** give the concatenations of the Moore paths of the pieces.

**The convergence criterion.** The Moore paths `p k` converge to `P` exactly when their lengths
converge to the length of `P`, their end points to those of `P`, and, at every time `t` up to the
length of `P`, every neighbourhood of `P t` eventually contains the points `γ k s` whose times
`L₀ k - φ k s` are close to `t`, uniformly in `k` (`TauCeti.MoorePath.tendsto_ofLevel_iff`). The
paths `γ k` themselves need not converge, and they are not reparametrized: only their points on
the levels close to `L₀ k - t` are seen.

**Levels of a limit.** Suppose that the translates `s ↦ γ k (s + τ k)` converge locally uniformly
to a path `g` (in the compact-open topology of `C(ℝ, X)`, which is the topology of locally uniform
convergence when `X` is a uniform space), and the translated level functions `s ↦ φ k (s + τ k)`
converge pointwise to a strictly antitone `ψ`. Then near each level `ψ s₀` the points of `γ k` are
close to `g s₀`, uniformly in `k` (`TauCeti.exists_pos_eventually_forall_mem_of_tendsto_comp_add`):
a point of `γ k` on a level close to `ψ s₀` is caught, by monotonicity, between two levels at which
the translate is close to `g` on a compact window around `s₀`.

**Broken limits.** A sequence of trajectories that breaks has several such limits `g j`, its
*levels*, at shifts `τ j k` that drift apart. Consecutive levels are joined at points near which
the trajectories spend longer and longer times while their levels change less and less (the necks
of the breaking). If every time of `P` is the time of a level
point of one of the `g j`, or a time near whose level the points of `γ k` are uniformly close to
`P t` (as happens along the necks between consecutive levels, and at the two ends), then the Moore
paths of the `γ k` converge to `P`
(`TauCeti.MoorePath.tendsto_ofLevel_of_forall_tendsto_comp_add`). For a single level, `P` is the
Moore path of the limit (`TauCeti.MoorePath.tendsto_ofLevel_ofLevel`); for two levels joined at a
point, it is the concatenation of the Moore paths of the two levels
(`TauCeti.MoorePath.tendsto_ofLevel_trans`). This is the continuity of the evaluation into Moore
paths along a breaking sequence: the evaluation of a broken trajectory is the concatenation of the
evaluations of its pieces.

The uniform control near the ends and the junctions cannot be dropped, since it is necessary by the
criterion. Translates converging on compact sets say nothing about what the paths do on the
vanishing intervals of levels between the windows: if the paths `γ k` made an excursion away from
the junction point while the level drops by `1 / k`, their Moore paths would contain that excursion
on a time interval of length `1 / k`, and would not converge.

## Main results

* `TauCeti.MoorePath.tendsto_ofLevel_iff`: the convergence criterion for Moore paths parametrized
  by levels.
* `TauCeti.exists_pos_eventually_forall_mem_of_tendsto_comp_add`: near a level of a limit of
  translates, the points of the paths are uniformly close to the point of the limit.
* `TauCeti.MoorePath.tendsto_ofLevel_of_forall_tendsto_comp_add`: convergence to a Moore path
  covered by levels and junctions of a broken limit.
* `TauCeti.MoorePath.tendsto_ofLevel_ofLevel`: convergence to the Moore path of a single level.
* `TauCeti.MoorePath.tendsto_ofLevel_trans`: convergence of a sequence breaking once to the
  concatenation of the Moore paths of its two levels.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722 (the evaluation of compactified spaces of trajectories into Moore
  paths, parametrized by the level function, and its compatibility with breaking).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.3 (the evaluation maps of the Floer
  moduli spaces, parametrized by the action).
-/

public section

open Filter Set Topology
open scoped NNReal

namespace TauCeti

variable {ι X : Type*} [TopologicalSpace X] {l : Filter ι}

/-- **Near a level of a limit of translates, the points of the paths are uniformly close to the
point of the limit.** Let `γ k` be paths with strictly antitone level functions `φ k`, whose
translates `s ↦ γ k (s + τ k)` converge locally uniformly to `g`, while the translated level
functions `s ↦ φ k (s + τ k)` converge pointwise to a strictly antitone `ψ`. Then every
neighbourhood of `g s₀` eventually contains every point `γ k s` whose level `φ k s` is close to
`ψ s₀`. -/
theorem exists_pos_eventually_forall_mem_of_tendsto_comp_add {γ : ι → ℝ → X}
    (hγ : ∀ k, Continuous (γ k)) {φ : ι → ℝ → ℝ} (hφ : ∀ k, StrictAnti (φ k)) {τ : ι → ℝ}
    {g : C(ℝ, X)} {ψ : ℝ → ℝ} (hψ : StrictAnti ψ)
    (hg : Tendsto (fun k ↦ ContinuousMap.mk (fun s ↦ γ k (s + τ k))
      ((hγ k).comp (continuous_add_const (τ k)))) l (𝓝 g))
    (hψl : ∀ s, Tendsto (fun k ↦ φ k (s + τ k)) l (𝓝 (ψ s))) (s₀ : ℝ) {U : Set X}
    (hU : U ∈ 𝓝 (g s₀)) :
    ∃ δ > 0, ∀ᶠ k in l, ∀ s, |φ k s - ψ s₀| < δ → γ k s ∈ U := by
  -- A compact window around `s₀` on which `g` stays in the interior of `U`.
  obtain ⟨η, hη, hgη⟩ : ∃ η > 0, MapsTo g (Icc (s₀ - η) (s₀ + η)) (interior U) := by
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1
      (g.continuous.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hU))
    refine ⟨η / 2, half_pos hη, fun s hs ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hwin := ContinuousMap.tendsto_nhds_compactOpen.1 hg _ isCompact_Icc _ isOpen_interior hgη
  -- The levels at the two ends of the window are separated from `ψ s₀` by `2 δ`.
  set δ := min (ψ (s₀ - η) - ψ s₀) (ψ s₀ - ψ (s₀ + η)) / 2 with hδ_def
  have h₁ : 0 < ψ (s₀ - η) - ψ s₀ := sub_pos.2 (hψ (by linarith))
  have h₂ : 0 < ψ s₀ - ψ (s₀ + η) := sub_pos.2 (hψ (by linarith))
  have hδ₁ : δ < ψ (s₀ - η) - ψ s₀ := by
    have := min_le_left (ψ (s₀ - η) - ψ s₀) (ψ s₀ - ψ (s₀ + η))
    linarith
  have hδ₂ : δ < ψ s₀ - ψ (s₀ + η) := by
    have := min_le_right (ψ (s₀ - η) - ψ s₀) (ψ s₀ - ψ (s₀ + η))
    linarith
  refine ⟨δ, half_pos (lt_min h₁ h₂), ?_⟩
  have hlo := (hψl (s₀ - η)).eventually (lt_mem_nhds (show ψ s₀ + δ < ψ (s₀ - η) by linarith))
  have hhi := (hψl (s₀ + η)).eventually (gt_mem_nhds (show ψ (s₀ + η) < ψ s₀ - δ by linarith))
  filter_upwards [hwin, hlo, hhi] with k hk hklo hkhi s hs
  rw [abs_lt] at hs
  -- A point on a level close to `ψ s₀` lies between the two ends of the translated window.
  have hs₁ : s₀ - η + τ k < s := (hφ k).lt_iff_gt.1 (by linarith)
  have hs₂ : s < s₀ + η + τ k := (hφ k).lt_iff_gt.1 (by linarith)
  have := interior_subset (hk (show s - τ k ∈ Icc (s₀ - η) (s₀ + η) from
    ⟨by linarith, by linarith⟩))
  simpa using this

namespace MoorePath

variable {γ : ι → ℝ → X} {φ : ι → ℝ → ℝ} {L₀ L₁ : ι → ℝ} {x₀ x₁ : ι → X}
  (hγ : ∀ k, Continuous (γ k)) (hφ : ∀ k, StrictAnti (φ k)) (hφc : ∀ k, Continuous (φ k))
  (h₀ : ∀ k, Tendsto (φ k) atBot (𝓝 (L₀ k))) (h₁ : ∀ k, Tendsto (φ k) atTop (𝓝 (L₁ k)))
  (hγ₀ : ∀ k, Tendsto (γ k) atBot (𝓝 (x₀ k))) (hγ₁ : ∀ k, Tendsto (γ k) atTop (𝓝 (x₁ k)))

/-- A set contains the point of the Moore path of `γ` parametrized by the values of `φ` at the time
`t` as soon as it contains the point that the path can be at: `x₀` if `t = 0`, `x₁` if
`t ≥ L₀ - L₁`, and otherwise the point of `γ` on the level `L₀ - t`. -/
private theorem ofLevel_apply_mem {γ : ℝ → X} {φ : ℝ → ℝ} {L₀ L₁ : ℝ} {x₀ x₁ : X}
    (hγ : Continuous γ) (hφ : StrictAnti φ) (hφc : Continuous φ) (h₀ : Tendsto φ atBot (𝓝 L₀))
    (h₁ : Tendsto φ atTop (𝓝 L₁)) (hγ₀ : Tendsto γ atBot (𝓝 x₀))
    (hγ₁ : Tendsto γ atTop (𝓝 x₁)) {t : ℝ≥0} {U : Set X} (hU₀ : t = 0 → x₀ ∈ U)
    (hU₁ : L₀ - L₁ ≤ t → x₁ ∈ U) (hU : ∀ s, L₀ - φ s = t → γ s ∈ U) :
    ofLevel hγ hφ hφc h₀ h₁ hγ₀ hγ₁ t ∈ U := by
  rcases eq_or_ne t 0 with rfl | ht₀
  · rw [← source_def, source_ofLevel]
    exact hU₀ rfl
  rcases le_or_gt (L₀ - L₁) t with hL | hL
  · rw [ofLevel_apply_of_le _ _ _ _ _ _ _ hL]
    exact hU₁ hL
  obtain ⟨s, hs, hst⟩ := exists_sub_eq_and_ofLevel_apply_eq hγ hφ hφc h₀ h₁ hγ₀ hγ₁ ht₀ hL
  rw [hst]
  exact hU s hs

/-- Beyond the length of `P`, the Moore paths of the `γ k` are eventually at their end points,
uniformly near each time. -/
private theorem exists_mem_nhds_eventually_mapsTo_ofLevel_of_lt {P : MoorePath X} {t : ℝ≥0}
    (hlt : P.length < t) {U : Set X} (hU : U ∈ 𝓝 P.target)
    (hL : Tendsto (fun k ↦ L₀ k - L₁ k) l (𝓝 P.length)) (hx₁ : Tendsto x₁ l (𝓝 P.target)) :
    ∃ V ∈ 𝓝 t, ∀ᶠ k in l, MapsTo (ofLevel (hγ k) (hφ k) (hφc k) (h₀ k) (h₁ k) (hγ₀ k) (hγ₁ k))
      V U := by
  have hr : (P.length : ℝ) < t := NNReal.coe_lt_coe.2 hlt
  refine ⟨Metric.ball t ((t - P.length) / 2), Metric.ball_mem_nhds _ (by linarith), ?_⟩
  filter_upwards [hx₁.eventually hU, hL.eventually
    (gt_mem_nhds (show (P.length : ℝ) < P.length + (t - P.length) / 2 by linarith))]
    with k hk hLk τ hτ
  rw [Metric.mem_ball, NNReal.dist_eq, abs_lt] at hτ
  refine ofLevel_apply_mem _ _ _ _ _ _ _ (fun h ↦ ?_) (fun _ ↦ hk) fun s hs ↦ ?_
  · subst h
    simp only [NNReal.coe_zero] at hτ
    linarith [P.length.coe_nonneg]
  · have := (hφ k).lt_of_tendsto (h₁ k) s
    linarith

/-- Up to the length of `P`, control of the points of the `γ k` at the times close to `t` makes
the Moore paths of the `γ k` eventually close to `P t`, uniformly near `t`. -/
private theorem exists_mem_nhds_eventually_mapsTo_ofLevel_of_le {P : MoorePath X} {t : ℝ≥0}
    (hle : t ≤ P.length) {U : Set X} (hU : U ∈ 𝓝 (P t))
    (hL : Tendsto (fun k ↦ L₀ k - L₁ k) l (𝓝 P.length)) (hx₀ : Tendsto x₀ l (𝓝 P.source))
    (hx₁ : Tendsto x₁ l (𝓝 P.target))
    (hP : ∃ δ > 0, ∀ᶠ k in l, ∀ s, |L₀ k - φ k s - t| < δ → γ k s ∈ U) :
    ∃ V ∈ 𝓝 t, ∀ᶠ k in l, MapsTo (ofLevel (hγ k) (hφ k) (hφc k) (h₀ k) (h₁ k) (hγ₀ k) (hγ₁ k))
      V U := by
  obtain ⟨δ, hδ, hkδ⟩ := hP
  -- Near the time `0`, the Moore paths are at their starting points.
  obtain ⟨r₀, hr₀, h0⟩ : ∃ r₀ > 0, ∀ᶠ k in l, ∀ τ : ℝ≥0, dist τ t < r₀ → τ = 0 → x₀ k ∈ U := by
    rcases eq_or_ne t 0 with rfl | ht
    · exact ⟨1, one_pos, (hx₀.eventually (by rwa [source_def])).mono fun k hk _ _ _ ↦ hk⟩
    · refine ⟨t, NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht), Eventually.of_forall
        fun k τ hτ h ↦ ?_⟩
      subst h
      simp [NNReal.dist_eq] at hτ
  -- Near the length of `P`, the Moore paths are at their end points.
  obtain ⟨r₁, hr₁, h1⟩ : ∃ r₁ > 0, ∀ᶠ k in l, ∀ τ : ℝ≥0, dist τ t < r₁ →
      L₀ k - L₁ k ≤ τ → x₁ k ∈ U := by
    rcases eq_or_lt_of_le hle with h | h
    · subst h
      exact ⟨1, one_pos, (hx₁.eventually (by rwa [target_def])).mono fun k hk _ _ _ ↦ hk⟩
    · have h' : (t : ℝ) < P.length := NNReal.coe_lt_coe.2 h
      refine ⟨(P.length - t) / 2, by linarith, (hL.eventually (lt_mem_nhds
        (show (t : ℝ) + (P.length - t) / 2 < P.length by linarith))).mono
        fun k hk τ hτ hτk ↦ ?_⟩
      rw [NNReal.dist_eq, abs_lt] at hτ
      linarith
  refine ⟨Metric.ball t (min δ (min r₀ r₁)), Metric.ball_mem_nhds _ (by positivity), ?_⟩
  filter_upwards [hkδ, h0, h1] with k hkδ h0 h1 τ hτ
  rw [Metric.mem_ball] at hτ
  refine ofLevel_apply_mem _ _ _ _ _ _ _
    (h0 τ (hτ.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    (h1 τ (hτ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))) fun s hs ↦ hkδ s ?_
  rw [hs, ← NNReal.dist_eq]
  exact hτ.trans_le (min_le_left _ _)

/-- **The convergence criterion for Moore paths parametrized by levels.** The Moore paths of the
paths `γ k`, parametrized by the values of the level functions `φ k`, converge to a Moore path `P`
exactly when their lengths `L₀ k - L₁ k` converge to the length of `P`, their end points converge
to those of `P`, and at every time `t` up to the length of `P`, every neighbourhood of `P t`
eventually contains every point `γ k s` whose time `L₀ k - φ k s` is close to `t`. -/
theorem tendsto_ofLevel_iff {P : MoorePath X} :
    Tendsto (fun k ↦ ofLevel (hγ k) (hφ k) (hφc k) (h₀ k) (h₁ k) (hγ₀ k) (hγ₁ k)) l (𝓝 P) ↔
      Tendsto (fun k ↦ L₀ k - L₁ k) l (𝓝 P.length) ∧ Tendsto x₀ l (𝓝 P.source) ∧
        Tendsto x₁ l (𝓝 P.target) ∧ ∀ t ≤ P.length, ∀ U ∈ 𝓝 (P t),
          ∃ δ > 0, ∀ᶠ k in l, ∀ s, |L₀ k - φ k s - t| < δ → γ k s ∈ U := by
  have hpos (k : ι) : 0 < L₀ k - L₁ k :=
    sub_pos.2 (((hφ k).lt_of_tendsto (h₁ k) 0).trans ((hφ k).gt_of_tendsto (h₀ k) 0))
  constructor
  · intro hP
    refine ⟨?_, by simpa [Function.comp_def] using (continuous_source.tendsto P).comp hP,
      by simpa [Function.comp_def] using (continuous_target.tendsto P).comp hP,
      fun t _ U hU ↦ ?_⟩
    · refine ((NNReal.continuous_coe.tendsto _).comp ((continuous_length.tendsto P).comp hP)).congr
        fun k ↦ ?_
      simp [Real.coe_toNNReal _ (hpos k).le]
    -- Compact-open convergence on the locally compact `[0, ∞)` is continuous convergence.
    obtain ⟨V, hV, hkV⟩ :=
      ContinuousMap.tendsto_nhds_iff_forall_exists_mem_nhds_eventually_mapsTo.1
        ((continuous_toContinuousMap.tendsto P).comp hP) t U hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨δ, hδ, hkV.mono fun k hk s hs ↦ ?_⟩
    have hs₀ : 0 ≤ L₀ k - φ k s := (sub_pos.2 ((hφ k).gt_of_tendsto (h₀ k) s)).le
    have hmem : (L₀ k - φ k s).toNNReal ∈ Metric.ball t δ := by
      rwa [Metric.mem_ball, NNReal.dist_eq, Real.coe_toNNReal _ hs₀]
    simpa using hk (hball hmem)
  · rintro ⟨hL, hx₀, hx₁, hP⟩
    rw [isEmbedding_length_toContinuousMap.tendsto_nhds_iff]
    refine Tendsto.prodMk_nhds ?_
      (ContinuousMap.tendsto_nhds_of_forall_exists_mem_nhds_eventually_mapsTo fun t U hU ↦ ?_)
    · simpa [Function.comp_def] using (continuous_real_toNNReal.tendsto _).comp hL
    rcases lt_or_ge P.length t with hlt | hle
    · rw [P.apply_of_length_le hlt.le] at hU
      exact exists_mem_nhds_eventually_mapsTo_ofLevel_of_lt hγ hφ hφc h₀ h₁ hγ₀ hγ₁ hlt hU hL hx₁
    · exact exists_mem_nhds_eventually_mapsTo_ofLevel_of_le hγ hφ hφc h₀ h₁ hγ₀ hγ₁ hle hU hL hx₀
        hx₁ (hP t hle U hU)

/-- **Convergence to a Moore path covered by the levels and junctions of a broken limit.** Let the
translates `s ↦ γ k (s + τ j k)` converge locally uniformly to paths `g j`, the levels of the
limit, and the translated level functions converge pointwise to strictly antitone `ψ j`, with
`L₀ k → a`. Let `P` be a Moore path whose length is the limit of the lengths `L₀ k - L₁ k`, whose
end points are the limits of the end points of the `γ k`, and whose point at the time `a - ψ j s`
is `g j s`. Suppose that every time `t` of `P` is the time `a - ψ j s` of a level point, or a
junction time: every neighbourhood of `P t` eventually contains the points of `γ k` on the levels
close to `a - t`. Then the Moore paths of the `γ k` parametrized by the values of the `φ k` converge
to `P`. -/
theorem tendsto_ofLevel_of_forall_tendsto_comp_add {J : Type*} {τ : J → ι → ℝ} {g : J → C(ℝ, X)}
    {ψ : J → ℝ → ℝ} (hψ : ∀ j, StrictAnti (ψ j))
    (hg : ∀ j, Tendsto (fun k ↦ ContinuousMap.mk (fun s ↦ γ k (s + τ j k))
      ((hγ k).comp (continuous_add_const (τ j k)))) l (𝓝 (g j)))
    (hψl : ∀ j s, Tendsto (fun k ↦ φ k (s + τ j k)) l (𝓝 (ψ j s))) {P : MoorePath X} {a : ℝ}
    (ha : Tendsto L₀ l (𝓝 a)) (hL : Tendsto (fun k ↦ L₀ k - L₁ k) l (𝓝 P.length))
    (hx₀ : Tendsto x₀ l (𝓝 P.source)) (hx₁ : Tendsto x₁ l (𝓝 P.target))
    (hP : ∀ j s, P (a - ψ j s).toNNReal = g j s)
    (hcover : ∀ t ≤ P.length, (∀ U ∈ 𝓝 (P t), ∃ δ > 0, ∀ᶠ k in l, ∀ s,
      |φ k s - (a - t)| < δ → γ k s ∈ U) ∨ ∃ j s, ψ j s = a - t) :
    Tendsto (fun k ↦ ofLevel (hγ k) (hφ k) (hφc k) (h₀ k) (h₁ k) (hγ₀ k) (hγ₁ k)) l (𝓝 P) := by
  refine (tendsto_ofLevel_iff hγ hφ hφc h₀ h₁ hγ₀ hγ₁).2 ⟨hL, hx₀, hx₁, fun t ht U hU ↦ ?_⟩
  -- Control on the levels close to `a - t` gives control at the times close to `t`.
  suffices h : ∃ δ > 0, ∀ᶠ k in l, ∀ s, |φ k s - (a - t)| < δ → γ k s ∈ U by
    obtain ⟨δ, hδ, hkδ⟩ := h
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    filter_upwards [hkδ, ha.eventually (Metric.ball_mem_nhds a (half_pos hδ))] with k hkδ hak s hs
    refine hkδ s ?_
    rw [Real.dist_eq, abs_lt] at hak
    rw [abs_lt] at hs ⊢
    constructor <;> linarith [hak.1, hak.2, hs.1, hs.2]
  rcases hcover t ht with h | ⟨j, s₀, hs₀⟩
  · exact h U hU
  · have hPt : P t = g j s₀ := by rw [← hP j s₀, hs₀, sub_sub_cancel, Real.toNNReal_coe]
    rw [← hs₀]
    exact exists_pos_eventually_forall_mem_of_tendsto_comp_add hγ hφ (hψ j) (hg j) (hψl j) s₀
      (hPt ▸ hU)

/-- **Convergence to the Moore path of a single level.** If the translates `s ↦ γ k (s + τ k)`
converge locally uniformly to a path `g` from `y₀` to `y₁`, the translated level functions converge
pointwise to a level function `ψ` of `g` with limits `a` and `b`, the levels `L₀ k`, `L₁ k` and end
points of the `γ k` converge to `a`, `b`, `y₀` and `y₁`, and near the levels `a` and `b` the points
of the `γ k` are uniformly close to `y₀` and `y₁`, then the Moore paths of the `γ k` parametrized by
the values of the `φ k` converge to the Moore path of `g` parametrized by the values of `ψ`. -/
theorem tendsto_ofLevel_ofLevel {τ : ι → ℝ} {g : C(ℝ, X)} {ψ : ℝ → ℝ} (hψ : StrictAnti ψ)
    (hψc : Continuous ψ) {a b : ℝ} (hψa : Tendsto ψ atBot (𝓝 a)) (hψb : Tendsto ψ atTop (𝓝 b))
    {y₀ y₁ : X} (hgy₀ : Tendsto g atBot (𝓝 y₀)) (hgy₁ : Tendsto g atTop (𝓝 y₁))
    (hg : Tendsto (fun k ↦ ContinuousMap.mk (fun s ↦ γ k (s + τ k))
      ((hγ k).comp (continuous_add_const (τ k)))) l (𝓝 g))
    (hψl : ∀ s, Tendsto (fun k ↦ φ k (s + τ k)) l (𝓝 (ψ s))) (ha : Tendsto L₀ l (𝓝 a))
    (hb : Tendsto L₁ l (𝓝 b)) (hx₀ : Tendsto x₀ l (𝓝 y₀)) (hx₁ : Tendsto x₁ l (𝓝 y₁))
    (hy₀ : ∀ U ∈ 𝓝 y₀, ∃ δ > 0, ∀ᶠ k in l, ∀ s, |φ k s - a| < δ → γ k s ∈ U)
    (hy₁ : ∀ U ∈ 𝓝 y₁, ∃ δ > 0, ∀ᶠ k in l, ∀ s, |φ k s - b| < δ → γ k s ∈ U) :
    Tendsto (fun k ↦ ofLevel (hγ k) (hφ k) (hφc k) (h₀ k) (h₁ k) (hγ₀ k) (hγ₁ k)) l
      (𝓝 (ofLevel g.continuous hψ hψc hψa hψb hgy₀ hgy₁)) := by
  set P := ofLevel g.continuous hψ hψc hψa hψb hgy₀ hgy₁
  have hab : b < a := (hψ.lt_of_tendsto hψb 0).trans (hψ.gt_of_tendsto hψa 0)
  have hlen : (P.length : ℝ) = a - b := by
    rw [length_ofLevel, Real.coe_toNNReal _ (sub_pos.2 hab).le]
  refine tendsto_ofLevel_of_forall_tendsto_comp_add hγ hφ hφc h₀ h₁ hγ₀ hγ₁ (J := Unit)
    (fun _ ↦ hψ) (fun _ ↦ hg) (fun _ ↦ hψl) ha (hlen ▸ ha.sub hb) (by rwa [source_ofLevel])
    (by rwa [target_ofLevel]) (fun _ s ↦ ofLevel_apply_sub ..) fun t ht ↦ ?_
  have ht' : (t : ℝ) ≤ a - b := hlen ▸ NNReal.coe_le_coe.2 ht
  rcases eq_or_ne t 0 with rfl | ht₀
  · -- The starting point, on the level `a`.
    left
    rw [← source_def, source_ofLevel, NNReal.coe_zero, sub_zero]
    exact hy₀
  rcases eq_or_lt_of_le ht' with ht₁ | ht₁
  · -- The end point, on the level `b`.
    left
    rw [ofLevel_apply_of_le _ _ _ _ _ _ _ ht₁.ge, ht₁, sub_sub_cancel]
    exact hy₁
  · -- A time strictly inside, on a level of `ψ`.
    obtain ⟨s, hs⟩ : a - t ∈ range ψ := by
      rw [hψ.range_eq_Ioo_of_tendsto hψc hψa hψb]
      exact ⟨by linarith, by linarith [NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht₀)]⟩
    exact .inr ⟨(), s, hs⟩

/-- The concatenation of the Moore paths of a path `g₀` with levels from `a` to `m` and of a path
`g₁` with levels from `m` to `b` is parametrized by the levels of both: its point at the time
`a - ψ₀ s` is `g₀ s`, and its point at the time `a - ψ₁ s` is `g₁ s`. -/
private theorem trans_ofLevel_apply_sub {g₀ g₁ : C(ℝ, X)} {ψ₀ ψ₁ : ℝ → ℝ} {a m b : ℝ}
    {y₀ y₁ y₁' y₂ : X} (hψ₀ : StrictAnti ψ₀) (hψ₀c : Continuous ψ₀)
    (hψ₀a : Tendsto ψ₀ atBot (𝓝 a)) (hψ₀m : Tendsto ψ₀ atTop (𝓝 m))
    (hg₀y₀ : Tendsto g₀ atBot (𝓝 y₀)) (hg₀y₁ : Tendsto g₀ atTop (𝓝 y₁)) (hψ₁ : StrictAnti ψ₁)
    (hψ₁c : Continuous ψ₁) (hψ₁m : Tendsto ψ₁ atBot (𝓝 m))
    (hψ₁b : Tendsto ψ₁ atTop (𝓝 b)) (hg₁y₁ : Tendsto g₁ atBot (𝓝 y₁'))
    (hg₁y₂ : Tendsto g₁ atTop (𝓝 y₂))
    (hP : (ofLevel g₀.continuous hψ₀ hψ₀c hψ₀a hψ₀m hg₀y₀ hg₀y₁).target =
      (ofLevel g₁.continuous hψ₁ hψ₁c hψ₁m hψ₁b hg₁y₁ hg₁y₂).source) (j : Fin 2) (s : ℝ) :
    ((ofLevel g₀.continuous hψ₀ hψ₀c hψ₀a hψ₀m hg₀y₀ hg₀y₁).trans
      (ofLevel g₁.continuous hψ₁ hψ₁c hψ₁m hψ₁b hg₁y₁ hg₁y₂) hP) (a - ![ψ₀, ψ₁] j s).toNNReal =
      ![g₀, g₁] j s := by
  have ham : m < a := (hψ₀.lt_of_tendsto hψ₀m 0).trans (hψ₀.gt_of_tendsto hψ₀a 0)
  have hlen₀ : ((ofLevel g₀.continuous hψ₀ hψ₀c hψ₀a hψ₀m hg₀y₀ hg₀y₁).length : ℝ) = a - m := by
    rw [length_ofLevel, Real.coe_toNNReal _ (sub_pos.2 ham).le]
  fin_cases j
  · -- The level points of `g₀` come first.
    have hs : (a - ψ₀ s).toNNReal ≤
        (ofLevel g₀.continuous hψ₀ hψ₀c hψ₀a hψ₀m hg₀y₀ hg₀y₁).length := by
      rw [← NNReal.coe_le_coe, hlen₀, Real.coe_toNNReal _ (sub_pos.2
        (hψ₀.gt_of_tendsto hψ₀a s)).le]
      linarith [hψ₀.lt_of_tendsto hψ₀m s]
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [trans_apply_of_le _ _ hP hs]
    exact ofLevel_apply_sub ..
  · -- Those of `g₁` come after the length of the first path.
    have hs : (a - ψ₁ s).toNNReal = (ofLevel g₀.continuous hψ₀ hψ₀c hψ₀a hψ₀m hg₀y₀ hg₀y₁).length +
        (m - ψ₁ s).toNNReal := by
      rw [← NNReal.coe_inj, NNReal.coe_add, hlen₀, Real.coe_toNNReal _ (sub_pos.2
        ((hψ₁.gt_of_tendsto hψ₁m s).trans ham)).le, Real.coe_toNNReal _ (sub_pos.2
        (hψ₁.gt_of_tendsto hψ₁m s)).le]
      ring
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hs, trans_apply_length_add]
    exact ofLevel_apply_sub ..

/-- **A sequence breaking once converges to the concatenation of the Moore paths of its two
levels.** Let the translates `s ↦ γ k (s + τ₀ k)` and `s ↦ γ k (s + τ₁ k)` converge locally
uniformly to paths `g₀` from `y₀` to `y₁` and `g₁` from `y₁` to `y₂`, the translated level
functions converge pointwise to level functions `ψ₀` of `g₀` from `a` to `m` and `ψ₁` of `g₁` from
`m` to `b`, and the levels and end points of the `γ k` converge to `a`, `b`, `y₀` and `y₂`. If near
the levels `a`, `m` and `b` the points of the `γ k` are uniformly close to `y₀`, `y₁` and `y₂`,
then the Moore paths of the `γ k` parametrized by the values of the `φ k` converge to the
concatenation of the Moore paths of `g₀` and `g₁`. -/
theorem tendsto_ofLevel_trans {τ₀ τ₁ : ι → ℝ} {g₀ g₁ : C(ℝ, X)} {ψ₀ ψ₁ : ℝ → ℝ}
    (hψ₀ : StrictAnti ψ₀) (hψ₀c : Continuous ψ₀) (hψ₁ : StrictAnti ψ₁) (hψ₁c : Continuous ψ₁)
    {a m b : ℝ} (hψ₀a : Tendsto ψ₀ atBot (𝓝 a)) (hψ₀m : Tendsto ψ₀ atTop (𝓝 m))
    (hψ₁m : Tendsto ψ₁ atBot (𝓝 m)) (hψ₁b : Tendsto ψ₁ atTop (𝓝 b)) {y₀ y₁ y₂ : X}
    (hg₀y₀ : Tendsto g₀ atBot (𝓝 y₀)) (hg₀y₁ : Tendsto g₀ atTop (𝓝 y₁))
    (hg₁y₁ : Tendsto g₁ atBot (𝓝 y₁)) (hg₁y₂ : Tendsto g₁ atTop (𝓝 y₂))
    (hg₀ : Tendsto (fun k ↦ ContinuousMap.mk (fun s ↦ γ k (s + τ₀ k))
      ((hγ k).comp (continuous_add_const (τ₀ k)))) l (𝓝 g₀))
    (hg₁ : Tendsto (fun k ↦ ContinuousMap.mk (fun s ↦ γ k (s + τ₁ k))
      ((hγ k).comp (continuous_add_const (τ₁ k)))) l (𝓝 g₁))
    (hψ₀l : ∀ s, Tendsto (fun k ↦ φ k (s + τ₀ k)) l (𝓝 (ψ₀ s)))
    (hψ₁l : ∀ s, Tendsto (fun k ↦ φ k (s + τ₁ k)) l (𝓝 (ψ₁ s))) (ha : Tendsto L₀ l (𝓝 a))
    (hb : Tendsto L₁ l (𝓝 b)) (hx₀ : Tendsto x₀ l (𝓝 y₀)) (hx₁ : Tendsto x₁ l (𝓝 y₂))
    (hy₀ : ∀ U ∈ 𝓝 y₀, ∃ δ > 0, ∀ᶠ k in l, ∀ s, |φ k s - a| < δ → γ k s ∈ U)
    (hy₁ : ∀ U ∈ 𝓝 y₁, ∃ δ > 0, ∀ᶠ k in l, ∀ s, |φ k s - m| < δ → γ k s ∈ U)
    (hy₂ : ∀ U ∈ 𝓝 y₂, ∃ δ > 0, ∀ᶠ k in l, ∀ s, |φ k s - b| < δ → γ k s ∈ U) :
    Tendsto (fun k ↦ ofLevel (hγ k) (hφ k) (hφc k) (h₀ k) (h₁ k) (hγ₀ k) (hγ₁ k)) l
      (𝓝 ((ofLevel g₀.continuous hψ₀ hψ₀c hψ₀a hψ₀m hg₀y₀ hg₀y₁).trans
        (ofLevel g₁.continuous hψ₁ hψ₁c hψ₁m hψ₁b hg₁y₁ hg₁y₂)
        (by rw [target_ofLevel, source_ofLevel]))) := by
  set P₀ := ofLevel g₀.continuous hψ₀ hψ₀c hψ₀a hψ₀m hg₀y₀ hg₀y₁
  set P₁ := ofLevel g₁.continuous hψ₁ hψ₁c hψ₁m hψ₁b hg₁y₁ hg₁y₂
  have hP : P₀.target = P₁.source := by rw [target_ofLevel, source_ofLevel]
  have ham : m < a := (hψ₀.lt_of_tendsto hψ₀m 0).trans (hψ₀.gt_of_tendsto hψ₀a 0)
  have hmb : b < m := (hψ₁.lt_of_tendsto hψ₁b 0).trans (hψ₁.gt_of_tendsto hψ₁m 0)
  have hlen₀ : (P₀.length : ℝ) = a - m := by
    rw [length_ofLevel, Real.coe_toNNReal _ (sub_pos.2 ham).le]
  have hlen : ((P₀.trans P₁ hP).length : ℝ) = a - b := by
    rw [length_trans, NNReal.coe_add, hlen₀, length_ofLevel,
      Real.coe_toNNReal _ (sub_pos.2 hmb).le]
    ring
  refine tendsto_ofLevel_of_forall_tendsto_comp_add hγ hφ hφc h₀ h₁ hγ₀ hγ₁
    (τ := ![τ₀, τ₁]) (g := ![g₀, g₁]) (ψ := ![ψ₀, ψ₁]) (Fin.forall_fin_two.2 ⟨hψ₀, hψ₁⟩)
    (Fin.forall_fin_two.2 ⟨hg₀, hg₁⟩) (Fin.forall_fin_two.2 ⟨hψ₀l, hψ₁l⟩) ha (hlen ▸ ha.sub hb)
    (by rwa [source_trans, source_ofLevel]) (by rwa [target_trans, target_ofLevel])
    (trans_ofLevel_apply_sub hψ₀ hψ₀c hψ₀a hψ₀m hg₀y₀ hg₀y₁ hψ₁ hψ₁c hψ₁m hψ₁b hg₁y₁ hg₁y₂ hP)
    fun t ht ↦ ?_
  have ht' : (t : ℝ) ≤ a - b := hlen ▸ NNReal.coe_le_coe.2 ht
  rcases eq_or_ne t 0 with rfl | ht₀
  · -- The starting point, on the level `a`.
    left
    rw [← source_def, source_trans, source_ofLevel, NNReal.coe_zero, sub_zero]
    exact hy₀
  have htpos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht₀)
  rcases lt_trichotomy (t : ℝ) (a - m) with htm | htm | htm
  · -- A time on a level of `ψ₀`.
    obtain ⟨s, hs⟩ : a - t ∈ range ψ₀ := by
      rw [hψ₀.range_eq_Ioo_of_tendsto hψ₀c hψ₀a hψ₀m]
      exact ⟨by linarith, by linarith⟩
    exact .inr ⟨0, s, hs⟩
  · -- The junction point, on the level `m`.
    left
    have htP : t = P₀.length := NNReal.coe_injective (htm.trans hlen₀.symm)
    rw [htP, trans_apply_of_le _ _ hP le_rfl, ← target_def, target_ofLevel, ← htP, htm,
      sub_sub_cancel]
    exact hy₁
  rcases eq_or_lt_of_le ht' with htb | htb
  · -- The end point, on the level `b`.
    left
    rw [apply_of_length_le _ (by rw [← NNReal.coe_le_coe, hlen, htb]), target_trans,
      target_ofLevel, htb, sub_sub_cancel]
    exact hy₂
  · -- A time on a level of `ψ₁`.
    obtain ⟨s, hs⟩ : a - t ∈ range ψ₁ := by
      rw [hψ₁.range_eq_Ioo_of_tendsto hψ₁c hψ₁m hψ₁b]
      exact ⟨by linarith, by linarith⟩
    exact .inr ⟨1, s, hs⟩

end MoorePath

end TauCeti
