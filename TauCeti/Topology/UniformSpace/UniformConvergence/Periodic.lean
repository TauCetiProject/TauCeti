/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Topology.ContinuousOn.JointLimit
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Uniform convergence of maps periodic in the second variable

A family of functions of period `c > 0` that converges uniformly on one period `[0, c]` to a
function of period `c` converges uniformly on the whole line, or more generally on any Archimedean
linearly ordered additive group (`Function.Periodic.tendstoUniformly_of_tendstoUniformlyOn_Icc`).
For normed targets, a bound on `[0, c]` by a rate tending to zero suffices
(`Function.Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le`). In a Hausdorff space the limit
is automatically of period `c`, even for pointwise convergence (`Function.Periodic.of_tendsto`).

In particular, let `u : α × ℝ → V` have period `c > 0` in its second variable, and let the loops
`t ↦ u (s, t)` converge uniformly on one period `[0, c]` to a continuous loop `x` of period `c`
along a filter `l` in `s`. By periodicity the convergence is uniform on all of `ℝ`, so `u` converges
to `x t` jointly in `(s, t)` along `l ×ˢ 𝓝 t` (`TauCeti.tendsto_prod_of_tendstoUniformlyOn_Icc`).
Conversely, joint convergence along `l ×ˢ 𝓝 t` for every `t` implies uniform convergence of the
loops on `ℝ` (`TauCeti.tendstoUniformly_of_forall_tendsto_prod`). Applied to the translates of one
function, this shows that a continuous periodic function on `ℝ` is uniformly continuous
(`Function.Periodic.uniformContinuous_of_continuous`).

This is how a Floer cylinder `u : ℝ × S¹ → V`, lifted to a map of period one in `t`, converging
uniformly to periodic orbits at its ends, is seen to converge to them along the ends of the plane.

On the whole plane, maps `w_n : ℝ × ℝ → W` of period `c > 0` in `t` that converge locally uniformly
and are eventually uniformly close to fixed loops near both ends `s → ±∞` converge uniformly
(`TauCeti.tendstoUniformly_of_forall_exists_eventually_dist_le`). This is how a sequence of
Floer cylinders that converges locally uniformly, with no breaking at the ends, is seen to converge
uniformly on the whole cylinder.
-/

public section

open Filter Set Function
open scoped Topology Uniformity

namespace Function

/-- A pointwise limit of functions of period `c` with values in a Hausdorff space has period `c`. -/
theorem Periodic.of_tendsto {ι α β : Type*} [TopologicalSpace α] [T2Space α] [Add β]
    {l : Filter ι} [l.NeBot] {f : ι → β → α} {g : β → α} {c : β}
    (hf : ∀ᶠ i in l, Periodic (f i) c) (h : ∀ t, Tendsto (fun i ↦ f i t) l (𝓝 (g t))) :
    Periodic g c := fun t ↦
  tendsto_nhds_unique (h (t + c)) ((h t).congr' (hf.mono fun _ hi ↦ (hi t).symm))

/-- A family of functions of period `c > 0` converging uniformly on one period `[0, c]` to a
function of period `c` converges uniformly on the whole domain, which may be any Archimedean
linearly ordered additive group. -/
theorem Periodic.tendstoUniformly_of_tendstoUniformlyOn_Icc {ι α β : Type*} [UniformSpace α]
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β] [Archimedean β]
    {l : Filter ι} {f : ι → β → α} {g : β → α} {c : β} (hf : ∀ i, Periodic (f i) c)
    (hg : Periodic g c) (hc : 0 < c) (h : TendstoUniformlyOn f g l (Icc 0 c)) :
    TendstoUniformly f g l := fun U hU ↦ by
  filter_upwards [h U hU] with i hi x
  have hp : Periodic (fun t ↦ (g t, f i t)) c := fun t ↦ by simp only [hg t, hf i t]
  obtain ⟨y, hy, he⟩ := hp.exists_mem_Ico₀ hc x
  rw [he]
  exact hi y (Ico_subset_Icc_self hy)

/-- A family of functions of period `p > 0` which, eventually along `l`, are within `c i` of a
function of period `p` on one period `[0, p]`, for a rate `c` tending to zero along `l`, converges
uniformly. The domain may be any Archimedean linearly ordered additive group. -/
theorem Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le {ι β E : Type*}
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β] [Archimedean β]
    [SeminormedAddCommGroup E] {f : ι → β → E} {g : β → E} {p : β} (hp : 0 < p)
    (hf : ∀ i, Periodic (f i) p) (hg : Periodic g p) {l : Filter ι} {c : ι → ℝ}
    (hc : Tendsto c l (𝓝 0)) (h : ∀ᶠ i in l, ∀ t ∈ Icc 0 p, ‖f i t - g t‖ ≤ c i) :
    TendstoUniformly f g l := by
  refine Periodic.tendstoUniformly_of_tendstoUniformlyOn_Icc hf hg hp
    (TauCeti.tendstoUniformlyOn_of_dist_le hc (h.mono fun _ hi t ht ↦ ?_))
  rw [dist_eq_norm]
  exact hi t ht

end Function

namespace TauCeti

/-- A map `u` of period `c > 0` in its second variable whose loops `t ↦ u (s, t)` converge
uniformly on `[0, c]` to a continuous loop `x` of period `c` along a filter `l` in `s` converges to
`x t` jointly in `(s, t)`. -/
theorem tendsto_prod_of_tendstoUniformlyOn_Icc {α V : Type*} [UniformSpace V] {u : α × ℝ → V}
    {c : ℝ} (hc : 0 < c) (hper : ∀ s t, u (s, t + c) = u (s, t)) {x : ℝ → V} (hx : Continuous x)
    (hxper : Periodic x c) {l : Filter α}
    (h : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 c)) (t : ℝ) :
    Tendsto u (l ×ˢ 𝓝 t) (𝓝 (x t)) := by
  -- By periodicity, the convergence is uniform in `t ∈ ℝ`, also along `l ×ˢ 𝓝 t`.
  have hU : TendstoUniformly (fun q : α × ℝ ↦ fun t ↦ u (q.1, t)) x (l ×ˢ 𝓝 t) := fun U hU ↦
    tendsto_fst.eventually
      (Periodic.tendstoUniformly_of_tendstoUniformlyOn_Icc (fun s t ↦ hper s t) hxper hc h U hU)
  exact hU.tendsto_comp hx.continuousAt tendsto_snd

/-- If a map `u` of period `c > 0` in its second variable converges to `x t` jointly in `(s, t)`
along `l ×ˢ 𝓝 t`, for every `t`, then its loops `t ↦ u (s, t)` converge to `x` uniformly on `ℝ`.
Neither continuity nor periodicity of `x` is assumed: the first follows from the convergence, and
so does the second, up to inseparable points. -/
theorem tendstoUniformly_of_forall_tendsto_prod {α V : Type*} [UniformSpace V] {u : α × ℝ → V}
    {c : ℝ} (hc : 0 < c) (hper : ∀ s t, u (s, t + c) = u (s, t)) {x : ℝ → V} {l : Filter α}
    (h : ∀ t, Tendsto u (l ×ˢ 𝓝 t) (𝓝 (x t))) :
    TendstoUniformly (fun s t ↦ u (s, t)) x l := by
  rcases l.eq_or_neBot with rfl | _
  · exact fun _ _ ↦ eventually_bot
  have hx : Continuous x := continuousOn_univ.1 <|
    continuousOn_of_tendsto_prod (G := fun s t ↦ u (s, t)) fun t _ ↦ by simpa using h t
  have hloc : TendstoLocallyUniformly (fun s t ↦ u (s, t)) x l :=
    tendstoLocallyUniformly_iff_forall_tendsto.2 fun t ↦
      (((hx.tendsto t).comp tendsto_snd).prodMk_nhds (h t)).mono_right (nhds_le_uniformity _)
  -- In the separation quotient limits are unique, so there `x` has period `c`.
  have hpt (t : ℝ) : Tendsto (fun s ↦ SeparationQuotient.mk (u (s, t))) l
      (𝓝 (SeparationQuotient.mk (x t))) :=
    (SeparationQuotient.continuous_mk.tendsto _).comp
      ((h t).comp (tendsto_id.prodMk tendsto_const_nhds))
  have hxper : Periodic (SeparationQuotient.mk ∘ x) c :=
    .of_tendsto (.of_forall fun s t ↦ congrArg SeparationQuotient.mk (hper s t)) hpt
  have hq : TendstoUniformly (fun s t ↦ SeparationQuotient.mk (u (s, t)))
      (SeparationQuotient.mk ∘ x) l :=
    Periodic.tendstoUniformly_of_tendstoUniformlyOn_Icc
      (fun s t ↦ congrArg SeparationQuotient.mk (hper s t)) hxper hc
      (SeparationQuotient.uniformContinuous_mk.comp_tendstoUniformlyOn
        (hloc.tendstoUniformlyOn isCompact_Icc))
  -- The uniformity of `V` is induced from the separation quotient.
  intro U hU
  rw [← SeparationQuotient.isUniformInducing_mk.comap_uniformity] at hU
  obtain ⟨W, hW, hWU⟩ := mem_comap.1 hU
  exact (hq W hW).mono fun s hs t ↦ hWU (hs t)

end TauCeti

namespace Function

/-- A continuous function on `ℝ` of period `c ≠ 0` with values in a uniform space is uniformly
continuous. -/
theorem Periodic.uniformContinuous_of_continuous {V : Type*} [UniformSpace V] {f : ℝ → V} {c : ℝ}
    (hp : Periodic f c) (hc : c ≠ 0) (hf : Continuous f) : UniformContinuous f := by
  have hp' : Periodic f |c| := abs_by_cases (Periodic f) hp hp.neg
  -- The functions `t ↦ f (s + t)` converge to `f` uniformly as `s → 0`.
  have h := TauCeti.tendstoUniformly_of_forall_tendsto_prod (l := 𝓝 (0 : ℝ))
    (u := fun p : ℝ × ℝ ↦ f (p.1 + p.2)) (abs_pos.2 hc) (fun s t ↦ by rw [← add_assoc, hp'])
    fun t ↦ by
      rw [← nhds_prod_eq]
      exact (hf.comp' continuous_add).tendsto' (0, t) (f t) (by simp)
  rw [UniformContinuous, uniformity_eq_comap_nhds_zero ℝ]
  simpa [comp_def] using (tendstoUniformly_iff_tendsto.1 h).comp
    ((tendsto_comap (f := fun x : ℝ × ℝ ↦ x.2 - x.1)).prodMk (tendsto_top (f := Prod.fst)))

end Function

namespace TauCeti

/-- Maps `w_n : ℝ × ℝ → W` of period `c > 0` in `t` that converge locally uniformly along a filter
`l` to `v`, also of period `c` in `t`, and that are eventually uniformly close to loops `y₋` and
`y₊` near the two ends `s → -∞` and `s → ∞`, converge uniformly. -/
theorem tendstoUniformly_of_forall_exists_eventually_dist_le {ι W : Type*}
    [PseudoMetricSpace W] {l : Filter ι} {w : ι → ℝ × ℝ → W} {v : ℝ × ℝ → W} {ym yp : ℝ → W}
    {c : ℝ} (hc : 0 < c) (hlim : TendstoLocallyUniformly w v l)
    (hwper : ∀ n s t, w n (s, t + c) = w n (s, t)) (hvper : ∀ s t, v (s, t + c) = v (s, t))
    (hm : ∀ δ > 0, ∃ T, ∀ᶠ n in l, ∀ s, s ≤ -T → ∀ t ∈ Icc (0 : ℝ) c,
      dist (w n (s, t)) (ym t) ≤ δ)
    (hp : ∀ δ > 0, ∃ T, ∀ᶠ n in l, ∀ s, T ≤ s → ∀ t ∈ Icc (0 : ℝ) c,
      dist (w n (s, t)) (yp t) ≤ δ) :
    TendstoUniformly w v l := by
  rcases l.eq_or_neBot with rfl | _
  · exact fun _ _ ↦ eventually_bot
  have hpt (z : ℝ × ℝ) : Tendsto (fun n ↦ w n z) l (𝓝 (v z)) :=
    (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ z)
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  obtain ⟨Tm, hTm⟩ := hm (ε / 3) (by positivity)
  obtain ⟨Tp, hTp⟩ := hp (ε / 3) (by positivity)
  have hcore := Metric.tendstoUniformlyOn_iff.1 (tendstoLocallyUniformly_iff_forall_isCompact.1 hlim
    (Icc (-Tm) Tp ×ˢ Icc 0 c) (isCompact_Icc.prod isCompact_Icc)) ε hε
  filter_upwards [hTm, hTp, hcore] with n hnm hnp hnc ⟨s, t⟩
  -- Reduce to `t ∈ [0, c)` by periodicity.
  have hper : Periodic (fun t ↦ (v (s, t), w n (s, t))) c := fun t ↦ by
    simp only [hvper s t, hwper n s t]
  obtain ⟨t', ht', heq⟩ := hper.exists_mem_Ico₀ hc t
  have hf : t' ∈ Icc (0 : ℝ) c := Ico_subset_Icc_self ht'
  simp only [Prod.ext_iff] at heq
  rw [heq.1, heq.2]
  -- At the ends both `w_n` and `v` are `ε / 3`-close to the limit loop.
  have hend {y : W} (hy : ∀ᶠ k in l, dist (w k (s, t')) y ≤ ε / 3)
      (hyn : dist (w n (s, t')) y ≤ ε / 3) : dist (v (s, t')) (w n (s, t')) < ε := by
    have hv := le_of_tendsto ((hpt (s, t')).dist tendsto_const_nhds) hy
    linarith [dist_triangle_right (v (s, t')) (w n (s, t')) y]
  rcases le_or_gt s (-Tm) with hs | hs
  · exact hend (hTm.mono fun k hk ↦ hk s hs _ hf) (hnm s hs _ hf)
  rcases le_or_gt Tp s with hs' | hs'
  · exact hend (hTp.mono fun k hk ↦ hk s hs' _ hf) (hnp s hs' _ hf)
  · exact hnc _ ⟨⟨hs.le, hs'.le⟩, hf⟩

end TauCeti
