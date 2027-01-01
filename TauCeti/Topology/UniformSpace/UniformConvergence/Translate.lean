/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Locally uniform limits of translates along a strip

Let `u i` be a family of maps continuous on a set `F ⊆ ℝ × β`, and translate `u i` along the
first coordinate by the parameter `s_i`. If the translated windows `[a + s_i, b + s_i] × T`
eventually lie in `F`, the translates `z ↦ u i (z + (s_i, 0))` are eventually continuous on
`[a, b] × T`. When they converge locally uniformly on the strip `ℝ × T` and `T` is compact, the
convergence is uniform on each window and the limit is continuous there
(`TauCeti.tendstoUniformlyOn_Icc_prod_comp_add_and_continuousOn`). A relation
`u i (r + s_i, t₀) = u i (r + s_i, t₁)` holding eventually passes to the limit
(`TauCeti.apply_eq_apply_of_tendstoLocallyUniformlyOn_comp_add`), as for boundary conditions
along the end.

This is the setting of translates along a cylindrical end, as for Floer cylinders: of a single
map `u i = u`, or of a sequence of solutions translated along their necks.

Fields on the strip that agree up to the translation by `2R` of a long neck, for every long neck,
are eventually constant in `s` at both ends, so they converge uniformly there to the same field
(`TauCeti.tendstoUniformlyOn_of_eq_translate`). This is how the coefficient fields of the two
pieces of an operator glued along a neck are seen to have matching ends.

The translates `z ↦ f (z.1 + c, z.2)` of one map, continuous on the strip `ℝ × T` with uniform
limits at both ends, depend continuously on `c` in the topology of uniform convergence on the strip
(`TauCeti.tendstoUniformlyOn_comp_fst_add_nhds`).
-/

public section

open Filter Set Topology

namespace TauCeti

variable {ι β γ : Type*} [TopologicalSpace β] [AddZeroClass β]
  [UniformSpace γ] {l : Filter ι} {s : ι → ℝ} {T : Set β} {F : Set (ℝ × β)} {u : ι → ℝ × β → γ}
  {v : ℝ × β → γ}

/-- Let `u i` be eventually continuous on `F`, and let the translated window
`[a + s_i, b + s_i] × T` eventually lie in `F`. If the translates `z ↦ u i (z + (s_i, 0))` converge
locally uniformly on the strip `ℝ × T` to `v`, and `T` is compact, then on the window `[a, b] × T`
the translates converge uniformly to `v`, they are eventually continuous, and `v` is
continuous. -/
theorem tendstoUniformlyOn_Icc_prod_comp_add_and_continuousOn [l.NeBot] {a b : ℝ}
    (hT : IsCompact T) (hu : ∀ᶠ i in l, ContinuousOn (u i) F)
    (hW : ∀ᶠ i in l, Icc (a + s i) (b + s i) ×ˢ T ⊆ F)
    (hv : TendstoLocallyUniformlyOn (fun i z ↦ u i (z + (s i, 0))) v l ((univ : Set ℝ) ×ˢ T)) :
    TendstoUniformlyOn (fun i z ↦ u i (z + (s i, 0))) v l (Icc a b ×ˢ T) ∧
      (∀ᶠ i in l, ContinuousOn (fun z ↦ u i (z + (s i, 0))) (Icc a b ×ˢ T)) ∧
      ContinuousOn v (Icc a b ×ˢ T) := by
  have hUC : TendstoUniformlyOn (fun i z ↦ u i (z + (s i, 0))) v l (Icc a b ×ˢ T) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_Icc.prod hT)).1
      (hv.mono (prod_mono (subset_univ _) le_rfl))
  have hcont : ∀ᶠ i in l, ContinuousOn (fun z ↦ u i (z + (s i, 0))) (Icc a b ×ˢ T) := by
    filter_upwards [hW, hu] with i hi hui
    have hadd : Continuous fun z : ℝ × β ↦ z + (s i, 0) :=
      ((continuous_fst.add (continuous_const (y := s i))).prodMk continuous_snd).congr fun z ↦ by
        ext <;> simp
    refine hui.comp hadd.continuousOn fun z hz ↦ hi ?_
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hz
    exact ⟨⟨by simp [h₁], by simp [h₂]⟩, by simpa using h₃⟩
  exact ⟨hUC, hcont, hUC.continuousOn hcont.frequently⟩

omit [AddZeroClass β] in
/-- **Translation is continuous in the uniform topology.** Let `f` be continuous on the strip
`ℝ × T`, with `T` compact, and let the slices `f (r, ·)` converge uniformly on `T` as `r → -∞` and
as `r → ∞`. Then the translates `z ↦ f (z.1 + c, z.2)` converge uniformly on the strip to the
translate by `c₀` as `c → c₀`. -/
theorem tendstoUniformlyOn_comp_fst_add_nhds (hT : IsCompact T) {f : ℝ × β → γ}
    (hf : ContinuousOn f (univ ×ˢ T)) {gm gp : β → γ}
    (hm : TendstoUniformlyOn (fun r t ↦ f (r, t)) gm atBot T)
    (hp : TendstoUniformlyOn (fun r t ↦ f (r, t)) gp atTop T) (c₀ : ℝ) :
    TendstoUniformlyOn (fun c z ↦ f (z.1 + c, z.2)) (fun z ↦ f (z.1 + c₀, z.2)) (𝓝 c₀)
      (univ ×ˢ T) := by
  intro U hU
  obtain ⟨V, hV, hVs, hVU⟩ := comp_symm_mem_uniformity_sets hU
  obtain ⟨a, ha⟩ := eventually_atBot.1 (hm V hV)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hp V hV)
  -- Far out along the ends, both translates are close to the limit. The rest of the strip is
  -- compact.
  have hcomp : IsCompact (Icc (a - 1 - c₀) (b + 1 - c₀) ×ˢ T) := isCompact_Icc.prod hT
  have hcont : ContinuousOn (Function.uncurry fun (c : ℝ) (z : ℝ × β) ↦ f (z.1 + c, z.2))
      (univ ×ˢ (Icc (a - 1 - c₀) (b + 1 - c₀) ×ˢ T)) :=
    hf.comp (by fun_prop) fun p hp ↦ ⟨mem_univ _, hp.2.2⟩
  obtain ⟨W, hW, hWU⟩ := IsCompact.mem_uniformity_of_prod hcomp hcont (mem_univ c₀)
    (symm_le_uniformity hU)
  rw [nhdsWithin_univ] at hW
  filter_upwards [hW, Metric.ball_mem_nhds c₀ one_pos] with c hcW hc z hz
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hc
  by_cases h₁ : z.1 + c₀ < a - 1
  · exact hVU ⟨gm z.2, hVs.symm _ _ (ha _ (by linarith) z.2 hz.2), ha _ (by linarith) z.2 hz.2⟩
  by_cases h₂ : b + 1 < z.1 + c₀
  · exact hVU ⟨gp z.2, hVs.symm _ _ (hb _ (by linarith) z.2 hz.2), hb _ (by linarith) z.2 hz.2⟩
  exact hWU c hcW z ⟨⟨by linarith, by linarith⟩, hz.2⟩

/-- If the translates `z ↦ u i (z + (s_i, 0))` converge locally uniformly on the strip `ℝ × T`
to `v`, and the values `u i (r + s_i, t₀)` and `u i (r + s_i, t₁)` at two points `t₀, t₁ ∈ T`
eventually agree, then `v (r, t₀) = v (r, t₁)`. For instance, a boundary condition
`u i (s, 0) = u i (s, 1)` along a cylindrical end passes to the limit of the translates. -/
theorem apply_eq_apply_of_tendstoLocallyUniformlyOn_comp_add [l.NeBot] [T2Space γ] {t₀ t₁ : β}
    (ht₀ : t₀ ∈ T) (ht₁ : t₁ ∈ T) (r : ℝ)
    (hper : ∀ᶠ i in l, u i (r + s i, t₀) = u i (r + s i, t₁))
    (hv : TendstoLocallyUniformlyOn (fun i z ↦ u i (z + (s i, 0))) v l ((univ : Set ℝ) ×ˢ T)) :
    v (r, t₀) = v (r, t₁) := by
  refine tendsto_nhds_unique ((hv.tendsto_at ⟨mem_univ r, ht₀⟩).congr' ?_)
    (hv.tendsto_at ⟨mem_univ r, ht₁⟩)
  filter_upwards [hper] with i hi
  simpa using hi

/-- **Fields that agree up to the translation by `2R`.** Let `M` and `N` be fields on the strip
such that, for every `R ≥ T₀ + 1`, `M(s, t) = N(s - 2R, t)` whenever `T₀ < s < 2R`. Then `M(s, ·)`
as `s → ∞` and `N(s, ·)` as `s → -∞` are eventually the field `N(-T₀ - 2, ·)`, so both converge
to it uniformly. -/
theorem tendstoUniformlyOn_of_eq_translate {E : Type*} [UniformSpace E] {T₀ : ℝ}
    (hT₀ : 0 ≤ T₀) {M N : ℝ × ℝ → E}
    (h : ∀ R, T₀ + 1 ≤ R → ∀ ζ : ℝ × ℝ, T₀ < ζ.1 → ζ.1 < 2 * R → M ζ = N (ζ.1 - 2 * R, ζ.2)) :
    TendstoUniformlyOn (fun s t ↦ M (s, t)) (fun t ↦ N (-T₀ - 2, t)) atTop (Icc 0 1) ∧
      TendstoUniformlyOn (Function.curry N) (fun t ↦ N (-T₀ - 2, t)) atBot (Icc 0 1) := by
  -- `N(σ, t)` for `σ ≤ -T₀ - 1` is `M(T₀ + 1, t)`, with `R = (T₀ + 1 - σ) / 2`.
  have hconst (σ : ℝ) (hσ : σ ≤ -T₀ - 1) (t : ℝ) : N (σ, t) = M (T₀ + 1, t) := by
    rw [h ((T₀ + 1 - σ) / 2) (by linarith) (T₀ + 1, t) (by dsimp only; linarith)
      (by dsimp only; linarith)]
    congr 2
    dsimp only
    ring
  refine ⟨fun U hU ↦ ?_, fun U hU ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop T₀] with s hs t _
    rw [h ((s + T₀ + 2) / 2) (by linarith) (s, t) hs (by dsimp only; linarith),
      show (s, t).1 - 2 * ((s + T₀ + 2) / 2) = -T₀ - 2 by dsimp only; ring]
    exact refl_mem_uniformity hU
  · filter_upwards [eventually_le_atBot (-T₀ - 2)] with σ hσ t _
    rw [Function.curry_apply, hconst σ (by linarith), hconst (-T₀ - 2) (by linarith)]
    exact refl_mem_uniformity hU

end TauCeti
