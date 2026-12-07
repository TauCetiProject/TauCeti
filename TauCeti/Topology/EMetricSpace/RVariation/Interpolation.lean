/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.EMetricSpace.RVariation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Interpolation of variation

The interpolation estimate bounds the `q`-variation by the geometric mean of the
`p`-variation and the oscillation, for `0 < p ≤ q`. Consequently, uniform convergence
with uniformly bounded `p`-variation implies convergence in `q`-variation for `1 ≤ p < q`.
This permits approximating irregular paths in a slightly weaker variation topology.

The estimate follows the finite-increment argument in Lyons–Caruana–Lévy,
*Differential Equations Driven by Rough Paths*, Lemma 1.13, p. 9.
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {α E : Type*} [LinearOrder α]

/-- Interpolation between finite variation and oscillation. No finiteness assumption on
either factor is required; the estimate takes values in the extended nonnegative reals. -/
theorem rEVariationOn_le_interpolate [EDist E] {p q : ℝ≥0} (hp : 0 < p) (hpq : p ≤ q)
    (f : α → E) (s : Set α) :
    rEVariationOn (q : ℝ≥0∞) f s ≤
      rEVariationOn (p : ℝ≥0∞) f s ^ ((p : ℝ) / q) *
        rEVariationOn ⊤ f s ^ (1 - (p : ℝ) / q) := by
  have hp' : (0 : ℝ) < p := hp
  have hq' : (0 : ℝ) < q := hp.trans_le hpq
  have hpq' : (p : ℝ) ≤ q := hpq
  rw [rEVariationOn_le_iff (by exact_mod_cast hq'.ne') ENNReal.coe_ne_top]
  intro n u hu hus
  simp only [ENNReal.coe_toReal]
  have hosc (i : ℕ) : edist (f (u (i + 1))) (f (u i)) ≤ rEVariationOn ⊤ f s := by
    rw [rEVariationOn_top]
    exact le_iSup_of_le (⟨u (i + 1), hus _⟩, ⟨u i, hus _⟩) le_rfl
  have hsum : ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ (q : ℝ) ≤
      (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ (p : ℝ)) *
        rEVariationOn ⊤ f s ^ ((q : ℝ) - p) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc edist (f (u (i + 1))) (f (u i)) ^ (q : ℝ)
        = edist (f (u (i + 1))) (f (u i)) ^ (p : ℝ) *
            edist (f (u (i + 1))) (f (u i)) ^ ((q : ℝ) - p) := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ hp'.le (sub_nonneg.2 hpq'),
                add_sub_cancel]
      _ ≤ _ := by gcongr; exact hosc i
  have hpbound := rEVariationOn.sum_le (by exact_mod_cast hp.ne') ENNReal.coe_ne_top f n hu hus
  simp only [ENNReal.coe_toReal] at hpbound
  calc (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ (q : ℝ)) ^ (q : ℝ)⁻¹
      ≤ ((∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ (p : ℝ)) *
          rEVariationOn ⊤ f s ^ ((q : ℝ) - p)) ^ (q : ℝ)⁻¹ :=
        ENNReal.rpow_le_rpow hsum (inv_nonneg.2 hq'.le)
    _ = ((∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ (p : ℝ)) ^
          (p : ℝ)⁻¹) ^ ((p : ℝ) / q) * rEVariationOn ⊤ f s ^ (1 - (p : ℝ) / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq'.le),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 2 <;> field_simp
    _ ≤ _ := by gcongr

section Convergence

variable {ι : Type*} [SeminormedAddCommGroup E] {l : Filter ι}
    {f : ι → α → E} {g : α → E} {s : Set α}

/-- Uniform convergence makes the oscillation of the error tend to zero. -/
theorem tendsto_rEVariationOn_top_sub (hlim : TendstoUniformlyOn f g l s) :
    Tendsto (fun i ↦ rEVariationOn ⊤ (fun x ↦ f i x - g x) s) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  filter_upwards [EMetric.tendstoUniformlyOn_iff.1 hlim (ε / 2) hε2] with i hi
  rw [rEVariationOn_top]
  refine iSup_le fun j ↦ ?_
  calc edist (f i j.1 - g j.1) (f i j.2 - g j.2)
      ≤ edist (f i j.1 - g j.1) 0 + edist 0 (f i j.2 - g j.2) := edist_triangle _ 0 _
    _ ≤ ε / 2 + ε / 2 := by
      gcongr
      · simpa [edist_dist, dist_eq_norm, norm_sub_rev] using (hi j.1 j.1.property).le
      · simpa [edist_dist, dist_eq_norm, norm_sub_rev] using (hi j.2 j.2.property).le
    _ = ε := ENNReal.add_halves ε

/-- Uniform convergence with a uniform finite bound on the `p`-variation of the errors
implies convergence in `q`-variation for every `q > p > 0`. -/
theorem tendsto_rEVariationOn_sub_of_bounded {p q : ℝ≥0} (hp : 0 < p) (hpq : p < q)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∀ᶠ i in l, rEVariationOn (p : ℝ≥0∞) (fun x ↦ f i x - g x) s ≤ C)
    (hlim : TendstoUniformlyOn f g l s) :
    Tendsto (fun i ↦ rEVariationOn (q : ℝ≥0∞) (fun x ↦ f i x - g x) s) l (𝓝 0) := by
  have hp' : (0 : ℝ) < p := hp
  have hq' : (0 : ℝ) < q := hp.trans hpq
  have hpow : 0 < 1 - (p : ℝ) / q := sub_pos.2 ((div_lt_one hq').2 hpq)
  have hCp : C ^ ((p : ℝ) / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (div_nonneg hp'.le hq'.le) hC
  have hzero := (tendsto_rEVariationOn_top_sub hlim).ennrpow_const (1 - (p : ℝ) / q)
  rw [ENNReal.zero_rpow_of_pos hpow] at hzero
  have hmajor := ENNReal.Tendsto.const_mul hzero (Or.inr hCp)
  rw [mul_zero] at hmajor
  apply tendsto_const_nhds.squeeze' hmajor (.of_forall fun _ ↦ bot_le) _
  filter_upwards [hbound] with i hi
  exact (rEVariationOn_le_interpolate hp hpq.le _ s).trans (by gcongr)

/-- A uniformly convergent family with uniformly bounded `p`-variation converges in
every strictly higher `q`-variation. The limit automatically has the same `p`-variation
bound, so it need not be assumed separately. -/
theorem tendsto_rEVariationOn_sub_of_tendstoUniformlyOn {p q : ℝ≥0} (hp : 1 ≤ p)
    (hpq : p < q) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∀ᶠ i in l, rEVariationOn (p : ℝ≥0∞) (f i) s ≤ C)
    (hlim : TendstoUniformlyOn f g l s) :
    Tendsto (fun i ↦ rEVariationOn (q : ℝ≥0∞) (fun x ↦ f i x - g x) s) l (𝓝 0) := by
  by_cases hl : l = ⊥
  · simp [hl]
  have : NeBot l := ⟨hl⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hg : rEVariationOn (p : ℝ≥0∞) g s ≤ C :=
    rEVariationOn_le_of_tendsto (by exact_mod_cast hp0.ne') ENNReal.coe_ne_top
      (fun x hx ↦ hlim.tendsto_at hx) hbound
  apply tendsto_rEVariationOn_sub_of_bounded hp0 hpq (C := C + C) (by finiteness) _ hlim
  filter_upwards [hbound] with i hi
  exact (rEVariationOn.sub_le hp (f i) g s).trans (add_le_add hi hg)

end Convergence

end TauCeti
