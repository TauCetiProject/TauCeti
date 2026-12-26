/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Topology.MetricSpace.BoxCountingDimension

import Mathlib.Topology.Instances.Rat
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Box-counting dimension calculus and the harmonic sequence

Calculus of the upper and lower box-counting dimensions defined in
`TauCeti.Topology.MetricSpace.BoxCountingDimension`: finite-union stability, closure invariance,
distortion under Hölder, Lipschitz, antilipschitz and bi-Lipschitz maps, the dimension of bounded
sets with nonempty interior in finite-dimensional real normed spaces, and the exact dimensions of
`{0} ∪ {(n + 1) ^ (-α)}` (`α > 0`), including the harmonic sequence `{0} ∪ {1 / (n + 1)}` of
dimension `1 / 2`.

## Main results

* `TauCeti.lowerBoxDim_le_of_frequently_le_mul`, `TauCeti.le_lowerBoxDim_of_eventually_mul_le`,
  `TauCeti.le_upperBoxDim_of_frequently_mul_le`: power-law criteria up to nonzero finite factors.
* `TauCeti.upperBoxDim_biUnion`, `TauCeti.upperBoxDim_iUnion`, `TauCeti.upperBoxDim_sUnion`:
  finite stability of `upperBoxDim` (extending binary `upperBoxDim_union`).
* `TauCeti.coveringNumber_closure_le`, `TauCeti.upperBoxDim_closure`, `TauCeti.lowerBoxDim_closure`:
  closure invariance of both box-counting dimensions.
* `TauCeti.coveringNumber_image_le_of_holderOnWith`, `TauCeti.upperBoxDim_image_le`,
  `TauCeti.lowerBoxDim_image_le`: `HolderOnWith C r f A` (`r > 0`) divides both dimensions by `r`.
* `TauCeti.upperBoxDim_image_le_of_lipschitzOnWith`,
  `TauCeti.lowerBoxDim_image_le_of_lipschitzOnWith`,
  `TauCeti.le_upperBoxDim_image_of_antilipschitzWith_domRestrict`,
  `TauCeti.le_lowerBoxDim_image_of_antilipschitzWith_domRestrict`,
  `TauCeti.upperBoxDim_image_eq_of_leftInvOn`, `TauCeti.lowerBoxDim_image_eq_of_leftInvOn`,
  `TauCeti.upperBoxDim_image_of_isometry`, `TauCeti.lowerBoxDim_image_of_isometry`,
  `TauCeti.upperBoxDim_image_of_continuousLinearEquiv`,
  `TauCeti.lowerBoxDim_image_of_continuousLinearEquiv`: Lipschitz, bi-Lipschitz, isometric, and
  linear-equivalence behaviour.
* `TauCeti.upperBoxDim_le_finrank_of_isBounded`,
  `TauCeti.lowerBoxDim_eq_finrank_of_isBounded_nonempty_interior`,
  `TauCeti.upperBoxDim_eq_finrank_of_isBounded_nonempty_interior`: bounded sets in a
  finite-dimensional real normed space have `upperBoxDim ≤ finrank ℝ E`, with equality for both
  dimensions when the interior is nonempty.
* `TauCeti.boxDim_rpow_neg`, `TauCeti.boxDim_harmonic`, `TauCeti.dimH_harmonic_lt_lowerBoxDim`,
  `TauCeti.iSup_upperBoxDim_lt_lowerBoxDim_iUnion`: `{0} ∪ {(n + 1) ^ (-α)}` (`α > 0`) has both
  dimensions `(α + 1)⁻¹`; `{0} ∪ {1 / (n + 1)}` has box-counting dimension `1 / 2` and `dimH = 0`.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Section 1.1 (closure
  invariance, Examples 1.1.2 and 1.1.4) and Example 1.2.7 (comparison with Hausdorff dimension).
-/

public section

open Filter Metric MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti

section ScalingCriteria
variable {X : Type*} [PseudoEMetricSpace X] {A : Set X}

/-- A frequent bound `N(ε, A) ≤ C ε ^ (-d)` with finite `C` bounds `lowerBoxDim A` by `d`. -/
theorem lowerBoxDim_le_of_frequently_le_mul {C : ℝ≥0∞} (hC : C ≠ ∞) {d : ℝ≥0}
    (h : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, (coveringNumber ε A : ℝ≥0∞) ≤ C * (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)) :
    lowerBoxDim A ≤ d :=
  lowerBoxDim_le_iff.2 fun _ hd' =>
    h.mp ((ENNReal.eventually_mul_inv_rpow_le hC
      (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd'))).mono fun _ h₂ h₁ => h₁.trans h₂)

private theorem eventually_lt_mul_inv_rpow {C : ℝ≥0∞} (hC : C ≠ 0) {d' d : ℝ≥0} (hd : d' < d) :
    ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, (ε : ℝ≥0∞)⁻¹ ^ (d' : ℝ) < C * (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by
  set c : ℝ≥0∞ := min C 1
  have hc₀ : c ≠ 0 := (lt_min (pos_iff_ne_zero.2 hC) zero_lt_one).ne'
  have hc_top : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  filter_upwards [ENNReal.eventually_mul_inv_rpow_le
      (ENNReal.mul_ne_top (a := 2) ENNReal.ofNat_ne_top (ENNReal.inv_ne_top.2 hc₀))
      (NNReal.coe_lt_coe.2 hd),
    self_mem_nhdsWithin] with ε hε (hεpos : (0 : ℝ≥0) < ε)
  have hε0 : (ε : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 hεpos.ne')
  have hlt : (ε : ℝ≥0∞)⁻¹ ^ (d' : ℝ) < 2 * (ε : ℝ≥0∞)⁻¹ ^ (d' : ℝ) := by
    simpa only [one_mul] using ENNReal.mul_lt_mul_left
      (ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.coe_ne_top) hε0).ne'
      (ENNReal.rpow_ne_top_of_nonneg d'.coe_nonneg hε0) ENNReal.one_lt_two
  refine hlt.trans_le ?_
  calc 2 * (ε : ℝ≥0∞)⁻¹ ^ (d' : ℝ) = c * (2 * c⁻¹ * (ε : ℝ≥0∞)⁻¹ ^ (d' : ℝ)) := by
        rw [← mul_assoc, mul_left_comm, ENNReal.mul_inv_cancel hc₀ hc_top, mul_one]
    _ ≤ c * (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := mul_le_mul_right hε c
    _ ≤ C * (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := mul_le_mul_left (min_le_left _ _) _

/-- An eventual lower bound `C ε ^ (-d) ≤ N(ε, A)` with `C ≠ 0` gives `d ≤ lowerBoxDim A`. -/
theorem le_lowerBoxDim_of_eventually_mul_le {C : ℝ≥0∞} (hC : C ≠ 0) {d : ℝ≥0}
    (h : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, C * (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) ≤ coveringNumber ε A) :
    (d : ℝ≥0∞) ≤ lowerBoxDim A := by
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨d', hAd', hd'd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  obtain ⟨ε, hle, hge, hstrict⟩ :=
    ((frequently_coveringNumber_le_of_lowerBoxDim_lt hAd').and_eventually
      (h.and (eventually_lt_mul_inv_rpow hC (ENNReal.coe_lt_coe.1 hd'd)))).exists
  exact (hle.trans_lt hstrict).not_ge hge

/-- A frequent lower bound `C ε ^ (-d) ≤ N(ε, A)` with `C ≠ 0` gives `d ≤ upperBoxDim A`. -/
theorem le_upperBoxDim_of_frequently_mul_le {C : ℝ≥0∞} (hC : C ≠ 0) {d : ℝ≥0}
    (h : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, C * (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) ≤ coveringNumber ε A) :
    (d : ℝ≥0∞) ≤ upperBoxDim A := by
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨d', hAd', hd'd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  obtain ⟨ε, hge, hle, hstrict⟩ := (h.and_eventually
    ((eventually_coveringNumber_le_of_upperBoxDim_lt hAd').and
      (eventually_lt_mul_inv_rpow hC (ENNReal.coe_lt_coe.1 hd'd)))).exists
  exact (hle.trans_lt hstrict).not_ge hge

private theorem upperBoxDim_eq_zero_of_ediam_eq_zero (h : ediam A = 0) : upperBoxDim A = 0 :=
  le_antisymm (upperBoxDim_le_of_eventually (d := 0) <| Eventually.of_forall fun ε => by
    simpa using ENat.toENNReal_le.2 (coveringNumber_le_one_of_ediam_le (by simp [h] : ediam A ≤ ε)))
    bot_le

end ScalingCriteria

section FiniteUnion
variable {X : Type*} [PseudoEMetricSpace X]

/-- Finite stability of the upper box-counting dimension for indexed unions over a finite set. -/
theorem upperBoxDim_biUnion {ι : Type*} {I : Set ι} (hI : I.Finite) (s : ι → Set X) :
    upperBoxDim (⋃ i ∈ I, s i) = ⨆ i ∈ I, upperBoxDim (s i) := by
  induction I, hI using Set.Finite.induction_on with
  | empty => simp
  | @insert a I _ _ ih => rw [biUnion_insert, upperBoxDim_union, ih, iSup_insert]

/-- Finite stability of the upper box-counting dimension for unions indexed by a finite type. -/
theorem upperBoxDim_iUnion {ι : Sort*} [Finite ι] (s : ι → Set X) :
    upperBoxDim (⋃ i, s i) = ⨆ i, upperBoxDim (s i) := by
  have h1 : (⋃ i : ι, s i) = ⋃ i ∈ (univ : Set (PLift ι)), s i.down := by
    ext x; simp [PLift.exists]
  have h2 : (⨆ i : ι, upperBoxDim (s i)) = ⨆ i ∈ (univ : Set (PLift ι)), upperBoxDim (s i.down) :=
    le_antisymm (iSup_le fun i => le_iSup₂_of_le ⟨i⟩ (mem_univ _) le_rfl)
      (iSup₂_le fun i _ => le_iSup (fun j => upperBoxDim (s j)) i.down)
  rw [h1, h2, upperBoxDim_biUnion Set.finite_univ]

/-- Finite stability of the upper box-counting dimension for a finite family of sets. -/
theorem upperBoxDim_sUnion {S : Set (Set X)} (hS : S.Finite) :
    upperBoxDim (⋃₀ S) = ⨆ s ∈ S, upperBoxDim s := by rw [sUnion_eq_biUnion, upperBoxDim_biUnion hS]

/-- The lower box-counting dimension of any union dominates the supremum of its pieces. -/
theorem iSup_lowerBoxDim_le_lowerBoxDim_iUnion {ι : Sort*} (s : ι → Set X) :
    ⨆ i, lowerBoxDim (s i) ≤ lowerBoxDim (⋃ i, s i) :=
  iSup_le fun i => lowerBoxDim_mono (subset_iUnion s i)

end FiniteUnion

section Closure
variable {X : Type*} [PseudoEMetricSpace X]

/-- Any finite `ε`-cover of `A` by closed balls also covers `closure A`. -/
theorem coveringNumber_closure_le (ε : ℝ≥0) (A : Set X) :
    coveringNumber ε (closure A) ≤ coveringNumber ε A := by
  by_cases hA : coveringNumber ε A = ⊤
  · simp [hA]
  have hcov : IsCover ε (closure A) (minimalCover ε A) :=
    isCover_iff_subset_iUnion_closedEBall.2 <|
      closure_minimal (isCover_iff_subset_iUnion_closedEBall.1 (isCover_minimalCover hA))
        (finite_minimalCover.isClosed_biUnion fun _ _ => isClosed_closedEBall)
  exact (hcov.coveringNumber_le_encard (minimalCover_subset.trans subset_closure)).trans_eq
    (encard_minimalCover hA)

/-- Taking the closure preserves `upperBoxDim` (Bishop and Peres, Section 1.1). -/
@[simp]
theorem upperBoxDim_closure (A : Set X) : upperBoxDim (closure A) = upperBoxDim A :=
  le_antisymm (upperBoxDim_le_iff.2 fun _ hd =>
    (eventually_coveringNumber_le_of_upperBoxDim_lt hd).mono fun ε hε =>
      (ENat.toENNReal_le.2 (coveringNumber_closure_le ε A)).trans hε)
    (upperBoxDim_mono subset_closure)

/-- Taking the closure preserves `lowerBoxDim` (Bishop and Peres, Section 1.1). -/
@[simp]
theorem lowerBoxDim_closure (A : Set X) : lowerBoxDim (closure A) = lowerBoxDim A :=
  le_antisymm (lowerBoxDim_le_iff.2 fun _ hd =>
    (frequently_coveringNumber_le_of_lowerBoxDim_lt hd).mono fun ε hε =>
      (ENat.toENNReal_le.2 (coveringNumber_closure_le ε A)).trans hε)
    (lowerBoxDim_mono subset_closure)

end Closure

section Maps
variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- A map `HolderOnWith C r f A` satisfies `N(C ε ^ r, f '' A) ≤ N(ε, A)`. -/
theorem coveringNumber_image_le_of_holderOnWith {C r : ℝ≥0} {f : X → Y} {A : Set X}
    (h : HolderOnWith C r f A) (ε : ℝ≥0) :
    coveringNumber (C * ε ^ (r : ℝ)) (f '' A) ≤ coveringNumber ε A := by
  by_cases hA : coveringNumber ε A = ⊤
  · simp [hA]
  have hcov : IsCover (C * ε ^ (r : ℝ)) (f '' A) (f '' minimalCover ε A) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hxc⟩ := isCover_minimalCover hA hx
    refine ⟨f c, ⟨c, hc, rfl⟩, (h x hx c (minimalCover_subset hc)).trans ?_⟩
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg ε r.coe_nonneg]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow hxc r.coe_nonneg) _
  exact (hcov.coveringNumber_le_encard (image_mono minimalCover_subset)).trans <|
    (encard_image_le f _).trans_eq (encard_minimalCover hA)

private theorem tendsto_holderScale {C r : ℝ≥0} (hC : 0 < C) (hr : 0 < r) :
    Tendsto (fun ε : ℝ≥0 => C * ε ^ (r : ℝ)) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨(((NNReal.continuous_rpow_const r.coe_nonneg).const_mul C).tendsto' 0 0
      (by simp [NNReal.zero_rpow (NNReal.coe_pos.2 hr).ne'])).mono_left nhdsWithin_le_nhds,
    by filter_upwards [self_mem_nhdsWithin] with ε hε; exact mul_pos hC (NNReal.rpow_pos hε)⟩

private theorem tendsto_holderInvScale {C r : ℝ≥0} (hC : 0 < C) (hr : 0 < r) :
    Tendsto (fun δ : ℝ≥0 => (δ / C) ^ ((r : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) :=
  have hrpos : 0 < (r : ℝ)⁻¹ := inv_pos.2 (NNReal.coe_pos.2 hr)
  tendsto_nhdsWithin_iff.2 ⟨((NNReal.continuous_rpow_const hrpos.le).tendsto' 0 0
    (NNReal.zero_rpow hrpos.ne')).comp ((((continuous_mul_const C⁻¹).tendsto' 0 0
      (zero_mul C⁻¹)).congr fun δ => (div_eq_mul_inv δ C).symm).mono_left nhdsWithin_le_nhds),
    by filter_upwards [self_mem_nhdsWithin] with δ hδ; exact NNReal.rpow_pos (div_pos hδ hC)⟩

private theorem inv_holderInvScale_rpow {C r d₀ δ : ℝ≥0} (hC : 0 < C) (hr : 0 < r)
    (hδ : 0 < δ) :
    ((((δ / C) ^ ((r : ℝ)⁻¹) : ℝ≥0) : ℝ≥0∞)⁻¹) ^ ((d₀ * r : ℝ≥0) : ℝ) =
      (C : ℝ≥0∞) ^ (d₀ : ℝ) * (δ : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := by
  have hφ : 0 < (δ / C) ^ ((r : ℝ)⁻¹) := NNReal.rpow_pos (div_pos hδ hC)
  have hexp : (r : ℝ)⁻¹ * ((d₀ * r : ℝ≥0) : ℝ) = (d₀ : ℝ) := by
    rw [NNReal.coe_mul]; field_simp [(NNReal.coe_pos.2 hr).ne']
  have h1 : (((δ / C) ^ ((r : ℝ)⁻¹))⁻¹) ^ ((d₀ * r : ℝ≥0) : ℝ) = C ^ (d₀ : ℝ) * δ⁻¹ ^ (d₀ : ℝ) := by
    rw [NNReal.inv_rpow, ← NNReal.rpow_mul, hexp, ← NNReal.inv_rpow, inv_div, div_eq_mul_inv,
      NNReal.mul_rpow]
  rw [← ENNReal.coe_inv hφ.ne', ← ENNReal.coe_rpow_of_nonneg _ (d₀ * r).coe_nonneg, h1,
    ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ d₀.coe_nonneg,
    ENNReal.coe_rpow_of_nonneg _ d₀.coe_nonneg, ENNReal.coe_inv hδ.ne']

private theorem eventually_coveringNumber_le_of_scale {A : Set X} {B : Set Y} {C r d₀ d : ℝ≥0}
    (hC : 0 < C) (hr : 0 < r) (hd : d₀ < d)
    (hcov : ∀ ε : ℝ≥0, coveringNumber (C * ε ^ (r : ℝ)) B ≤ coveringNumber ε A) :
    ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0,
      (coveringNumber ((δ / C) ^ ((r : ℝ)⁻¹)) A : ℝ≥0∞) ≤
          ((((δ / C) ^ ((r : ℝ)⁻¹) : ℝ≥0) : ℝ≥0∞)⁻¹) ^ ((d₀ * r : ℝ≥0) : ℝ) →
        (coveringNumber δ B : ℝ≥0∞) ≤ (δ : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by
  have hCtop : (C : ℝ≥0∞) ^ (d₀ : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg d₀.coe_nonneg ENNReal.coe_ne_top
  filter_upwards [ENNReal.eventually_mul_inv_rpow_le hCtop (NNReal.coe_lt_coe.2 hd),
    self_mem_nhdsWithin] with δ hδ_abs hδpos hA
  have hscale : C * ((δ / C) ^ ((r : ℝ)⁻¹)) ^ (r : ℝ) = δ := by
    rw [← NNReal.rpow_mul, inv_mul_cancel₀ (NNReal.coe_pos.2 hr).ne', NNReal.rpow_one,
      mul_div_cancel₀ _ hC.ne']
  calc (coveringNumber δ B : ℝ≥0∞)
      = coveringNumber (C * ((δ / C) ^ ((r : ℝ)⁻¹)) ^ (r : ℝ)) B := by rw [hscale]
    _ ≤ coveringNumber ((δ / C) ^ ((r : ℝ)⁻¹)) A := ENat.toENNReal_le.2 (hcov _)
    _ ≤ ((((δ / C) ^ ((r : ℝ)⁻¹) : ℝ≥0) : ℝ≥0∞)⁻¹) ^ ((d₀ * r : ℝ≥0) : ℝ) := hA
    _ = (C : ℝ≥0∞) ^ (d₀ : ℝ) * (δ : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := inv_holderInvScale_rpow hC hr hδpos
    _ ≤ (δ : ℝ≥0∞)⁻¹ ^ (d : ℝ) := hδ_abs

private theorem upperBoxDim_le_div_of_coveringNumber_le {A : Set X} {B : Set Y} {C r : ℝ≥0}
    (hC : 0 < C) (hr : 0 < r)
    (hcov : ∀ ε : ℝ≥0, coveringNumber (C * ε ^ (r : ℝ)) B ≤ coveringNumber ε A) :
    upperBoxDim B ≤ upperBoxDim A / r := by
  refine upperBoxDim_le_iff.2 fun d hd => ?_
  obtain ⟨d₀, hAd₀, hd₀d⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hd
  have hAd₀r : upperBoxDim A < (d₀ * r : ℝ≥0) := by
    rw [ENNReal.coe_mul]
    exact (ENNReal.div_lt_iff (.inl (ENNReal.coe_ne_zero.2 hr.ne'))
      (.inl ENNReal.coe_ne_top)).1 hAd₀
  exact ((tendsto_holderInvScale hC hr).eventually
    (eventually_coveringNumber_le_of_upperBoxDim_lt hAd₀r)).mp
    (eventually_coveringNumber_le_of_scale hC hr (ENNReal.coe_lt_coe.1 hd₀d) hcov)

private theorem lowerBoxDim_le_div_of_coveringNumber_le {A : Set X} {B : Set Y} {C r : ℝ≥0}
    (hC : 0 < C) (hr : 0 < r)
    (hcov : ∀ ε : ℝ≥0, coveringNumber (C * ε ^ (r : ℝ)) B ≤ coveringNumber ε A) :
    lowerBoxDim B ≤ lowerBoxDim A / r := by
  refine lowerBoxDim_le_iff.2 fun d hd => ?_
  obtain ⟨d₀, hAd₀, hd₀d⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hd
  have hAd₀r : lowerBoxDim A < (d₀ * r : ℝ≥0) := by
    rw [ENNReal.coe_mul]
    exact (ENNReal.div_lt_iff (.inl (ENNReal.coe_ne_zero.2 hr.ne'))
      (.inl ENNReal.coe_ne_top)).1 hAd₀
  have hfreq : ∃ᶠ δ : ℝ≥0 in 𝓝[>] 0,
      (coveringNumber ((δ / C) ^ ((r : ℝ)⁻¹)) A : ℝ≥0∞) ≤
        ((((δ / C) ^ ((r : ℝ)⁻¹) : ℝ≥0) : ℝ≥0∞)⁻¹) ^ ((d₀ * r : ℝ≥0) : ℝ) :=
    (tendsto_holderScale hC hr).frequently
      ((frequently_coveringNumber_le_of_lowerBoxDim_lt hAd₀r).mono fun ε hε => by
        have hinv : (C * ε ^ (r : ℝ) / C) ^ ((r : ℝ)⁻¹) = ε := by
          rw [mul_div_cancel_left₀ _ hC.ne', ← NNReal.rpow_mul,
            mul_inv_cancel₀ (NNReal.coe_pos.2 hr).ne', NNReal.rpow_one]
        simpa only [hinv] using hε)
  exact hfreq.mp (eventually_coveringNumber_le_of_scale hC hr (ENNReal.coe_lt_coe.1 hd₀d) hcov)

private theorem ediam_image_eq_zero_of_holderOnWith_zero {r : ℝ≥0} {f : X → Y} {A : Set X}
    (h : HolderOnWith 0 r f A) : ediam (f '' A) = 0 :=
  le_antisymm (ediam_le_iff.2 <| by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; simpa using h x hx y hy)
    bot_le

/-- A map Hölder of exponent `r > 0` on `A` divides `upperBoxDim` by at most `r`. -/
theorem upperBoxDim_image_le {C r : ℝ≥0} {f : X → Y} {A : Set X}
    (h : HolderOnWith C r f A) (hr : 0 < r) : upperBoxDim (f '' A) ≤ upperBoxDim A / r := by
  rcases eq_or_ne C 0 with rfl | hC
  · rw [upperBoxDim_eq_zero_of_ediam_eq_zero (ediam_image_eq_zero_of_holderOnWith_zero h)]
    exact zero_le
  · exact upperBoxDim_le_div_of_coveringNumber_le (pos_iff_ne_zero.2 hC) hr
      (coveringNumber_image_le_of_holderOnWith h)

/-- A map Hölder of exponent `r > 0` on `A` divides `lowerBoxDim` by at most `r`. -/
theorem lowerBoxDim_image_le {C r : ℝ≥0} {f : X → Y} {A : Set X}
    (h : HolderOnWith C r f A) (hr : 0 < r) : lowerBoxDim (f '' A) ≤ lowerBoxDim A / r := by
  rcases eq_or_ne C 0 with rfl | hC
  · exact (lowerBoxDim_le_upperBoxDim.trans_eq
      (upperBoxDim_eq_zero_of_ediam_eq_zero (ediam_image_eq_zero_of_holderOnWith_zero h))).trans
      zero_le
  · exact lowerBoxDim_le_div_of_coveringNumber_le (pos_iff_ne_zero.2 hC) hr
      (coveringNumber_image_le_of_holderOnWith h)

/-- A map Lipschitz on `A` does not increase `upperBoxDim A`. -/
theorem upperBoxDim_image_le_of_lipschitzOnWith {K : ℝ≥0} {f : X → Y} {A : Set X}
    (h : LipschitzOnWith K f A) : upperBoxDim (f '' A) ≤ upperBoxDim A := by
  simpa using upperBoxDim_image_le h.holderOnWith zero_lt_one

/-- A map Lipschitz on `A` does not increase `lowerBoxDim A`. -/
theorem lowerBoxDim_image_le_of_lipschitzOnWith {K : ℝ≥0} {f : X → Y} {A : Set X}
    (h : LipschitzOnWith K f A) : lowerBoxDim (f '' A) ≤ lowerBoxDim A := by
  simpa using lowerBoxDim_image_le h.holderOnWith zero_lt_one

/-- A globally Lipschitz map does not increase `upperBoxDim`. -/
theorem upperBoxDim_image_le_of_lipschitzWith {K : ℝ≥0} {f : X → Y} (h : LipschitzWith K f)
    (A : Set X) : upperBoxDim (f '' A) ≤ upperBoxDim A :=
  upperBoxDim_image_le_of_lipschitzOnWith h.lipschitzOnWith

/-- A globally Lipschitz map does not increase `lowerBoxDim`. -/
theorem lowerBoxDim_image_le_of_lipschitzWith {K : ℝ≥0} {f : X → Y} (h : LipschitzWith K f)
    (A : Set X) : lowerBoxDim (f '' A) ≤ lowerBoxDim A :=
  lowerBoxDim_image_le_of_lipschitzOnWith h.lipschitzOnWith

/-- If `f` is `K`-antilipschitz on `A`, then `N(K ε, A) ≤ N(ε, f '' A)`. -/
theorem coveringNumber_le_coveringNumber_image_of_antilipschitzWith_domRestrict {K : ℝ≥0}
    {f : X → Y} {A : Set X} (h : AntilipschitzWith K (A.domRestrict f)) (ε : ℝ≥0) :
    coveringNumber (K * ε) A ≤ coveringNumber ε (f '' A) := by
  by_cases hA : coveringNumber ε (f '' A) = ⊤
  · simp [hA]
  let C := minimalCover ε (f '' A)
  have hpre : ∀ c : C, ∃ a ∈ A, f a = c := fun c => minimalCover_subset c.property
  choose g hgA hgf using hpre
  have hcov : IsCover (K * ε) A (range g) := fun x hx => by
    obtain ⟨c, hc, hfc⟩ := isCover_minimalCover hA (mem_image_of_mem f hx)
    refine ⟨g ⟨c, hc⟩, mem_range_self _, ?_⟩
    have hdist : edist x (g ⟨c, hc⟩) ≤ K * edist (f x) (f (g ⟨c, hc⟩)) :=
      h ⟨x, hx⟩ ⟨g ⟨c, hc⟩, hgA ⟨c, hc⟩⟩
    rw [hgf ⟨c, hc⟩] at hdist
    exact hdist.trans (by rw [ENNReal.coe_mul]; exact mul_le_mul_right hfc _)
  calc coveringNumber (K * ε) A ≤ (range g).encard :=
        hcov.coveringNumber_le_encard (range_subset_iff.2 hgA)
    _ ≤ (univ : Set C).encard := by
        simpa only [image_univ] using encard_image_le g (univ : Set C)
    _ = C.encard := by rw [encard_univ, ENat.card_coe_set_eq]
    _ = coveringNumber ε (f '' A) := encard_minimalCover hA

private theorem ediam_eq_zero_of_antilipschitzWith_zero {f : X → Y} {A : Set X}
    (h : AntilipschitzWith 0 (A.domRestrict f)) : ediam A = 0 :=
  le_antisymm (ediam_le_iff.2 fun x hx y hy => by simpa using h ⟨x, hx⟩ ⟨y, hy⟩) bot_le

/-- A map antilipschitz on `A` does not decrease `upperBoxDim A`. -/
theorem le_upperBoxDim_image_of_antilipschitzWith_domRestrict {K : ℝ≥0} {f : X → Y} {A : Set X}
    (h : AntilipschitzWith K (A.domRestrict f)) : upperBoxDim A ≤ upperBoxDim (f '' A) := by
  rcases eq_or_ne K 0 with rfl | hK
  · rw [upperBoxDim_eq_zero_of_ediam_eq_zero (ediam_eq_zero_of_antilipschitzWith_zero h)]
    exact zero_le
  · simpa using upperBoxDim_le_div_of_coveringNumber_le (pos_iff_ne_zero.2 hK) zero_lt_one fun ε =>
      by simpa only [NNReal.coe_one, NNReal.rpow_one] using
        coveringNumber_le_coveringNumber_image_of_antilipschitzWith_domRestrict h ε

/-- A map antilipschitz on `A` does not decrease `lowerBoxDim A`. -/
theorem le_lowerBoxDim_image_of_antilipschitzWith_domRestrict {K : ℝ≥0} {f : X → Y} {A : Set X}
    (h : AntilipschitzWith K (A.domRestrict f)) : lowerBoxDim A ≤ lowerBoxDim (f '' A) := by
  rcases eq_or_ne K 0 with rfl | hK
  · exact (lowerBoxDim_le_upperBoxDim.trans_eq
      (upperBoxDim_eq_zero_of_ediam_eq_zero (ediam_eq_zero_of_antilipschitzWith_zero h))).trans
      zero_le
  · simpa using lowerBoxDim_le_div_of_coveringNumber_le (pos_iff_ne_zero.2 hK) zero_lt_one fun ε =>
      by simpa only [NNReal.coe_one, NNReal.rpow_one] using
        coveringNumber_le_coveringNumber_image_of_antilipschitzWith_domRestrict h ε

/-- A map both Lipschitz and antilipschitz on `A` preserves `upperBoxDim A`. -/
theorem upperBoxDim_image_eq_of_lipschitzOnWith_antilipschitzWith {K₁ K₂ : ℝ≥0} {f : X → Y}
    {A : Set X} (hlip : LipschitzOnWith K₁ f A) (hanti : AntilipschitzWith K₂ (A.domRestrict f)) :
    upperBoxDim (f '' A) = upperBoxDim A :=
  le_antisymm (upperBoxDim_image_le_of_lipschitzOnWith hlip)
    (le_upperBoxDim_image_of_antilipschitzWith_domRestrict hanti)

/-- A map both Lipschitz and antilipschitz on `A` preserves `lowerBoxDim A`. -/
theorem lowerBoxDim_image_eq_of_lipschitzOnWith_antilipschitzWith {K₁ K₂ : ℝ≥0} {f : X → Y}
    {A : Set X} (hlip : LipschitzOnWith K₁ f A) (hanti : AntilipschitzWith K₂ (A.domRestrict f)) :
    lowerBoxDim (f '' A) = lowerBoxDim A :=
  le_antisymm (lowerBoxDim_image_le_of_lipschitzOnWith hlip)
    (le_lowerBoxDim_image_of_antilipschitzWith_domRestrict hanti)

/-- A map Lipschitz on `A` with a Lipschitz left inverse on `f '' A` preserves `upperBoxDim A`. -/
theorem upperBoxDim_image_eq_of_leftInvOn {K₁ K₂ : ℝ≥0} {f : X → Y} {g : Y → X} {A : Set X}
    (hf : LipschitzOnWith K₁ f A) (hg : LipschitzOnWith K₂ g (f '' A)) (hfg : LeftInvOn g f A) :
    upperBoxDim (f '' A) = upperBoxDim A :=
  le_antisymm (upperBoxDim_image_le_of_lipschitzOnWith hf)
    (by simpa only [hfg.image_image] using upperBoxDim_image_le_of_lipschitzOnWith hg)

/-- A map Lipschitz on `A` with a Lipschitz left inverse on `f '' A` preserves `lowerBoxDim A`. -/
theorem lowerBoxDim_image_eq_of_leftInvOn {K₁ K₂ : ℝ≥0} {f : X → Y} {g : Y → X} {A : Set X}
    (hf : LipschitzOnWith K₁ f A) (hg : LipschitzOnWith K₂ g (f '' A)) (hfg : LeftInvOn g f A) :
    lowerBoxDim (f '' A) = lowerBoxDim A :=
  le_antisymm (lowerBoxDim_image_le_of_lipschitzOnWith hf)
    (by simpa only [hfg.image_image] using lowerBoxDim_image_le_of_lipschitzOnWith hg)

/-- Isometries preserve `upperBoxDim`. -/
theorem upperBoxDim_image_of_isometry {f : X → Y} (hf : Isometry f) (A : Set X) :
    upperBoxDim (f '' A) = upperBoxDim A :=
  upperBoxDim_image_eq_of_lipschitzOnWith_antilipschitzWith hf.lipschitzWith.lipschitzOnWith
    fun x y => hf.antilipschitzWith x.val y.val

/-- Isometries preserve `lowerBoxDim`. -/
theorem lowerBoxDim_image_of_isometry {f : X → Y} (hf : Isometry f) (A : Set X) :
    lowerBoxDim (f '' A) = lowerBoxDim A :=
  lowerBoxDim_image_eq_of_lipschitzOnWith_antilipschitzWith hf.lipschitzWith.lipschitzOnWith
    fun x y => hf.antilipschitzWith x.val y.val

/-- Continuous linear equivalences preserve `upperBoxDim`. -/
theorem upperBoxDim_image_of_continuousLinearEquiv {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E ≃L[𝕜] F) (A : Set E) : upperBoxDim (e '' A) = upperBoxDim A :=
  upperBoxDim_image_eq_of_leftInvOn e.lipschitzWith.lipschitzOnWith
    e.symm.lipschitzWith.lipschitzOnWith fun x _ => e.symm_apply_apply x

/-- Continuous linear equivalences preserve `lowerBoxDim`. -/
theorem lowerBoxDim_image_of_continuousLinearEquiv {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E ≃L[𝕜] F) (A : Set E) : lowerBoxDim (e '' A) = lowerBoxDim A :=
  lowerBoxDim_image_eq_of_leftInvOn e.lipschitzWith.lipschitzOnWith
    e.symm.lipschitzWith.lipschitzOnWith fun x _ => e.symm_apply_apply x

end Maps

section FiniteDimensional

private theorem Icc_subset_biUnion_Icc {a b : ℝ} {ε : ℝ≥0} (hε : 0 < ε) :
    Icc a b ⊆ ⋃ j ∈ (Finset.range (⌊(b - a) / (ε : ℝ)⌋₊ + 1) : Set ℕ),
      Icc (a + j * (ε : ℝ)) (a + (j + 1) * (ε : ℝ)) := by
  intro x hx; have hε' : (0 : ℝ) < ε := hε
  set j : ℕ := ⌊(x - a) / (ε : ℝ)⌋₊
  have hj_lt : j < ⌊(b - a) / (ε : ℝ)⌋₊ + 1 :=
    Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hx.2]) hε'.le))
  refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hj_lt)) ⟨?_, ?_⟩
  · have hle : (j : ℝ) * (ε : ℝ) ≤ x - a :=
      (le_div_iff₀ hε').1 (Nat.floor_le (div_nonneg (by linarith [hx.1]) hε'.le)); linarith
  · have hlt : x - a < ((j : ℝ) + 1) * (ε : ℝ) :=
      (div_lt_iff₀ hε').1 (Nat.lt_floor_add_one ((x - a) / (ε : ℝ))); linarith

private theorem coveringNumber_closedBall_pi_le {ι : Type*} [Fintype ι] {R : ℝ} {ε : ℝ≥0}
    (hε : 0 < ε) :
    coveringNumber ε (closedBall (0 : ι → ℝ) R) ≤ (⌊2 * R / (ε : ℝ)⌋₊ + 1) ^ Fintype.card ι := by
  set k : ℕ := ⌊2 * R / (ε : ℝ)⌋₊ + 1
  let cell : (ι → Fin k) → Set (ι → ℝ) := fun v =>
    univ.pi fun i => Icc (-R + (v i : ℕ) * (ε : ℝ)) (-R + ((v i : ℕ) + 1) * (ε : ℝ))
  have hcover : closedBall (0 : ι → ℝ) R ⊆ ⋃ v ∈ (univ : Set (ι → Fin k)), cell v := fun x hx => by
    have hcoord : ∀ i : ι, ∃ j : Fin k,
        x i ∈ Icc (-R + (j : ℕ) * (ε : ℝ)) (-R + ((j : ℕ) + 1) * (ε : ℝ)) := fun i => by
      have hi : |x i| ≤ R := (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans
        (by simpa [mem_closedBall, dist_zero_right] using hx)
      have hmem := Icc_subset_biUnion_Icc hε (abs_le.1 hi)
      simp only [sub_neg_eq_add, ← two_mul, Finset.mem_coe, Finset.mem_range, mem_iUnion,
        exists_prop] at hmem
      obtain ⟨j, hj, hxj⟩ := hmem; exact ⟨⟨j, hj⟩, hxj⟩
    choose v hv using hcoord
    exact mem_biUnion (mem_univ v) fun i _ => hv i
  have hdiam : ∀ v ∈ (univ : Set (ι → Fin k)), ediam (cell v) ≤ ε := fun v _ =>
    ediam_le_iff.2 fun x hx y hy => edist_pi_le_iff.2 fun i =>
      (edist_le_ediam_of_mem (hx i (mem_univ i)) (hy i (mem_univ i))).trans <| by
        rw [Real.ediam_Icc, show -R + ((v i : ℕ) + 1 : ℝ) * (ε : ℝ) -
          (-R + (v i : ℕ) * (ε : ℝ)) = (ε : ℝ) by ring, ENNReal.ofReal_coe_nnreal]
  refine (coveringNumber_le_encard_of_subset_biUnion hcover hdiam).trans ?_
  rw [encard_univ, ENat.card_eq_coe_natCard, Nat.card_pi]; simp [k]

private theorem upperBoxDim_closedBall_pi_le {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 ≤ R) :
    upperBoxDim (closedBall (0 : ι → ℝ) R) ≤ Fintype.card ι := by
  set n : ℕ := Fintype.card ι
  refine (upperBoxDim_le_of_eventually_le_mul (C := (ENNReal.ofReal (2 * R + 1)) ^ n) (d := n)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ?_).trans_eq (by simp)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ≥0) < 1)] with ε ⟨hε₀, hε₁⟩
  have hε' : (0 : ℝ) < ε := hε₀
  have hstepE : ((⌊2 * R / (ε : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * R + 1) * (ε : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_inv_of_pos hε', ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    have hfl : (⌊2 * R / (ε : ℝ)⌋₊ : ℝ) ≤ 2 * R / (ε : ℝ) := Nat.floor_le (by positivity)
    have h1 : (1 : ℝ) ≤ (ε : ℝ)⁻¹ := (one_le_inv₀ hε').2 (NNReal.coe_le_coe.2 hε₁.le)
    rw [add_mul, ← div_eq_mul_inv, one_mul]; linarith
  calc (coveringNumber ε (closedBall (0 : ι → ℝ) R) : ℝ≥0∞)
      ≤ ((⌊2 * R / (ε : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0∞) ^ n := by
        simpa using ENat.toENNReal_le.2 (coveringNumber_closedBall_pi_le (ι := ι) (R := R) hε₀)
    _ ≤ (ENNReal.ofReal (2 * R + 1) * (ε : ℝ≥0∞)⁻¹) ^ n := by gcongr
    _ = ENNReal.ofReal (2 * R + 1) ^ n * (ε : ℝ≥0∞)⁻¹ ^ ((n : ℝ≥0) : ℝ) := by
        rw [mul_pow, NNReal.coe_natCast, ENNReal.rpow_natCast]

/-- Every bounded subset of a finite-dimensional real normed space has `upperBoxDim` at most
`Module.finrank ℝ E`. -/
theorem upperBoxDim_le_finrank_of_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Set E} (hA : Bornology.IsBounded A) :
    upperBoxDim A ≤ Module.finrank ℝ E := by
  let e : E ≃L[ℝ] Fin (Module.finrank ℝ E) → ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  rw [← upperBoxDim_image_of_continuousLinearEquiv e A]
  obtain ⟨R, hR⟩ := (e.lipschitzWith.isBounded_image hA).subset_closedBall
    (0 : Fin (Module.finrank ℝ E) → ℝ)
  exact (upperBoxDim_mono (hR.trans (closedBall_subset_closedBall (le_max_left R 0)))).trans <|
    (upperBoxDim_closedBall_pi_le (le_max_right R 0)).trans_eq (by simp)

/-- A bounded subset with nonempty interior of a finite-dimensional real normed space has lower
box-counting dimension `Module.finrank ℝ E` (Bishop and Peres, Example 1.1.2). -/
theorem lowerBoxDim_eq_finrank_of_isBounded_nonempty_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A : Set E} (hAb : Bornology.IsBounded A)
    (hAi : (interior A).Nonempty) : lowerBoxDim A = Module.finrank ℝ E :=
  le_antisymm (lowerBoxDim_le_upperBoxDim.trans (upperBoxDim_le_finrank_of_isBounded hAb))
    ((Real.dimH_of_nonempty_interior hAi).symm.trans_le (dimH_le_lowerBoxDim A))

/-- A bounded subset with nonempty interior of a finite-dimensional real normed space has upper
box-counting dimension `Module.finrank ℝ E` (Bishop and Peres, Example 1.1.2). -/
theorem upperBoxDim_eq_finrank_of_isBounded_nonempty_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A : Set E} (hAb : Bornology.IsBounded A)
    (hAi : (interior A).Nonempty) : upperBoxDim A = Module.finrank ℝ E :=
  le_antisymm (upperBoxDim_le_finrank_of_isBounded hAb)
    ((Real.dimH_of_nonempty_interior hAi).symm.trans_le (dimH_le_upperBoxDim A))

/-- A nontrivial closed real interval `[a, b]` (`a < b`) has lower box-counting dimension `1`. -/
theorem lowerBoxDim_Icc {a b : ℝ} (hab : a < b) : lowerBoxDim (Icc a b) = 1 := by
  simpa [Module.finrank_self] using lowerBoxDim_eq_finrank_of_isBounded_nonempty_interior
    (isBounded_Icc a b) (by rw [interior_Icc]; exact nonempty_Ioo.2 hab)

/-- A nontrivial closed real interval `[a, b]` (`a < b`) has upper box-counting dimension `1`. -/
theorem upperBoxDim_Icc {a b : ℝ} (hab : a < b) : upperBoxDim (Icc a b) = 1 := by
  simpa [Module.finrank_self] using upperBoxDim_eq_finrank_of_isBounded_nonempty_interior
    (isBounded_Icc a b) (by rw [interior_Icc]; exact nonempty_Ioo.2 hab)

end FiniteDimensional

section PowerDecayAndHarmonic

private theorem mul_rpow_le_rpow_sub_rpow {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    α * (x + 1) ^ (-α - 1) ≤ x ^ (-α) - (x + 1) ^ (-α) := by
  have hlog : (x + 1)⁻¹ ≤ Real.log ((x + 1) / x) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx (by linarith : 0 < x + 1))
    rw [← inv_div, Real.log_inv, inv_div] at h1
    linarith [show x / (x + 1) - 1 = -(x + 1)⁻¹ by field_simp; ring]
  have hlog' : α / (x + 1) ≤ α * Real.log ((x + 1) / x) := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hlog hα.le
  have hexp : α / (x + 1) + 1 ≤ ((x + 1) / x) ^ α :=
    (Real.add_one_le_exp _).trans <| (Real.exp_le_exp.2 hlog').trans_eq
      (by rw [mul_comm, ← Real.rpow_def_of_pos (div_pos (by linarith) hx)])
  have hmul := mul_le_mul_of_nonneg_right hexp
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ x + 1) (-α))
  have hlhs : (α / (x + 1) + 1) * (x + 1) ^ (-α) = α * (x + 1) ^ (-α - 1) + (x + 1) ^ (-α) := by
    rw [add_mul, one_mul, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one (x + 1),
      ← Real.rpow_add (by positivity : 0 < x + 1), show (-1 : ℝ) + -α = -α - 1 by ring]
  have hrhs : ((x + 1) / x) ^ α * (x + 1) ^ (-α) = x ^ (-α) := by
    rw [Real.div_rpow (by positivity) hx.le, div_eq_mul_inv, mul_right_comm,
      ← Real.rpow_add (by positivity : 0 < x + 1), add_neg_cancel, Real.rpow_zero, one_mul,
      Real.rpow_neg hx.le]
  linarith

private theorem injective_rpow_neg {α : ℝ} (hα : 0 < α) :
    Function.Injective (fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) := fun i j hij => by
  have h := congrArg (fun t : ℝ => t ^ (-α⁻¹)) hij
  dsimp only at h
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), neg_mul_neg,
    mul_inv_cancel₀ hα.ne', Real.rpow_one, Real.rpow_one] at h
  exact_mod_cast add_right_cancel h

private theorem isSeparated_rpow_neg_image {α : ℝ} (hα : 0 < α) {ε : ℝ≥0} {m : ℕ}
    (hm : 2 * (ε : ℝ) < α * ((m : ℝ) + 1) ^ (-α - 1)) :
    IsSeparated (2 * ε) ((fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) '' (Finset.range m : Set ℕ)) := by
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
  have hneq : i ≠ j := fun h => hij (by rw [h])
  suffices h : ∀ a b : ℕ, a < b → b < m →
      ((2 * ε : ℝ≥0) : ℝ≥0∞) < edist (((a : ℝ) + 1) ^ (-α)) (((b : ℝ) + 1) ^ (-α)) by
    rcases lt_or_gt_of_ne hneq with hlt | hlt
    · exact h i j hlt (Finset.mem_range.1 (Finset.mem_coe.1 hj))
    · rw [edist_comm]; exact h j i hlt (Finset.mem_range.1 (Finset.mem_coe.1 hi))
  intro a b hab hbm
  have hb1 : 1 ≤ b := Nat.succ_le_of_lt ((Nat.zero_le a).trans_lt hab)
  have hmono : (((b - 1 : ℕ) : ℝ) + 1) ^ (-α) ≤ ((a : ℝ) + 1) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (Nat.le_sub_one_of_lt hab) 1) (by linarith)
  have hgap := mul_rpow_le_rpow_sub_rpow hα (x := ((b - 1 : ℕ) : ℝ) + 1) (by positivity)
  rw [show ((b - 1 : ℕ) : ℝ) + 1 + 1 = (b : ℝ) + 1 by rw [Nat.cast_sub hb1, Nat.cast_one]; ring]
    at hgap
  have hstep : α * ((m : ℝ) + 1) ^ (-α - 1) ≤ α * ((b : ℝ) + 1) ^ (-α - 1) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hbm.le 1) (by linarith)) hα.le
  have hdist : 2 * (ε : ℝ) < dist (((a : ℝ) + 1) ^ (-α)) (((b : ℝ) + 1) ^ (-α)) := by
    rw [Real.dist_eq]
    exact lt_of_lt_of_le (hm.trans_le (hstep.trans (hgap.trans (by linarith)))) (le_abs_self _)
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hdist)).2
    (by simpa using hdist)

private theorem coveringNumber_rpow_neg_ge {α : ℝ} (hα : 0 < α) {ε : ℝ≥0} (hεpos : 0 < ε)
    (hεlt : (ε : ℝ) < α / (2 * (4 : ℝ) ^ (α + 1))) :
    ENNReal.ofReal (4⁻¹ * (α / 2) ^ (α + 1)⁻¹) * (ε : ℝ≥0∞)⁻¹ ^ ((α + 1)⁻¹ : ℝ) ≤
      coveringNumber ε ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) := by
  have hε' : (0 : ℝ) < ε := hεpos
  set R : ℝ := (α / (2 * (ε : ℝ))) ^ (α + 1)⁻¹
  have hR4 : 4 ≤ R := by
    have h4 : (4 : ℝ) ^ (α + 1) ≤ α / (2 * (ε : ℝ)) :=
      (le_div_iff₀ (by positivity)).2 (by linarith [(lt_div_iff₀ (by positivity)).1 hεlt])
    exact (by rw [← Real.rpow_mul (by norm_num), mul_inv_cancel₀ (by linarith),
      Real.rpow_one] : (4 : ℝ) = ((4 : ℝ) ^ (α + 1)) ^ (α + 1)⁻¹).trans_le
      (Real.rpow_le_rpow (by positivity) h4 (by positivity))
  set m : ℕ := ⌊R / 2⌋₊
  have hm_sep : 2 * (ε : ℝ) < α * ((m : ℝ) + 1) ^ (-α - 1) := by
    have hm_lt : (m : ℝ) + 1 < R := by linarith [Nat.floor_le (by linarith : 0 ≤ R / 2)]
    have hpow : ((m : ℝ) + 1) ^ (α + 1) < α / (2 * (ε : ℝ)) :=
      (Real.rpow_lt_rpow (by positivity) hm_lt (by linarith)).trans_eq <| by
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith), Real.rpow_one]
    rw [show (-α - 1 : ℝ) = -(α + 1) by ring, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      lt_div_iff₀ (by positivity)]
    linarith [(lt_div_iff₀ (by positivity)).1 hpow]
  have hm_cov : (m : ℕ∞) ≤ coveringNumber ε ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) := by
    rw [← Finset.card_range m, ← encard_coe_eq_coe_finsetCard,
      ← (injective_rpow_neg hα).injOn.encard_image]
    exact ((isSeparated_rpow_neg_image hα hm_sep).encard_le_packingNumber
      ((image_subset_range _ _).trans subset_union_right)).trans
      ((packingNumber_two_mul_le_externalCoveringNumber ε _).trans
        (externalCoveringNumber_le_coveringNumber ε _))
  refine le_trans ?_ (ENat.toENNReal_le.2 hm_cov)
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_inv_of_pos hε',
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have hRsplit : R = (α / 2) ^ (α + 1)⁻¹ * (ε : ℝ)⁻¹ ^ (α + 1)⁻¹ := by
    change (α / (2 * (ε : ℝ))) ^ (α + 1)⁻¹ = _
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
  nlinarith [sub_lt_iff_lt_add.2 (Nat.lt_floor_add_one (R / 2))]

private theorem le_lowerBoxDim_rpow_neg {α : ℝ} (hα : 0 < α) :
    ENNReal.ofReal (α + 1)⁻¹ ≤
      lowerBoxDim ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) := by
  refine (ENNReal.ofNNReal_toNNReal ((α + 1)⁻¹)).symm.trans_le
    (le_lowerBoxDim_of_eventually_mul_le (C := ENNReal.ofReal (4⁻¹ * (α / 2) ^ (α + 1)⁻¹))
      (ENNReal.ofReal_pos.2 (by positivity)).ne' ?_)
  filter_upwards [Ioo_mem_nhdsGT (Real.toNNReal_pos.2
    (by positivity : 0 < α / (2 * (4 : ℝ) ^ (α + 1))))] with ε ⟨hεpos, hεlt⟩
  have hεb : (ε : ℝ) < α / (2 * (4 : ℝ) ^ (α + 1)) := by
    have := NNReal.coe_lt_coe.2 hεlt; rwa [Real.coe_toNNReal _ (by positivity)] at this
  rw [Real.coe_toNNReal _ (by positivity)]; exact coveringNumber_rpow_neg_ge hα hεpos hεb

private theorem rpow_neg_split {α : ℝ} (hα : 0 < α) {ε : ℝ≥0} (hεpos : 0 < ε) :
    let S : Set ℝ := {0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)
    let m : ℕ := ⌊(ε : ℝ) ^ (-(α + 1)⁻¹)⌋₊ + 1
    S = (S ∩ Icc 0 ((ε : ℝ) ^ (α * (α + 1)⁻¹))) ∪
      ((fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) '' (Finset.range m : Set ℕ)) := by
  intro S m; have hε' : (0 : ℝ) < ε := hεpos
  refine le_antisymm ?_
    (union_subset inter_subset_left ((image_subset_range _ _).trans subset_union_right))
  rintro x (rfl | ⟨n, rfl⟩)
  · exact Or.inl ⟨Or.inl rfl, le_rfl, by positivity⟩
  · by_cases hnm : n < m
    · exact Or.inr ⟨n, Finset.mem_coe.2 (Finset.mem_range.2 hnm), rfl⟩
    · refine Or.inl ⟨Or.inr ⟨n, rfl⟩, by positivity, ?_⟩
      have hm_gt : (ε : ℝ) ^ (-(α + 1)⁻¹) < (n : ℝ) + 1 := by
        have h1 : (ε : ℝ) ^ (-(α + 1)⁻¹) < (m : ℝ) := by push_cast [m]; exact Nat.lt_floor_add_one _
        linarith [show (m : ℝ) ≤ (n : ℝ) by exact_mod_cast le_of_not_gt hnm]
      exact (Real.rpow_le_rpow_of_nonpos (by positivity) hm_gt.le (by linarith)).trans_eq
        (by rw [← Real.rpow_mul hε'.le, neg_mul_neg, mul_comm])

private theorem coveringNumber_rpow_neg_le {α : ℝ} (hα : 0 < α) {ε : ℝ≥0} (hεpos : 0 < ε)
    (hεlt : ε < 1) :
    (coveringNumber ε ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) : ℝ≥0∞) ≤
      4 * (ε : ℝ≥0∞)⁻¹ ^ ((α + 1)⁻¹ : ℝ) := by
  have hε' : (0 : ℝ) < ε := hεpos
  set d : ℝ := (α + 1)⁻¹; have hd_pos : 0 < d := inv_pos.2 (by linarith)
  set L : ℝ := (ε : ℝ) ^ (α * d); set m : ℕ := ⌊(ε : ℝ) ^ (-d)⌋₊ + 1
  set S : Set ℝ := {0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)
  have hLdiv : L / (ε : ℝ) = (ε : ℝ) ^ (-d) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hε']; congr 1; simp only [d]
    field_simp; ring
  have hcov1 : coveringNumber ε (S ∩ Icc 0 L) ≤ m := by
    refine (coveringNumber_le_encard_of_subset_biUnion
      (inter_subset_right.trans (Icc_subset_biUnion_Icc hεpos)) fun j _ => ?_).trans ?_
    · rw [Real.ediam_Icc, show 0 + ((j : ℝ) + 1) * (ε : ℝ) - (0 + (j : ℝ) * (ε : ℝ)) = (ε : ℝ)
        by ring, ENNReal.ofReal_coe_nnreal]
    · rw [encard_coe_eq_coe_finsetCard, Finset.card_range, sub_zero, hLdiv]
  have hcovS : coveringNumber ε S ≤ (m : ℕ∞) + m := by
    rw [show S = (S ∩ Icc 0 L) ∪
      ((fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) '' (Finset.range m : Set ℕ)) from
        rpow_neg_split hα hεpos]
    exact (coveringNumber_union_le ε _ _).trans <| add_le_add hcov1
      ((coveringNumber_le_encard_self _).trans <| (encard_image_le _ _).trans
        (by rw [encard_coe_eq_coe_finsetCard, Finset.card_range]))
  refine (ENat.toENNReal_le.2 hcovS).trans ?_
  rw [ENat.toENNReal_add, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_add (Nat.cast_nonneg m) (Nat.cast_nonneg m), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_inv_of_pos hε', ENNReal.ofReal_rpow_of_nonneg (by positivity) hd_pos.le,
    ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1le : (1 : ℝ) ≤ (ε : ℝ) ^ (-d) := by
    rw [Real.rpow_neg hε'.le, one_le_inv₀ (by positivity)]
    exact Real.rpow_le_one hε'.le (NNReal.coe_le_coe.2 hεlt.le) hd_pos.le
  rw [Real.inv_rpow hε'.le, ← Real.rpow_neg hε'.le]
  push_cast [m]; linarith [Nat.floor_le (by positivity : 0 ≤ (ε : ℝ) ^ (-d))]

private theorem upperBoxDim_rpow_neg_le {α : ℝ} (hα : 0 < α) :
    upperBoxDim ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) ≤ ENNReal.ofReal (α + 1)⁻¹ := by
  refine (upperBoxDim_le_of_eventually_le_mul (C := 4) (d := ((α + 1)⁻¹).toNNReal)
    ENNReal.ofNat_ne_top ?_).trans_eq (ENNReal.ofNNReal_toNNReal _)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ≥0) < 1)] with ε ⟨hεpos, hεlt⟩
  rw [Real.coe_toNNReal _ (by positivity)]; exact coveringNumber_rpow_neg_le hα hεpos hεlt

/-- For `α > 0`, `{0} ∪ {(n + 1) ^ (-α)}` has lower box-counting dimension `(α + 1)⁻¹`. -/
theorem lowerBoxDim_rpow_neg {α : ℝ} (hα : 0 < α) :
    lowerBoxDim ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) = ENNReal.ofReal (α + 1)⁻¹ :=
  le_antisymm (lowerBoxDim_le_upperBoxDim.trans (upperBoxDim_rpow_neg_le hα))
    (le_lowerBoxDim_rpow_neg hα)

/-- For `α > 0`, `{0} ∪ {(n + 1) ^ (-α)}` has upper box-counting dimension `(α + 1)⁻¹`. -/
theorem upperBoxDim_rpow_neg {α : ℝ} (hα : 0 < α) :
    upperBoxDim ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) = ENNReal.ofReal (α + 1)⁻¹ :=
  le_antisymm (upperBoxDim_rpow_neg_le hα)
    ((le_lowerBoxDim_rpow_neg hα).trans lowerBoxDim_le_upperBoxDim)

/-- For `α > 0`, `{0} ∪ {(n + 1) ^ (-α)}` has both box-counting dimensions `(α + 1)⁻¹`. -/
theorem boxDim_rpow_neg {α : ℝ} (hα : 0 < α) :
    lowerBoxDim ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) = ENNReal.ofReal (α + 1)⁻¹ ∧
      upperBoxDim ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) = ENNReal.ofReal (α + 1)⁻¹ :=
  ⟨lowerBoxDim_rpow_neg hα, upperBoxDim_rpow_neg hα⟩

private theorem union_zero_subset_closure_range_rpow_neg {α : ℝ} (hα : 0 < α) :
    ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) ⊆
      closure (range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) :=
  union_subset (singleton_subset_iff.2 (mem_closure_of_tendsto
    ((tendsto_rpow_neg_atTop hα).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    (Eventually.of_forall mem_range_self))) subset_closure

/-- For `α > 0`, `{(n + 1) ^ (-α) : n ∈ ℕ}` has lower box-counting dimension `(α + 1)⁻¹`. -/
theorem lowerBoxDim_range_rpow_neg {α : ℝ} (hα : 0 < α) :
    lowerBoxDim (range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) = ENNReal.ofReal (α + 1)⁻¹ :=
  le_antisymm ((lowerBoxDim_mono subset_union_right).trans_eq (lowerBoxDim_rpow_neg hα)) <| by
    rw [← lowerBoxDim_closure]
    exact (lowerBoxDim_rpow_neg hα).symm.trans_le
      (lowerBoxDim_mono (union_zero_subset_closure_range_rpow_neg hα))

/-- For `α > 0`, `{(n + 1) ^ (-α) : n ∈ ℕ}` has upper box-counting dimension `(α + 1)⁻¹`. -/
theorem upperBoxDim_range_rpow_neg {α : ℝ} (hα : 0 < α) :
    upperBoxDim (range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) = ENNReal.ofReal (α + 1)⁻¹ :=
  le_antisymm ((upperBoxDim_mono subset_union_right).trans_eq (upperBoxDim_rpow_neg hα)) <| by
    rw [← upperBoxDim_closure]
    exact (upperBoxDim_rpow_neg hα).symm.trans_le
      (upperBoxDim_mono (union_zero_subset_closure_range_rpow_neg hα))

/-- **Box-counting dimension of the harmonic sequence.** The countable compact set
`{0} ∪ {1 / (n + 1) : n ∈ ℕ}` has lower and upper box-counting dimension `1 / 2`
(Bishop and Peres, Example 1.1.4). -/
theorem boxDim_harmonic :
    lowerBoxDim ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹) = 2⁻¹ ∧
      upperBoxDim ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹) = 2⁻¹ := by
  have h := boxDim_rpow_neg (α := 1) zero_lt_one
  have hset : (range fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 : ℝ))) =
      range fun n : ℕ => ((n : ℝ) + 1)⁻¹ := by ext x; simp [Real.rpow_neg_one]
  rwa [hset, one_add_one_eq_two, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat] at h

/-- The harmonic set `{0} ∪ {1 / (n + 1) : n ∈ ℕ}` is countable and has Hausdorff dimension `0`. -/
theorem dimH_harmonic_eq_zero : dimH ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹) = 0 :=
  ((countable_singleton (0 : ℝ)).union (countable_range _)).dimH_zero

/-- Strict inequality `dimH < lowerBoxDim` on a countable compact set (Bishop and Peres,
Example 1.2.7). -/
theorem dimH_harmonic_lt_lowerBoxDim :
    dimH ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹) <
      lowerBoxDim ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹) := by
  rw [dimH_harmonic_eq_zero, boxDim_harmonic.1]; exact ENNReal.inv_pos.2 ENNReal.ofNat_ne_top

/-- Failure of countable stability for both box-counting dimensions: the countable union of
singletons `{1 / (n + 1)}` has `lowerBoxDim = 2⁻¹`, while each piece has `upperBoxDim = 0`. -/
theorem iSup_upperBoxDim_lt_lowerBoxDim_iUnion :
    (⨆ n : ℕ, upperBoxDim ({((n : ℝ) + 1)⁻¹} : Set ℝ)) <
      lowerBoxDim (⋃ n : ℕ, ({((n : ℝ) + 1)⁻¹} : Set ℝ)) := by
  have hunion : (⋃ n : ℕ, ({((n : ℝ) + 1)⁻¹} : Set ℝ)) =
      range fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 : ℝ)) := by ext x; simp [Real.rpow_neg_one, eq_comm]
  rw [hunion, lowerBoxDim_range_rpow_neg zero_lt_one]
  simp only [upperBoxDim_singleton, iSup_const]; exact ENNReal.ofReal_pos.2 (by norm_num)

end PowerDecayAndHarmonic

section SharpnessExamples

/-- Sharpness of `hr : 0 < r` in `upperBoxDim_image_le`: at `r = 0`, giving `List Unit` the zero
pseudometric makes `upperBoxDim univ = 0`, while `l ↦ (l.length + 1)⁻¹` is `0`-Hölder with image
of dimension `1 / 2 > 0 = 0 / 0`. -/
example : ∃ (X : Type) (inst : PseudoEMetricSpace X) (A : Set X) (f : X → ℝ),
    @HolderOnWith X ℝ inst _ 1 0 f A ∧
    ¬(upperBoxDim (f '' A) ≤ @upperBoxDim X inst A / (0 : ℝ≥0)) := by
  let _ : PseudoEMetricSpace (List Unit) :=
    PseudoEMetricSpace.induced (fun _ : List Unit => (0 : ℝ)) inferInstance
  let f : List Unit → ℝ := fun l => ((l.length : ℝ) + 1)⁻¹
  have hmem : ∀ l : List Unit, 0 ≤ f l ∧ f l ≤ 1 := fun l =>
    ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) l.length])⟩
  refine ⟨List Unit, inferInstance, univ, f, fun x _ y _ => ?_, ?_⟩
  · rw [edist_dist, NNReal.coe_zero, ENNReal.rpow_zero, mul_one, ENNReal.coe_one]
    exact ENNReal.ofReal_le_one.2 (by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [(hmem x).1, (hmem y).2], by linarith [(hmem x).2, (hmem y).1]⟩)
  · have hdim0 : upperBoxDim (univ : Set (List Unit)) = 0 :=
      upperBoxDim_eq_zero_of_ediam_eq_zero
        (le_antisymm (ediam_le_iff.2 fun _ _ _ _ => (edist_self (0 : ℝ)).le) bot_le)
    have himg : f '' univ = range fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 : ℝ)) := by
      ext y; simp only [image_univ, mem_range, f, Real.rpow_neg_one]
      exact ⟨fun ⟨l, hl⟩ => ⟨l.length, hl⟩, fun ⟨n, hn⟩ => ⟨List.replicate n (), by simpa using hn⟩⟩
    rw [hdim0, himg, upperBoxDim_range_rpow_neg zero_lt_one]; simp

/-- Sharpness of dividing by `r`: `x ↦ √x` is `1/2`-Hölder on the harmonic set (dim `1/2`) and
maps it onto `{0} ∪ {(n + 1) ^ (-1/2)}` (dim `2/3`). -/
example : HolderOnWith 1 (2⁻¹ : ℝ≥0) Real.sqrt ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹) ∧
    upperBoxDim ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹) <
      upperBoxDim (Real.sqrt '' ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹)) := by
  set H : Set ℝ := {0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹
  have hnn : ∀ x ∈ H, 0 ≤ x := by rintro x (rfl | ⟨n, rfl⟩) <;> positivity
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul, NNReal.coe_inv, NNReal.coe_ofNat,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, Real.dist_eq, ← one_div, ← Real.sqrt_eq_rpow]
    refine Real.le_sqrt_of_sq_le ?_; rw [sq_abs]
    rcases le_total x y with h | h <;>
      [rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub]; rw [abs_of_nonneg (sub_nonneg.2 h)]] <;>
      nlinarith [Real.sq_sqrt (hnn x hx), Real.sq_sqrt (hnn y hy),
        Real.sqrt_nonneg x, Real.sqrt_nonneg y, Real.sqrt_le_sqrt h]
  · have himg : Real.sqrt '' H = {0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-(2⁻¹ : ℝ)) := by
      rw [show H = {0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹ from rfl, image_union, image_singleton,
        Real.sqrt_zero, ← range_comp]
      congr 1; ext y; simp only [mem_range, Function.comp_apply]
      exact exists_congr fun n => by rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity)]
    rw [himg, boxDim_harmonic.2, upperBoxDim_rpow_neg (by norm_num : (0 : ℝ) < 2⁻¹),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

/-- Sharpness of antilipschitzness: `x ↦ x ^ 2` is `2`-Lipschitz on the harmonic set (dim `1/2`),
yet lowers its box-counting dimension to `1/3`. -/
example : LipschitzOnWith 2 (fun x : ℝ => x ^ 2) ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹) ∧
    upperBoxDim ((fun x : ℝ => x ^ 2) '' ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹)) <
      upperBoxDim ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹) := by
  set H : Set ℝ := {0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹
  have hIcc : H ⊆ Icc 0 1 := by
    rintro x (rfl | ⟨n, rfl⟩)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  refine ⟨LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_, ?_⟩
  · rw [Real.dist_eq, Real.dist_eq, show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul,
      abs_of_nonneg (by linarith [(hIcc hx).1, (hIcc hy).1]), NNReal.coe_ofNat]
    exact mul_le_mul_of_nonneg_right (by linarith [(hIcc hx).2, (hIcc hy).2]) (abs_nonneg _)
  · have himg : (fun x : ℝ => x ^ 2) '' H =
        {0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-(2 : ℝ)) := by
      rw [show H = {0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹ from rfl, image_union, image_singleton,
        zero_pow two_ne_zero, ← range_comp]
      congr 1; ext y; simp only [mem_range, Function.comp_apply]
      exact exists_congr fun n => by rw [inv_pow, Real.rpow_neg (by positivity), Real.rpow_two]
    rw [himg, boxDim_harmonic.2, upperBoxDim_rpow_neg (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

/-- Sharpness of `Bornology.IsBounded`: `univ : Set ℝ` has nonempty interior yet infinite dim. -/
example : (interior (univ : Set ℝ)).Nonempty ∧
    lowerBoxDim (univ : Set ℝ) ≠ Module.finrank ℝ ℝ := by
  have hnot : ¬TotallyBounded (univ : Set ℝ) := fun h => by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 h.isBounded
    have := hC (mem_univ (0 : ℝ)) (mem_univ (|C| + 1))
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at this
    linarith [le_abs_self C]
  exact ⟨by simp, by rw [lowerBoxDim_eq_top_of_not_totallyBounded hnot]; simp⟩

/-- Closure invariance on `ℚ ∩ [0, 1]`: both box-counting dimensions are `1`, while `dimH = 0`. -/
example : lowerBoxDim (range ((↑) : ℚ → ℝ) ∩ Icc 0 1) = 1 ∧
    upperBoxDim (range ((↑) : ℚ → ℝ) ∩ Icc 0 1) = 1 ∧
    dimH (range ((↑) : ℚ → ℝ) ∩ Icc 0 1) = 0 := by
  have hcl : closure (range ((↑) : ℚ → ℝ) ∩ Icc 0 1) = Icc 0 1 := by
    refine le_antisymm (closure_minimal inter_subset_right isClosed_Icc) fun x hx => ?_
    rw [Metric.mem_closure_iff]; intro ε hε
    rcases lt_or_eq_of_le hx.2 with hx1 | rfl
    · obtain ⟨q, hxq, hqlt⟩ := exists_rat_btwn (lt_min hx1 (lt_add_of_pos_right x hε))
      exact ⟨q, ⟨mem_range_self q, hx.1.trans hxq.le, (hqlt.trans_le (min_le_left _ _)).le⟩, by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxq.le)]
        linarith [hqlt.trans_le (min_le_right _ _)]⟩
    · exact ⟨(1 : ℚ), ⟨mem_range_self 1, by norm_num, by norm_num⟩, by simpa using hε⟩
  exact ⟨by rw [← lowerBoxDim_closure, hcl, lowerBoxDim_Icc zero_lt_one],
    by rw [← upperBoxDim_closure, hcl, upperBoxDim_Icc zero_lt_one],
    ((countable_range ((↑) : ℚ → ℝ)).mono inter_subset_left).dimH_zero⟩

end SharpnessExamples

end TauCeti
