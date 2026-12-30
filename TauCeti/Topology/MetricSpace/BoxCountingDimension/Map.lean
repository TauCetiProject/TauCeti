/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Box-counting dimensions under Hölder, Lipschitz and antilipschitz maps

A map that is Hölder continuous of exponent `r > 0` on a set `A` sends an internal `ε`-cover of `A`
to a `(C * ε ^ r)`-cover of `f '' A`, so both box-counting dimensions of `f '' A` are at most
those of `A` divided by `r`. In particular, Lipschitz maps do not increase either dimension,
antilipschitz maps do not decrease either dimension, and maps that are Lipschitz on `A` with a
Lipschitz left inverse on `f '' A` (as well as isometric equivalences) preserve both.

## Main results

* `TauCeti.upperBoxDim_le_div_of_eventually_coveringNumber_le` and
  `TauCeti.lowerBoxDim_le_div_of_eventually_coveringNumber_le`: general transfer bounds from a
  covering-number inequality `N(C * ε ^ r, B) ≤ N(ε, A)` for small `ε > 0`.
* `HolderOnWith.upperBoxDim_image_le` and `HolderOnWith.lowerBoxDim_image_le`: a map that is
  Hölder of exponent `r > 0` on `A` divides both box-counting dimensions by at most `r`, together
  with the global `HolderWith` forms for images and ranges.
* `LipschitzOnWith.upperBoxDim_image_le`, `LipschitzOnWith.lowerBoxDim_image_le` and their
  `LipschitzWith` forms: Lipschitz maps do not increase either dimension.
* `AntilipschitzWith.le_upperBoxDim_image`, `AntilipschitzWith.le_lowerBoxDim_image`,
  `AntilipschitzWith.upperBoxDim_preimage_le` and `AntilipschitzWith.lowerBoxDim_preimage_le`:
  antilipschitz bounds for images and preimages.
* `LipschitzOnWith.upperBoxDim_image_eq_of_leftInvOn` and
  `LipschitzOnWith.lowerBoxDim_image_eq_of_leftInvOn`: bi-Lipschitz invariance on a set.
* `IsometryEquiv.upperBoxDim_image`, `IsometryEquiv.lowerBoxDim_image`,
  `IsometryEquiv.upperBoxDim_preimage` and `IsometryEquiv.lowerBoxDim_preimage`.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Section 1.1.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace TauCeti

section PseudoEMetricSpace

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {A : Set X} {B : Set Y}

/-- If `N(C * ε ^ r, B) ≤ N(ε, A)` for small `ε > 0`, with `0 < C` and `d₀ < r * d`,
then `N(ε, A) ≤ ε ^ (-d₀)` eventually implies `N(C * ε ^ r, B) ≤ (C * ε ^ r) ^ (-d)`. -/
private theorem eventually_coveringNumber_le_of_scale_rpow {C r d₀ d : ℝ≥0} (hC : 0 < C)
    (hd : d₀ < r * d)
    (h : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, coveringNumber (C * ε ^ (r : ℝ)) B ≤ coveringNumber ε A) :
    ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
      (coveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) →
        (coveringNumber (C * ε ^ (r : ℝ)) B : ℝ≥0∞) ≤
          ((C * ε ^ (r : ℝ) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by
  have hc0 : (C : ℝ≥0∞) ^ (d : ℝ) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hC.ne']
  have hc : (C : ℝ≥0∞) ^ (d : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg d.coe_nonneg ENNReal.coe_ne_top
  filter_upwards [h, ENNReal.eventually_mul_inv_rpow_le hc (NNReal.coe_lt_coe.2 hd)] with
    ε hN hpow hA
  have hrhs : ((C * ε ^ (r : ℝ) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) =
      ((C : ℝ≥0∞) ^ (d : ℝ))⁻¹ * (ε : ℝ≥0∞)⁻¹ ^ ((r * d : ℝ≥0) : ℝ) := by
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ r.coe_nonneg,
      ENNReal.mul_inv (.inl (ENNReal.coe_ne_zero.2 hC.ne')) (.inl ENNReal.coe_ne_top),
      ENNReal.mul_rpow_of_nonneg _ _ d.coe_nonneg, ENNReal.inv_rpow, ENNReal.inv_rpow,
      ← ENNReal.rpow_mul, ← NNReal.coe_mul, ENNReal.inv_rpow]
  calc (coveringNumber (C * ε ^ (r : ℝ)) B : ℝ≥0∞)
      ≤ coveringNumber ε A := ENat.toENNReal_le.2 hN
    _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := hA
    _ = ((C : ℝ≥0∞) ^ (d : ℝ))⁻¹ * ((C : ℝ≥0∞) ^ (d : ℝ) * (ε : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul]
    _ ≤ ((C : ℝ≥0∞) ^ (d : ℝ))⁻¹ * (ε : ℝ≥0∞)⁻¹ ^ ((r * d : ℝ≥0) : ℝ) := by gcongr
    _ = ((C * ε ^ (r : ℝ) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) := hrhs.symm

/-- If `N(C * ε ^ r, B) ≤ N(ε, A)` for all sufficiently small `ε > 0`, with `0 < r`,
then `upperBoxDim B ≤ upperBoxDim A / r`. -/
theorem upperBoxDim_le_div_of_eventually_coveringNumber_le {C r : ℝ≥0} (hr : 0 < r)
    (h : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, coveringNumber (C * ε ^ (r : ℝ)) B ≤ coveringNumber ε A) :
    upperBoxDim B ≤ upperBoxDim A / r := by
  have hC' : 0 < C + 1 := add_pos_of_nonneg_of_pos zero_le one_pos
  have h' : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, coveringNumber ((C + 1) * ε ^ (r : ℝ)) B ≤ coveringNumber ε A :=
    h.mono fun _ hε ↦ (coveringNumber_anti (by gcongr; exact le_self_add)).trans hε
  refine upperBoxDim_le_iff.2 fun d hd ↦ ?_
  have hAd : upperBoxDim A < (r * d : ℝ≥0) := by
    rw [ENNReal.coe_mul, mul_comm]
    exact (ENNReal.div_lt_iff (.inl (ENNReal.coe_ne_zero.2 hr.ne')) (.inl ENNReal.coe_ne_top)).1 hd
  obtain ⟨d₀, hAd₀, hd₀⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hAd
  -- Substitute `ε = (δ / (C + 1)) ^ (1 / r)` so that `(C + 1) * ε ^ r = δ`.
  let ψ : ℝ≥0 → ℝ≥0 := fun δ ↦ (δ / (C + 1)) ^ (r : ℝ)⁻¹
  have hψ : Tendsto ψ (𝓝[>] 0) (𝓝[>] 0) :=
    (NNReal.tendsto_rpow_nhdsGT_zero (inv_pos.2 hr)).comp
      ((tendsto_const_mul_nhdsGT_zero (inv_pos.2 hC')).congr fun δ ↦ inv_mul_eq_div (C + 1) δ)
  have hψ_eq (δ : ℝ≥0) : (C + 1) * ψ δ ^ (r : ℝ) = δ := by
    dsimp only [ψ]
    rw [NNReal.rpow_inv_rpow (NNReal.coe_pos.2 hr).ne', mul_div_cancel₀ _ hC'.ne']
  have hstep := hψ.eventually <| (eventually_coveringNumber_le_of_upperBoxDim_lt hAd₀).mp
    (eventually_coveringNumber_le_of_scale_rpow hC' (ENNReal.coe_lt_coe.1 hd₀) h')
  exact hstep.mono fun δ hδ ↦ by simpa only [hψ_eq] using hδ

/-- If `N(C * ε ^ r, B) ≤ N(ε, A)` for all sufficiently small `ε > 0`, with `0 < r`,
then `lowerBoxDim B ≤ lowerBoxDim A / r`. -/
theorem lowerBoxDim_le_div_of_eventually_coveringNumber_le {C r : ℝ≥0} (hr : 0 < r)
    (h : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, coveringNumber (C * ε ^ (r : ℝ)) B ≤ coveringNumber ε A) :
    lowerBoxDim B ≤ lowerBoxDim A / r := by
  have hC' : 0 < C + 1 := add_pos_of_nonneg_of_pos zero_le one_pos
  have h' : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, coveringNumber ((C + 1) * ε ^ (r : ℝ)) B ≤ coveringNumber ε A :=
    h.mono fun _ hε ↦ (coveringNumber_anti (by gcongr; exact le_self_add)).trans hε
  refine lowerBoxDim_le_iff.2 fun d hd ↦ ?_
  have hAd : lowerBoxDim A < (r * d : ℝ≥0) := by
    rw [ENNReal.coe_mul, mul_comm]
    exact (ENNReal.div_lt_iff (.inl (ENNReal.coe_ne_zero.2 hr.ne')) (.inl ENNReal.coe_ne_top)).1 hd
  obtain ⟨d₀, hAd₀, hd₀⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hAd
  have hφ : Tendsto (fun ε : ℝ≥0 ↦ (C + 1) * ε ^ (r : ℝ)) (𝓝[>] 0) (𝓝[>] 0) :=
    (tendsto_const_mul_nhdsGT_zero hC').comp (NNReal.tendsto_rpow_nhdsGT_zero hr)
  have hfreq : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
      (coveringNumber ((C + 1) * ε ^ (r : ℝ)) B : ℝ≥0∞) ≤
        (((C + 1) * ε ^ (r : ℝ) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) :=
    (frequently_coveringNumber_le_of_lowerBoxDim_lt hAd₀).mp
      (eventually_coveringNumber_le_of_scale_rpow hC' (ENNReal.coe_lt_coe.1 hd₀) h')
  exact hφ.frequently (p := fun δ : ℝ≥0 ↦ (coveringNumber δ B : ℝ≥0∞) ≤ (δ : ℝ≥0∞)⁻¹ ^ (d : ℝ))
    hfreq

/-- A map that is Hölder continuous of exponent `r > 0` on `A` satisfies
`upperBoxDim (f '' A) ≤ upperBoxDim A / r`. -/
theorem _root_.HolderOnWith.upperBoxDim_image_le {C r : ℝ≥0} {f : X → Y}
    (h : HolderOnWith C r f A) (hr : 0 < r) :
    upperBoxDim (f '' A) ≤ upperBoxDim A / r :=
  upperBoxDim_le_div_of_eventually_coveringNumber_le hr <|
    Eventually.of_forall h.coveringNumber_image_le

/-- A map that is Hölder continuous of exponent `r > 0` on `A` satisfies
`lowerBoxDim (f '' A) ≤ lowerBoxDim A / r`. -/
theorem _root_.HolderOnWith.lowerBoxDim_image_le {C r : ℝ≥0} {f : X → Y}
    (h : HolderOnWith C r f A) (hr : 0 < r) :
    lowerBoxDim (f '' A) ≤ lowerBoxDim A / r :=
  lowerBoxDim_le_div_of_eventually_coveringNumber_le hr <|
    Eventually.of_forall h.coveringNumber_image_le

/-- A Hölder continuous map of exponent `r > 0` satisfies
`upperBoxDim (f '' A) ≤ upperBoxDim A / r`. -/
theorem _root_.HolderWith.upperBoxDim_image_le {C r : ℝ≥0} {f : X → Y}
    (h : HolderWith C r f) (hr : 0 < r) (A : Set X) :
    upperBoxDim (f '' A) ≤ upperBoxDim A / r :=
  (h.holderOnWith A).upperBoxDim_image_le hr

/-- A Hölder continuous map of exponent `r > 0` satisfies
`lowerBoxDim (f '' A) ≤ lowerBoxDim A / r`. -/
theorem _root_.HolderWith.lowerBoxDim_image_le {C r : ℝ≥0} {f : X → Y}
    (h : HolderWith C r f) (hr : 0 < r) (A : Set X) :
    lowerBoxDim (f '' A) ≤ lowerBoxDim A / r :=
  (h.holderOnWith A).lowerBoxDim_image_le hr

/-- A Hölder continuous map of exponent `r > 0` satisfies
`upperBoxDim (range f) ≤ upperBoxDim univ / r`. -/
theorem _root_.HolderWith.upperBoxDim_range_le {C r : ℝ≥0} {f : X → Y}
    (h : HolderWith C r f) (hr : 0 < r) :
    upperBoxDim (range f) ≤ upperBoxDim (univ : Set X) / r :=
  image_univ (f := f) ▸ h.upperBoxDim_image_le hr univ

/-- A Hölder continuous map of exponent `r > 0` satisfies
`lowerBoxDim (range f) ≤ lowerBoxDim univ / r`. -/
theorem _root_.HolderWith.lowerBoxDim_range_le {C r : ℝ≥0} {f : X → Y}
    (h : HolderWith C r f) (hr : 0 < r) :
    lowerBoxDim (range f) ≤ lowerBoxDim (univ : Set X) / r :=
  image_univ (f := f) ▸ h.lowerBoxDim_image_le hr univ

/-- A map that is Lipschitz on `A` does not increase the upper box-counting dimension of `A`. -/
theorem _root_.LipschitzOnWith.upperBoxDim_image_le {K : ℝ≥0} {f : X → Y}
    (h : LipschitzOnWith K f A) : upperBoxDim (f '' A) ≤ upperBoxDim A := by
  simpa using h.holderOnWith.upperBoxDim_image_le zero_lt_one

/-- A map that is Lipschitz on `A` does not increase the lower box-counting dimension of `A`. -/
theorem _root_.LipschitzOnWith.lowerBoxDim_image_le {K : ℝ≥0} {f : X → Y}
    (h : LipschitzOnWith K f A) : lowerBoxDim (f '' A) ≤ lowerBoxDim A := by
  simpa using h.holderOnWith.lowerBoxDim_image_le zero_lt_one

/-- A Lipschitz map does not increase the upper box-counting dimension of any set. -/
theorem _root_.LipschitzWith.upperBoxDim_image_le {K : ℝ≥0} {f : X → Y}
    (h : LipschitzWith K f) (A : Set X) : upperBoxDim (f '' A) ≤ upperBoxDim A :=
  h.lipschitzOnWith.upperBoxDim_image_le

/-- A Lipschitz map does not increase the lower box-counting dimension of any set. -/
theorem _root_.LipschitzWith.lowerBoxDim_image_le {K : ℝ≥0} {f : X → Y}
    (h : LipschitzWith K f) (A : Set X) : lowerBoxDim (f '' A) ≤ lowerBoxDim A :=
  h.lipschitzOnWith.lowerBoxDim_image_le

/-- A Lipschitz map satisfies `upperBoxDim (range f) ≤ upperBoxDim univ`. -/
theorem _root_.LipschitzWith.upperBoxDim_range_le {K : ℝ≥0} {f : X → Y}
    (h : LipschitzWith K f) : upperBoxDim (range f) ≤ upperBoxDim (univ : Set X) :=
  image_univ (f := f) ▸ h.upperBoxDim_image_le univ

/-- A Lipschitz map satisfies `lowerBoxDim (range f) ≤ lowerBoxDim univ`. -/
theorem _root_.LipschitzWith.lowerBoxDim_range_le {K : ℝ≥0} {f : X → Y}
    (h : LipschitzWith K f) : lowerBoxDim (range f) ≤ lowerBoxDim (univ : Set X) :=
  image_univ (f := f) ▸ h.lowerBoxDim_image_le univ

/-- An antilipschitz map does not decrease the upper box-counting dimension of any set. -/
theorem _root_.AntilipschitzWith.le_upperBoxDim_image {K : ℝ≥0} {f : X → Y}
    (h : AntilipschitzWith K f) (A : Set X) : upperBoxDim A ≤ upperBoxDim (f '' A) := by
  simpa using upperBoxDim_le_div_of_eventually_coveringNumber_le (C := K) (r := 1) zero_lt_one <|
    Eventually.of_forall fun ε ↦ by simpa using h.coveringNumber_le_image ε A

/-- An antilipschitz map does not decrease the lower box-counting dimension of any set. -/
theorem _root_.AntilipschitzWith.le_lowerBoxDim_image {K : ℝ≥0} {f : X → Y}
    (h : AntilipschitzWith K f) (A : Set X) : lowerBoxDim A ≤ lowerBoxDim (f '' A) := by
  simpa using lowerBoxDim_le_div_of_eventually_coveringNumber_le (C := K) (r := 1) zero_lt_one <|
    Eventually.of_forall fun ε ↦ by simpa using h.coveringNumber_le_image ε A

/-- An antilipschitz map satisfies `upperBoxDim (f ⁻¹' B) ≤ upperBoxDim B`. -/
theorem _root_.AntilipschitzWith.upperBoxDim_preimage_le {K : ℝ≥0} {f : X → Y}
    (h : AntilipschitzWith K f) (B : Set Y) : upperBoxDim (f ⁻¹' B) ≤ upperBoxDim B :=
  (h.le_upperBoxDim_image (f ⁻¹' B)).trans (upperBoxDim_mono (image_preimage_subset f B))

/-- An antilipschitz map satisfies `lowerBoxDim (f ⁻¹' B) ≤ lowerBoxDim B`. -/
theorem _root_.AntilipschitzWith.lowerBoxDim_preimage_le {K : ℝ≥0} {f : X → Y}
    (h : AntilipschitzWith K f) (B : Set Y) : lowerBoxDim (f ⁻¹' B) ≤ lowerBoxDim B :=
  (h.le_lowerBoxDim_image (f ⁻¹' B)).trans (lowerBoxDim_mono (image_preimage_subset f B))

/-- A map that is Lipschitz on `A` and has a Lipschitz left inverse on `f '' A` preserves the upper
box-counting dimension of `A`. -/
theorem _root_.LipschitzOnWith.upperBoxDim_image_eq_of_leftInvOn {K₁ K₂ : ℝ≥0} {f : X → Y}
    {g : Y → X} (hf : LipschitzOnWith K₁ f A) (hg : LipschitzOnWith K₂ g (f '' A))
    (hinv : Set.LeftInvOn g f A) : upperBoxDim (f '' A) = upperBoxDim A :=
  le_antisymm hf.upperBoxDim_image_le <| by
    calc upperBoxDim A = upperBoxDim (g '' (f '' A)) := by rw [hinv.image_image]
      _ ≤ upperBoxDim (f '' A) := hg.upperBoxDim_image_le

/-- A map that is Lipschitz on `A` and has a Lipschitz left inverse on `f '' A` preserves the lower
box-counting dimension of `A`. -/
theorem _root_.LipschitzOnWith.lowerBoxDim_image_eq_of_leftInvOn {K₁ K₂ : ℝ≥0} {f : X → Y}
    {g : Y → X} (hf : LipschitzOnWith K₁ f A) (hg : LipschitzOnWith K₂ g (f '' A))
    (hinv : Set.LeftInvOn g f A) : lowerBoxDim (f '' A) = lowerBoxDim A :=
  le_antisymm hf.lowerBoxDim_image_le <| by
    calc lowerBoxDim A = lowerBoxDim (g '' (f '' A)) := by rw [hinv.image_image]
      _ ≤ lowerBoxDim (f '' A) := hg.lowerBoxDim_image_le

/-- An isometric equivalence preserves the upper box-counting dimension of images. -/
@[simp]
theorem _root_.IsometryEquiv.upperBoxDim_image (e : X ≃ᵢ Y) (A : Set X) :
    upperBoxDim (e '' A) = upperBoxDim A :=
  e.isometry.upperBoxDim_image A

/-- An isometric equivalence preserves the lower box-counting dimension of images. -/
@[simp]
theorem _root_.IsometryEquiv.lowerBoxDim_image (e : X ≃ᵢ Y) (A : Set X) :
    lowerBoxDim (e '' A) = lowerBoxDim A :=
  e.isometry.lowerBoxDim_image A

/-- An isometric equivalence preserves the upper box-counting dimension of preimages. -/
@[simp]
theorem _root_.IsometryEquiv.upperBoxDim_preimage (e : X ≃ᵢ Y) (B : Set Y) :
    upperBoxDim (e ⁻¹' B) = upperBoxDim B := by
  rw [← e.image_symm, e.symm.upperBoxDim_image]

/-- An isometric equivalence preserves the lower box-counting dimension of preimages. -/
@[simp]
theorem _root_.IsometryEquiv.lowerBoxDim_preimage (e : X ≃ᵢ Y) (B : Set Y) :
    lowerBoxDim (e ⁻¹' B) = lowerBoxDim B := by
  rw [← e.image_symm, e.symm.lowerBoxDim_image]

end PseudoEMetricSpace

end TauCeti
