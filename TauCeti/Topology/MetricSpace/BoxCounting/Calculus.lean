/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.BoxCounting.Basic
public import TauCeti.Topology.MetricSpace.CoveringNumbers
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Topology.Algebra.Order.Field

/-!
# Box-counting dimension calculus and the harmonic sequence

The upper box dimension is stable under finite unions. Both dimensions are invariant under
closure and bi-Lipschitz changes of coordinates. If `HolderOnWith C r f A` with `r > 0`,
each box-counting dimension of `f '' A` is at most the corresponding dimension of `A` divided
by `r` (`HolderOnWith.upperBoxDim_image_le` and `HolderOnWith.lowerBoxDim_image_le`).

Bounded subsets of a finite-dimensional real normed space have upper box dimension at most
the dimension of the space, with equality for both box dimensions when the interior is nonempty.
The power sequence `{0} ∪ {(n + 1) ^ (-α)}` for `α > 0` has both box dimensions `(α + 1)⁻¹`.
Thus the harmonic sequence has box dimension `1 / 2` and Hausdorff dimension zero.


## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Section 1.1 (closure
  invariance, Examples 1.1.2 and 1.1.4) and Example 1.2.7 (comparison with Hausdorff dimension).
-/

public section

open Filter Metric MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti

section FiniteUnion
variable {X : Type*} [PseudoEMetricSpace X]

/-- Finite stability of the upper box-counting dimension for indexed unions over a finite set. -/
@[simp]
theorem upperBoxDim_biUnion {ι : Type*} {I : Set ι} (hI : I.Finite) (s : ι → Set X) :
    upperBoxDim (⋃ i ∈ I, s i) = ⨆ i ∈ I, upperBoxDim (s i) := by
  induction I, hI using Set.Finite.induction_on with
  | empty => simp
  | @insert a I _ _ ih => rw [biUnion_insert, upperBoxDim_union, ih, iSup_insert]

/-- Finite stability of the upper box-counting dimension for unions indexed by a finite type. -/
@[simp]
theorem upperBoxDim_iUnion {ι : Sort*} [Finite ι] (s : ι → Set X) :
    upperBoxDim (⋃ i, s i) = ⨆ i, upperBoxDim (s i) := by
  rw [← iUnion_plift_down, ← iSup_plift_down, ← biUnion_univ, ← iSup_univ,
    upperBoxDim_biUnion finite_univ]

/-- Finite stability of the upper box-counting dimension for a finite family of sets. -/
@[simp]
theorem upperBoxDim_sUnion {S : Set (Set X)} (hS : S.Finite) :
    upperBoxDim (⋃₀ S) = ⨆ s ∈ S, upperBoxDim s := by rw [sUnion_eq_biUnion, upperBoxDim_biUnion hS]

/-- The lower box-counting dimension of any union dominates the supremum of its pieces. -/
theorem iSup_lowerBoxDim_le_lowerBoxDim_iUnion {ι : Sort*} (s : ι → Set X) :
    ⨆ i, lowerBoxDim (s i) ≤ lowerBoxDim (⋃ i, s i) :=
  iSup_le fun i => lowerBoxDim_mono (subset_iUnion s i)

end FiniteUnion

section Closure
variable {X : Type*} [PseudoEMetricSpace X]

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

private theorem tendsto_nnreal_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ≥0 => ε ^ r) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨((NNReal.continuous_rpow_const hr.le).tendsto' 0 0
    (NNReal.zero_rpow hr.ne')).mono_left nhdsWithin_le_nhds,
    by filter_upwards [self_mem_nhdsWithin] with ε hε; exact NNReal.rpow_pos hε⟩

private theorem inv_holderInvScale_rpow {C r d₀ δ : ℝ≥0} (hC : 0 < C) (hr : 0 < r) :
    ((((δ / C) ^ ((r : ℝ)⁻¹) : ℝ≥0) : ℝ≥0∞)⁻¹) ^ ((d₀ * r : ℝ≥0) : ℝ) =
      (C : ℝ≥0∞) ^ (d₀ : ℝ) * (δ : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := by
  have hexp : (r : ℝ)⁻¹ * ((d₀ * r : ℝ≥0) : ℝ) = (d₀ : ℝ) := by
    rw [NNReal.coe_mul]; field_simp [(NNReal.coe_pos.2 hr).ne']
  rw [ENNReal.coe_rpow_of_nonneg _ (inv_nonneg.2 r.coe_nonneg), ← ENNReal.inv_rpow,
    ← ENNReal.rpow_mul, hexp, ENNReal.coe_div hC.ne',
    ENNReal.inv_div (.inl ENNReal.coe_ne_top) (.inl (ENNReal.coe_ne_zero.2 hC.ne')),
    div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ d₀.coe_nonneg]

private theorem eventually_coveringNumber_le_of_scale {A : Set X} {B : Set Y} {C r d₀ d : ℝ≥0}
    (hC : 0 < C) (hr : 0 < r) (hd : d₀ < d)
    (hcov : ∀ ε : ℝ≥0, coveringNumber (C * ε ^ (r : ℝ)) B ≤ coveringNumber ε A) :
    ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0,
      (coveringNumber ((δ / C) ^ ((r : ℝ)⁻¹)) A : ℝ≥0∞) ≤
          ((((δ / C) ^ ((r : ℝ)⁻¹) : ℝ≥0) : ℝ≥0∞)⁻¹) ^ ((d₀ * r : ℝ≥0) : ℝ) →
        (coveringNumber δ B : ℝ≥0∞) ≤ (δ : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by
  have hCtop : (C : ℝ≥0∞) ^ (d₀ : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg d₀.coe_nonneg ENNReal.coe_ne_top
  filter_upwards [ENNReal.eventually_mul_inv_rpow_le hCtop (NNReal.coe_lt_coe.2 hd)]
    with δ hδ_abs hA
  have hscale : C * ((δ / C) ^ ((r : ℝ)⁻¹)) ^ (r : ℝ) = δ := by
    rw [← NNReal.rpow_mul, inv_mul_cancel₀ (NNReal.coe_pos.2 hr).ne', NNReal.rpow_one,
      mul_div_cancel₀ _ hC.ne']
  calc (coveringNumber δ B : ℝ≥0∞)
      = coveringNumber (C * ((δ / C) ^ ((r : ℝ)⁻¹)) ^ (r : ℝ)) B := by rw [hscale]
    _ ≤ coveringNumber ((δ / C) ^ ((r : ℝ)⁻¹)) A := ENat.toENNReal_le.2 (hcov _)
    _ ≤ ((((δ / C) ^ ((r : ℝ)⁻¹) : ℝ≥0) : ℝ≥0∞)⁻¹) ^ ((d₀ * r : ℝ≥0) : ℝ) := hA
    _ = (C : ℝ≥0∞) ^ (d₀ : ℝ) * (δ : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := inv_holderInvScale_rpow hC hr
    _ ≤ (δ : ℝ≥0∞)⁻¹ ^ (d : ℝ) := hδ_abs

private theorem upperBoxDim_le_div_of_coveringNumber_le {A : Set X} {B : Set Y} {C r : ℝ≥0}
    (hr : 0 < r)
    (hcov : ∀ ε : ℝ≥0, coveringNumber (C * ε ^ (r : ℝ)) B ≤ coveringNumber ε A) :
    upperBoxDim B ≤ upperBoxDim A / r := by
  have hc : 0 < C + 1 := by positivity
  have hcov' (ε : ℝ≥0) : coveringNumber ((C + 1) * ε ^ (r : ℝ)) B ≤ coveringNumber ε A :=
    (coveringNumber_anti (mul_le_mul_left le_self_add _)).trans (hcov ε)
  refine upperBoxDim_le_iff.2 fun d hd => ?_
  obtain ⟨d₀, hAd₀, hd₀d⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hd
  have hAd₀r : upperBoxDim A < (d₀ * r : ℝ≥0) := by
    rw [ENNReal.coe_mul]
    exact (ENNReal.div_lt_iff (.inl (ENNReal.coe_ne_zero.2 hr.ne'))
      (.inl ENNReal.coe_ne_top)).1 hAd₀
  exact (((tendsto_nnreal_rpow_nhdsGT_zero (inv_pos.mpr (NNReal.coe_pos.mpr hr))).comp
      ((tendsto_const_mul_nhdsGT_zero (inv_pos.mpr hc)).congr fun x ↦
        (mul_comm _ x).trans (div_eq_mul_inv x (C + 1)).symm)).eventually
    (eventually_coveringNumber_le_of_upperBoxDim_lt hAd₀r)).mp
    (eventually_coveringNumber_le_of_scale hc hr (ENNReal.coe_lt_coe.1 hd₀d) hcov')

private theorem lowerBoxDim_le_div_of_coveringNumber_le {A : Set X} {B : Set Y} {C r : ℝ≥0}
    (hr : 0 < r)
    (hcov : ∀ ε : ℝ≥0, coveringNumber (C * ε ^ (r : ℝ)) B ≤ coveringNumber ε A) :
    lowerBoxDim B ≤ lowerBoxDim A / r := by
  have hc : 0 < C + 1 := by positivity
  have hcov' (ε : ℝ≥0) : coveringNumber ((C + 1) * ε ^ (r : ℝ)) B ≤ coveringNumber ε A :=
    (coveringNumber_anti (mul_le_mul_left le_self_add _)).trans (hcov ε)
  refine lowerBoxDim_le_iff.2 fun d hd => ?_
  obtain ⟨d₀, hAd₀, hd₀d⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hd
  have hAd₀r : lowerBoxDim A < (d₀ * r : ℝ≥0) := by
    rw [ENNReal.coe_mul]
    exact (ENNReal.div_lt_iff (.inl (ENNReal.coe_ne_zero.2 hr.ne'))
      (.inl ENNReal.coe_ne_top)).1 hAd₀
  have hfreq : ∃ᶠ δ : ℝ≥0 in 𝓝[>] 0,
      (coveringNumber ((δ / (C + 1)) ^ ((r : ℝ)⁻¹)) A : ℝ≥0∞) ≤
        ((((δ / (C + 1)) ^ ((r : ℝ)⁻¹) : ℝ≥0) : ℝ≥0∞)⁻¹) ^ ((d₀ * r : ℝ≥0) : ℝ) :=
    ((tendsto_const_mul_nhdsGT_zero hc).comp
      (tendsto_nnreal_rpow_nhdsGT_zero (NNReal.coe_pos.mpr hr))).frequently
      ((frequently_coveringNumber_le_of_lowerBoxDim_lt hAd₀r).mono fun ε hε => by
        have hinv : ((C + 1) * ε ^ (r : ℝ) / (C + 1)) ^ ((r : ℝ)⁻¹) = ε := by
          rw [mul_div_cancel_left₀ _ hc.ne', ← NNReal.rpow_mul,
            mul_inv_cancel₀ (NNReal.coe_pos.2 hr).ne', NNReal.rpow_one]
        simpa only [Function.comp_apply, hinv] using hε)
  exact hfreq.mp (eventually_coveringNumber_le_of_scale hc hr (ENNReal.coe_lt_coe.1 hd₀d) hcov')

/-- For a Hölder map of exponent `r > 0` on `A`,
`upperBoxDim (f '' A) ≤ upperBoxDim A / r`. -/
theorem _root_.HolderOnWith.upperBoxDim_image_le
    {C r : ℝ≥0} {f : X → Y} {A : Set X}
    (h : HolderOnWith C r f A) (hr : 0 < r) : upperBoxDim (f '' A) ≤ upperBoxDim A / r := by
  exact upperBoxDim_le_div_of_coveringNumber_le hr h.coveringNumber_image_le

/-- For a Hölder map of exponent `r > 0` on `A`,
`lowerBoxDim (f '' A) ≤ lowerBoxDim A / r`. -/
theorem _root_.HolderOnWith.lowerBoxDim_image_le
    {C r : ℝ≥0} {f : X → Y} {A : Set X}
    (h : HolderOnWith C r f A) (hr : 0 < r) : lowerBoxDim (f '' A) ≤ lowerBoxDim A / r := by
  exact lowerBoxDim_le_div_of_coveringNumber_le hr h.coveringNumber_image_le

/-- A map Lipschitz on `A` does not increase `upperBoxDim A`. -/
theorem _root_.LipschitzOnWith.upperBoxDim_image_le
    {K : ℝ≥0} {f : X → Y} {A : Set X}
    (h : LipschitzOnWith K f A) : upperBoxDim (f '' A) ≤ upperBoxDim A := by
  simpa using HolderOnWith.upperBoxDim_image_le h.holderOnWith zero_lt_one

/-- A map Lipschitz on `A` does not increase `lowerBoxDim A`. -/
theorem _root_.LipschitzOnWith.lowerBoxDim_image_le
    {K : ℝ≥0} {f : X → Y} {A : Set X}
    (h : LipschitzOnWith K f A) : lowerBoxDim (f '' A) ≤ lowerBoxDim A := by
  simpa using HolderOnWith.lowerBoxDim_image_le h.holderOnWith zero_lt_one

/-- A globally Lipschitz map does not increase `upperBoxDim`. -/
theorem _root_.LipschitzWith.upperBoxDim_image_le
    {K : ℝ≥0} {f : X → Y} (h : LipschitzWith K f)
    (A : Set X) : upperBoxDim (f '' A) ≤ upperBoxDim A :=
  LipschitzOnWith.upperBoxDim_image_le h.lipschitzOnWith

/-- A globally Lipschitz map does not increase `lowerBoxDim`. -/
theorem _root_.LipschitzWith.lowerBoxDim_image_le
    {K : ℝ≥0} {f : X → Y} (h : LipschitzWith K f)
    (A : Set X) : lowerBoxDim (f '' A) ≤ lowerBoxDim A :=
  LipschitzOnWith.lowerBoxDim_image_le h.lipschitzOnWith

/-- A map antilipschitz on `A` does not decrease `upperBoxDim A`. -/
theorem _root_.AntilipschitzWith.le_upperBoxDim_image_of_domRestrict
    {K : ℝ≥0} {f : X → Y} {A : Set X}
    (h : AntilipschitzWith K (A.domRestrict f)) : upperBoxDim A ≤ upperBoxDim (f '' A) := by
  simpa using upperBoxDim_le_div_of_coveringNumber_le zero_lt_one fun ε ↦
    by simpa only [NNReal.coe_one, NNReal.rpow_one] using h.coveringNumber_le_of_domRestrict ε

/-- A map antilipschitz on `A` does not decrease `lowerBoxDim A`. -/
theorem _root_.AntilipschitzWith.le_lowerBoxDim_image_of_domRestrict
    {K : ℝ≥0} {f : X → Y} {A : Set X}
    (h : AntilipschitzWith K (A.domRestrict f)) : lowerBoxDim A ≤ lowerBoxDim (f '' A) := by
  simpa using lowerBoxDim_le_div_of_coveringNumber_le zero_lt_one fun ε ↦
    by simpa only [NNReal.coe_one, NNReal.rpow_one] using h.coveringNumber_le_of_domRestrict ε

/-- A map both Lipschitz and antilipschitz on `A` preserves `upperBoxDim A`. -/
theorem _root_.LipschitzOnWith.upperBoxDim_image_eq_of_antilipschitzWith
    {K₁ K₂ : ℝ≥0} {f : X → Y}
    {A : Set X} (hlip : LipschitzOnWith K₁ f A) (hanti : AntilipschitzWith K₂ (A.domRestrict f)) :
    upperBoxDim (f '' A) = upperBoxDim A :=
  le_antisymm (LipschitzOnWith.upperBoxDim_image_le hlip)
    (AntilipschitzWith.le_upperBoxDim_image_of_domRestrict hanti)

/-- A map both Lipschitz and antilipschitz on `A` preserves `lowerBoxDim A`. -/
theorem _root_.LipschitzOnWith.lowerBoxDim_image_eq_of_antilipschitzWith
    {K₁ K₂ : ℝ≥0} {f : X → Y}
    {A : Set X} (hlip : LipschitzOnWith K₁ f A) (hanti : AntilipschitzWith K₂ (A.domRestrict f)) :
    lowerBoxDim (f '' A) = lowerBoxDim A :=
  le_antisymm (LipschitzOnWith.lowerBoxDim_image_le hlip)
    (AntilipschitzWith.le_lowerBoxDim_image_of_domRestrict hanti)

/-- A map Lipschitz on `A` with a Lipschitz left inverse on `f '' A` preserves `upperBoxDim A`. -/
theorem _root_.LipschitzOnWith.upperBoxDim_image_eq_of_leftInvOn
    {K₁ K₂ : ℝ≥0} {f : X → Y} {g : Y → X} {A : Set X}
    (hf : LipschitzOnWith K₁ f A) (hg : LipschitzOnWith K₂ g (f '' A)) (hfg : LeftInvOn g f A) :
    upperBoxDim (f '' A) = upperBoxDim A :=
  le_antisymm (LipschitzOnWith.upperBoxDim_image_le hf)
    (by simpa only [hfg.image_image] using hg.upperBoxDim_image_le)

/-- A map Lipschitz on `A` with a Lipschitz left inverse on `f '' A` preserves `lowerBoxDim A`. -/
theorem _root_.LipschitzOnWith.lowerBoxDim_image_eq_of_leftInvOn
    {K₁ K₂ : ℝ≥0} {f : X → Y} {g : Y → X} {A : Set X}
    (hf : LipschitzOnWith K₁ f A) (hg : LipschitzOnWith K₂ g (f '' A)) (hfg : LeftInvOn g f A) :
    lowerBoxDim (f '' A) = lowerBoxDim A :=
  le_antisymm (LipschitzOnWith.lowerBoxDim_image_le hf)
    (by simpa only [hfg.image_image] using hg.lowerBoxDim_image_le)

/-- Isometries preserve `upperBoxDim`. -/
theorem _root_.Isometry.upperBoxDim_image
    {f : X → Y} (hf : Isometry f) (A : Set X) :
    upperBoxDim (f '' A) = upperBoxDim A :=
  hf.lipschitzWith.lipschitzOnWith.upperBoxDim_image_eq_of_antilipschitzWith
    fun x y => hf.antilipschitzWith x.val y.val

/-- Isometries preserve `lowerBoxDim`. -/
theorem _root_.Isometry.lowerBoxDim_image
    {f : X → Y} (hf : Isometry f) (A : Set X) :
    lowerBoxDim (f '' A) = lowerBoxDim A :=
  hf.lipschitzWith.lipschitzOnWith.lowerBoxDim_image_eq_of_antilipschitzWith
    fun x y => hf.antilipschitzWith x.val y.val

/-- Continuous linear equivalences preserve `upperBoxDim`. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.upperBoxDim_image
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E ≃L[𝕜] F) (A : Set E) : upperBoxDim (e '' A) = upperBoxDim A :=
  LipschitzOnWith.upperBoxDim_image_eq_of_leftInvOn e.lipschitzWith.lipschitzOnWith
    e.symm.lipschitzWith.lipschitzOnWith fun x _ => e.symm_apply_apply x

/-- Continuous linear equivalences preserve `lowerBoxDim`. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.lowerBoxDim_image
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E ≃L[𝕜] F) (A : Set E) : lowerBoxDim (e '' A) = lowerBoxDim A :=
  LipschitzOnWith.lowerBoxDim_image_eq_of_leftInvOn e.lipschitzWith.lipschitzOnWith
    e.symm.lipschitzWith.lipschitzOnWith fun x _ => e.symm_apply_apply x

end Maps

section FiniteDimensional

/-- Every bounded subset of a finite-dimensional real normed space has `upperBoxDim` at most
`Module.finrank ℝ E`. -/
theorem _root_.Bornology.IsBounded.upperBoxDim_le_finrank
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Set E} (hA : Bornology.IsBounded A) :
    upperBoxDim A ≤ Module.finrank ℝ E := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall (0 : E)
  have hs : A ⊆ closedBall (0 : E) (R.toNNReal : ℝ) :=
    hR.trans (closedBall_subset_closedBall (Real.le_coe_toNNReal R))
  let d := Module.finrank ℝ E
  have hC : (1 + 2 * (R.toNNReal : ℝ≥0∞)) ^ d ≠ ∞ := by finiteness
  refine (upperBoxDim_le_of_eventually_le_mul (d := d) hC ?_).trans_eq (by simp [d])
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ≥0) < 1)] with ε hε
  refine (coveringNumber_le_of_subset_closedBall (ε := ε) hs).trans ?_
  rw [NNReal.coe_natCast, ENNReal.rpow_natCast, ← mul_pow]
  refine pow_le_pow_left ?_ d
  rw [add_mul, one_mul, div_eq_mul_inv]
  exact add_le_add_left (ENNReal.one_le_inv.2 (by exact_mod_cast hε.2.le)) _

/-- A bounded subset with nonempty interior of a finite-dimensional real normed space has lower
box-counting dimension `Module.finrank ℝ E` (Bishop and Peres, Example 1.1.2). -/
theorem _root_.Bornology.IsBounded.lowerBoxDim_eq_finrank_of_nonempty_interior
    {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A : Set E} (hAb : Bornology.IsBounded A)
    (hAi : (interior A).Nonempty) : lowerBoxDim A = Module.finrank ℝ E :=
  le_antisymm (lowerBoxDim_le_upperBoxDim.trans (Bornology.IsBounded.upperBoxDim_le_finrank hAb))
    ((Real.dimH_of_nonempty_interior hAi).symm.trans_le (dimH_le_lowerBoxDim A))

/-- A bounded subset with nonempty interior of a finite-dimensional real normed space has upper
box-counting dimension `Module.finrank ℝ E` (Bishop and Peres, Example 1.1.2). -/
theorem _root_.Bornology.IsBounded.upperBoxDim_eq_finrank_of_nonempty_interior
    {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A : Set E} (hAb : Bornology.IsBounded A)
    (hAi : (interior A).Nonempty) : upperBoxDim A = Module.finrank ℝ E :=
  le_antisymm (Bornology.IsBounded.upperBoxDim_le_finrank hAb)
    ((Real.dimH_of_nonempty_interior hAi).symm.trans_le (dimH_le_upperBoxDim A))

/-- A nontrivial closed real interval `[a, b]` (`a < b`) has lower box-counting dimension `1`. -/
theorem lowerBoxDim_Icc {a b : ℝ} (hab : a < b) : lowerBoxDim (Icc a b) = 1 := by
  simpa [Module.finrank_self] using
    Bornology.IsBounded.lowerBoxDim_eq_finrank_of_nonempty_interior
      (isBounded_Icc a b) (by rw [interior_Icc]; exact nonempty_Ioo.2 hab)

/-- A nontrivial closed real interval `[a, b]` (`a < b`) has upper box-counting dimension `1`. -/
theorem upperBoxDim_Icc {a b : ℝ} (hab : a < b) : upperBoxDim (Icc a b) = 1 := by
  simpa [Module.finrank_self] using
    Bornology.IsBounded.upperBoxDim_eq_finrank_of_nonempty_interior
      (isBounded_Icc a b) (by rw [interior_Icc]; exact nonempty_Ioo.2 hab)

end FiniteDimensional

section PowerDecayAndHarmonic

private theorem ofReal_mul_coe_inv_rpow {ε : ℝ≥0} {c d : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal c * (ε : ℝ≥0∞)⁻¹ ^ d = ENNReal.ofReal (c * (ε : ℝ)⁻¹ ^ d) := by
  have hε' : (0 : ℝ) < ε := hε
  rw [ENNReal.ofReal_mul' (Real.rpow_nonneg (inv_pos.mpr hε').le d),
    ← ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hε'), ENNReal.ofReal_inv_of_pos hε',
    ENNReal.ofReal_coe_nnreal]

private theorem injective_rpow_neg {α : ℝ} (hα : α ≠ 0) :
    Function.Injective (fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) := fun i j hij => by
  have h := (Real.rpow_left_inj (by positivity : 0 ≤ (i : ℝ) + 1)
    (by positivity : 0 ≤ (j : ℝ) + 1) (neg_ne_zero.mpr hα)).mp hij
  exact_mod_cast add_right_cancel h

private theorem isSeparated_rpow_neg_image {α : ℝ} {ε : ℝ≥0} {m : ℕ}
    (hm : 2 * (ε : ℝ) < α * ((m : ℝ) + 1) ^ (-α - 1)) :
    IsSeparated (2 * ε) ((fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) '' (Finset.range m : Set ℕ)) := by
  have hα : 0 < α := pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) hm) (by positivity)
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
  have hgap := Real.mul_rpow_le_rpow_sub_rpow hα.le (x := ((b - 1 : ℕ) : ℝ) + 1) (by positivity)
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

private theorem coveringNumber_rpow_neg_ge {α : ℝ} {ε : ℝ≥0} (hεpos : 0 < ε)
    (hεlt : (ε : ℝ) < α / (2 * (4 : ℝ) ^ (α + 1))) :
    ENNReal.ofReal (4⁻¹ * (α / 2) ^ (α + 1)⁻¹) * (ε : ℝ≥0∞)⁻¹ ^ ((α + 1)⁻¹ : ℝ) ≤
      coveringNumber ε ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) := by
  have hα : 0 < α := lt_trans (by positivity) ((lt_div_iff₀ (by positivity)).mp hεlt)
  set R : ℝ := (α / (2 * (ε : ℝ))) ^ (α + 1)⁻¹ with hR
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
      ← (injective_rpow_neg hα.ne').injOn.encard_image]
    exact ((isSeparated_rpow_neg_image hm_sep).encard_le_packingNumber
      ((image_subset_range _ _).trans subset_union_right)).trans
      ((packingNumber_two_mul_le_externalCoveringNumber ε _).trans
        (externalCoveringNumber_le_coveringNumber ε _))
  refine le_trans ?_ (ENat.toENNReal_le.2 hm_cov)
  rw [ENat.toENNReal_coe, ofReal_mul_coe_inv_rpow hεpos,
    ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have hRsplit : R = (α / 2) ^ (α + 1)⁻¹ * (ε : ℝ)⁻¹ ^ (α + 1)⁻¹ := by
    rw [hR]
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
  rw [Real.coe_toNNReal _ (by positivity)]; exact coveringNumber_rpow_neg_ge hεpos hεb

private theorem rpow_neg_split {α : ℝ} (hα : 0 ≤ α) {ε : ℝ≥0} (hεpos : 0 < ε)
    {m : ℕ} (hm : (ε : ℝ) ^ (-(α + 1)⁻¹) ≤ (m : ℝ) + 1) :
    ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) =
      (({0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) ∩ Icc 0 ((ε : ℝ) ^ (α * (α + 1)⁻¹))) ∪
      ((fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) '' (Finset.range m : Set ℕ)) := by
  have hε' : (0 : ℝ) < ε := hεpos
  refine le_antisymm ?_
    (union_subset inter_subset_left ((image_subset_range _ _).trans subset_union_right))
  rintro x (rfl | ⟨n, rfl⟩)
  · exact Or.inl ⟨Or.inl rfl, le_rfl, by positivity⟩
  · by_cases hnm : n < m
    · exact Or.inr ⟨n, Finset.mem_coe.2 (Finset.mem_range.2 hnm), rfl⟩
    · refine Or.inl ⟨Or.inr ⟨n, rfl⟩, by positivity, ?_⟩
      have hm_gt : (ε : ℝ) ^ (-(α + 1)⁻¹) ≤ (n : ℝ) + 1 := by
        linarith [show (m : ℝ) ≤ (n : ℝ) by exact_mod_cast le_of_not_gt hnm]
      exact (Real.rpow_le_rpow_of_nonpos (by positivity) hm_gt (by linarith)).trans_eq
        (by rw [← Real.rpow_mul hε'.le, neg_mul_neg, mul_comm])

private theorem coveringNumber_rpow_neg_le {α : ℝ} (hα : 0 ≤ α) {ε : ℝ≥0} (hεpos : 0 < ε)
    (hεlt : ε ≤ 1) :
    (coveringNumber ε ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) : ℝ≥0∞) ≤
      5 * (ε : ℝ≥0∞)⁻¹ ^ ((α + 1)⁻¹ : ℝ) := by
  have hε' : (0 : ℝ) < ε := hεpos
  set d : ℝ := (α + 1)⁻¹; have hd_pos : 0 < d := inv_pos.2 (by linarith)
  set L : ℝ := (ε : ℝ) ^ (α * d); set m : ℕ := ⌊(ε : ℝ) ^ (-d)⌋₊ + 1
  set S : Set ℝ := {0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)
  have hLdiv : L / (ε : ℝ) = (ε : ℝ) ^ (-d) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hε']; congr 1; simp only [d]
    field_simp; ring
  have hs : S ∩ Icc 0 L ⊆ closedBall (0 : ℝ) (L.toNNReal : ℝ) := by
    intro x hx
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hx.2.1]
    exact hx.2.2.trans (Real.le_coe_toNNReal _)
  have hcov : (coveringNumber ε (S ∩ Icc 0 L) : ℝ≥0∞) ≤
      ENNReal.ofReal (1 + 2 * (L / (ε : ℝ))) := by
    refine (coveringNumber_le_of_subset_closedBall (ε := ε) hs).trans_eq ?_
    rw [Module.finrank_self, pow_one, ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_one, ← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity : 0 ≤ L),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← Real.rpow_one (ε : ℝ)⁻¹,
      ← ofReal_mul_coe_inv_rpow hεpos, ENNReal.rpow_one]
  have hm : (ε : ℝ) ^ (-d) < m := by push_cast [m]; exact Nat.lt_floor_add_one _
  have hcovS : coveringNumber ε S ≤ coveringNumber ε (S ∩ Icc 0 L) + (m : ℕ∞) := by
    conv_lhs => unfold S; rw [rpow_neg_split hα hεpos (m := m) (by linarith)]
    exact (coveringNumber_union_le ε _ _).trans <| add_le_add le_rfl
      ((coveringNumber_le_encard_self _).trans <| (encard_image_le _ _).trans
        (by rw [encard_coe_eq_coe_finsetCard, Finset.card_range]))
  refine (ENat.toENNReal_le.2 hcovS).trans ?_
  rw [ENat.toENNReal_add, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  refine (add_le_add hcov le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (Nat.cast_nonneg m), ← ENNReal.ofReal_ofNat 5,
    ofReal_mul_coe_inv_rpow hεpos, hLdiv]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1le : (1 : ℝ) ≤ (ε : ℝ) ^ (-d) := by
    rw [Real.rpow_neg hε'.le, one_le_inv₀ (by positivity)]
    exact Real.rpow_le_one hε'.le (NNReal.coe_le_coe.2 hεlt) hd_pos.le
  rw [Real.inv_rpow hε'.le, ← Real.rpow_neg hε'.le]
  push_cast [m]; linarith [Nat.floor_le (by positivity : 0 ≤ (ε : ℝ) ^ (-d))]

private theorem upperBoxDim_rpow_neg_le {α : ℝ} (hα : 0 ≤ α) :
    upperBoxDim ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) ≤ ENNReal.ofReal (α + 1)⁻¹ := by
  refine (upperBoxDim_le_of_eventually_le_mul (C := 5) (d := ((α + 1)⁻¹).toNNReal)
    ENNReal.ofNat_ne_top ?_).trans_eq (ENNReal.ofNNReal_toNNReal _)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ≥0) < 1)] with ε ⟨hεpos, hεlt⟩
  rw [Real.coe_toNNReal _ (by positivity)]; exact coveringNumber_rpow_neg_le hα hεpos hεlt.le

/-- For `α > 0`, `{0} ∪ {(n + 1) ^ (-α)}` has lower box-counting dimension `(α + 1)⁻¹`. -/
theorem lowerBoxDim_singleton_zero_union_range_rpow_neg {α : ℝ} (hα : 0 < α) :
    lowerBoxDim ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) = ENNReal.ofReal (α + 1)⁻¹ :=
  le_antisymm (lowerBoxDim_le_upperBoxDim.trans (upperBoxDim_rpow_neg_le hα.le))
    (le_lowerBoxDim_rpow_neg hα)

/-- For `α > 0`, `{0} ∪ {(n + 1) ^ (-α)}` has upper box-counting dimension `(α + 1)⁻¹`. -/
theorem upperBoxDim_singleton_zero_union_range_rpow_neg {α : ℝ} (hα : 0 < α) :
    upperBoxDim ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) = ENNReal.ofReal (α + 1)⁻¹ :=
  le_antisymm (upperBoxDim_rpow_neg_le hα.le)
    ((le_lowerBoxDim_rpow_neg hα).trans lowerBoxDim_le_upperBoxDim)

private theorem union_zero_subset_closure_range_rpow_neg {α : ℝ} (hα : 0 < α) :
    ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) ⊆
      closure (range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) :=
  union_subset (singleton_subset_iff.2 (mem_closure_of_tendsto
    ((tendsto_rpow_neg_atTop hα).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    (Eventually.of_forall mem_range_self))) subset_closure

/-- For `α > 0`, `{(n + 1) ^ (-α) : n ∈ ℕ}` has lower box-counting dimension `(α + 1)⁻¹`. -/
theorem lowerBoxDim_range_rpow_neg {α : ℝ} (hα : 0 < α) :
    lowerBoxDim (range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) = ENNReal.ofReal (α + 1)⁻¹ :=
  le_antisymm ((lowerBoxDim_mono subset_union_right).trans_eq
    (lowerBoxDim_singleton_zero_union_range_rpow_neg hα)) <| by
    rw [← lowerBoxDim_closure]
    exact (lowerBoxDim_singleton_zero_union_range_rpow_neg hα).symm.trans_le
      (lowerBoxDim_mono (union_zero_subset_closure_range_rpow_neg hα))

/-- For `α > 0`, `{(n + 1) ^ (-α) : n ∈ ℕ}` has upper box-counting dimension `(α + 1)⁻¹`. -/
theorem upperBoxDim_range_rpow_neg {α : ℝ} (hα : 0 < α) :
    upperBoxDim (range fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) = ENNReal.ofReal (α + 1)⁻¹ :=
  le_antisymm ((upperBoxDim_mono subset_union_right).trans_eq
    (upperBoxDim_singleton_zero_union_range_rpow_neg hα)) <| by
    rw [← upperBoxDim_closure]
    exact (upperBoxDim_singleton_zero_union_range_rpow_neg hα).symm.trans_le
      (upperBoxDim_mono (union_zero_subset_closure_range_rpow_neg hα))

/-- **Box-counting dimension of the harmonic sequence.** The countable compact set
`{0} ∪ {1 / (n + 1) : n ∈ ℕ}` has lower and upper box-counting dimension `1 / 2`
(Bishop and Peres, Example 1.1.4). -/
theorem boxDim_harmonic :
    lowerBoxDim ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹) = 2⁻¹ ∧
      upperBoxDim ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹) = 2⁻¹ := by
  have h := And.intro
    (lowerBoxDim_singleton_zero_union_range_rpow_neg zero_lt_one)
    (upperBoxDim_singleton_zero_union_range_rpow_neg zero_lt_one)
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
theorem iSup_upperBoxDim_singleton_lt_lowerBoxDim_iUnion_harmonic :
    (⨆ n : ℕ, upperBoxDim ({((n : ℝ) + 1)⁻¹} : Set ℝ)) <
      lowerBoxDim (⋃ n : ℕ, ({((n : ℝ) + 1)⁻¹} : Set ℝ)) := by
  have hunion : (⋃ n : ℕ, ({((n : ℝ) + 1)⁻¹} : Set ℝ)) =
      range fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 : ℝ)) := by ext x; simp [Real.rpow_neg_one, eq_comm]
  rw [hunion, lowerBoxDim_range_rpow_neg zero_lt_one]
  simp only [upperBoxDim_singleton, iSup_const]; exact ENNReal.ofReal_pos.2 (by norm_num)

end PowerDecayAndHarmonic

section SharpnessExamples

/-- Sharpness of `hr : 0 < r` in `HolderOnWith.upperBoxDim_image_le`: at `r = 0`, giving `List Unit`
the zero pseudometric gives `upperBoxDim univ = 0`. `l ↦ (l.length + 1)⁻¹` is
`0`-Hölder with image of dimension `1 / 2 > 0 = 0 / 0`. -/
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
  · -- The pseudometric is induced by the constant map to the origin.
    have hedist : ∀ x y : List Unit, edist x y = 0 := fun _ _ ↦ edist_self (0 : ℝ)
    have hdim0 : upperBoxDim (univ : Set (List Unit)) = 0 :=
      upperBoxDim_eq_zero_of_ediam_eq_zero
        (le_antisymm (ediam_le_iff.2 fun x _ y _ => (hedist x y).le) bot_le)
    have himg : f '' univ = range fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 : ℝ)) := by
      ext y; simp only [image_univ, mem_range, f, Real.rpow_neg_one]
      exact ⟨fun ⟨l, hl⟩ => ⟨l.length, hl⟩, fun ⟨n, hn⟩ => ⟨List.replicate n (), by simpa using hn⟩⟩
    rw [hdim0, himg, upperBoxDim_range_rpow_neg zero_lt_one]; simp

private theorem upperBoxDim_image_harmonic {f : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hf : ∀ n : ℕ, f ((n : ℝ) + 1)⁻¹ = ((n : ℝ) + 1) ^ (-β)) :
    upperBoxDim (f '' ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹)) =
      ENNReal.ofReal (β + 1)⁻¹ := by
  rw [image_union, image_singleton, upperBoxDim_union, upperBoxDim_singleton, ← range_comp]
  simpa [Function.comp_def, hf] using upperBoxDim_range_rpow_neg hβ

/-- Sharpness of dividing by `r`: `x ↦ √x` is `1/2`-Hölder on the harmonic set (dim `1/2`) and
maps it onto `{0} ∪ {(n + 1) ^ (-1/2)}` (dim `2/3`). -/
example : HolderOnWith 1 (1 / 2 : ℝ≥0) Real.sqrt ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹) ∧
    upperBoxDim ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹) <
      upperBoxDim (Real.sqrt '' ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹)) := by
  refine ⟨Real.holderWith_sqrt.holderOnWith _, ?_⟩
  have h := upperBoxDim_image_harmonic (f := Real.sqrt)
    (by norm_num : (0 : ℝ) < 2⁻¹) fun n ↦ by
      rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity)]
  rw [h, boxDim_harmonic.2, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

/-- Sharpness of antilipschitzness: `x ↦ x ^ 2` is `2`-Lipschitz on the harmonic set (dim `1/2`),
yet lowers its box-counting dimension to `1/3`. -/
example : LipschitzOnWith 2 (fun x : ℝ => x ^ 2) ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹) ∧
    upperBoxDim ((fun x : ℝ => x ^ 2) '' ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹)) <
      upperBoxDim ({0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹) := by
  set H : Set ℝ := {0} ∪ range fun n : ℕ => ((n : ℝ) + 1)⁻¹ with hH
  have hIcc : H ⊆ Icc 0 1 := by
    rintro x (rfl | ⟨n, rfl⟩)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  refine ⟨LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_, ?_⟩
  · rw [Real.dist_eq, Real.dist_eq, show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul,
      abs_of_nonneg (by linarith [(hIcc hx).1, (hIcc hy).1]), NNReal.coe_ofNat]
    exact mul_le_mul_of_nonneg_right (by linarith [(hIcc hx).2, (hIcc hy).2]) (abs_nonneg _)
  · have h := upperBoxDim_image_harmonic (f := fun x : ℝ ↦ x ^ 2)
      (by norm_num : (0 : ℝ) < 2) fun n ↦ by
        rw [inv_pow, Real.rpow_neg (by positivity), Real.rpow_two]
    rw [hH, h, boxDim_harmonic.2, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

/-- Sharpness of `Bornology.IsBounded`: `univ : Set ℝ` has nonempty interior yet infinite dim. -/
example : (interior (univ : Set ℝ)).Nonempty ∧
    lowerBoxDim (univ : Set ℝ) ≠ Module.finrank ℝ ℝ := by
  have hnot : ¬TotallyBounded (univ : Set ℝ) :=
    fun h ↦ NormedSpace.unbounded_univ ℝ ℝ h.isBounded
  exact ⟨by simp, by rw [lowerBoxDim_eq_top_of_not_totallyBounded hnot]; simp⟩

/-- Closure invariance on `ℚ ∩ [0, 1]`: both box-counting dimensions are `1`, while `dimH = 0`. -/
example : lowerBoxDim (range ((↑) : ℚ → ℝ) ∩ Icc 0 1) = 1 ∧
    upperBoxDim (range ((↑) : ℚ → ℝ) ∩ Icc 0 1) = 1 ∧
    dimH (range ((↑) : ℚ → ℝ) ∩ Icc 0 1) = 0 := by
  have hcl : closure (range ((↑) : ℚ → ℝ) ∩ Icc 0 1) = Icc 0 1 := by
    rw [inter_comm, closure_ordConnected_inter_rat ordConnected_Icc
      ⟨0, by simp, 1, by simp, by simp⟩, closure_Icc]
  exact ⟨by rw [← lowerBoxDim_closure, hcl, lowerBoxDim_Icc zero_lt_one],
    by rw [← upperBoxDim_closure, hcl, upperBoxDim_Icc zero_lt_one],
    ((countable_range ((↑) : ℚ → ℝ)).mono inter_subset_left).dimH_zero⟩

end SharpnessExamples

end TauCeti
