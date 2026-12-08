/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Samples.EmpiricalCdf
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Distribution-free goodness-of-fit statistics

For a law `P` on the line with distribution function `F`, and a sample `x` of size `n` with
empirical distribution function `F_x`, the *Cramér–von Mises statistic* is `n ∫ (F_x - F)² dP`.
For two samples `x`, `y` with empirical distribution functions `F_x`, `F_y`, the *two-sample
Kolmogorov–Smirnov statistic* is `sup_t |F_x(t) - F_y(t)|`. Both are distribution-free: when the
observations are independent with a common law `P` whose distribution function is continuous, the
law of the statistic does not depend on `P`.

The proofs transport samples by inverse transform sampling. If `u` is a sample from the uniform
law on `(0, 1)`, then `i ↦ P.quantile (u i)` is a sample from `P`, and its empirical distribution
function at `t` is the empirical distribution function of `u` at `F(t)`
(`MeasureTheory.Measure.empiricalCdf_quantile_comp`). For continuous `F` this turns each statistic
of the transported sample into the statistic of `u` for the uniform law.

## Main definitions

* `TauCeti.cvmStatistic P x`: the Cramér–von Mises statistic `n ∫ (F_x - F)² dP` of a sample `x`
  of size `n`.
* `TauCeti.ksTwoSample x y`: the two-sample Kolmogorov–Smirnov statistic, as the supremum of
  `|F_x(t) - F_y(t)|` over rational `t`.

## Main results

* `MeasureTheory.Measure.map_pi_quantile_volume_Ioo`: inverse transform sampling for a sample.
* `TauCeti.ksTwoSample_eq_iSup_real`: the supremum over the rationals in `TauCeti.ksTwoSample` is
  the supremum over the reals, with `TauCeti.abs_empiricalCdf_sub_le_ksTwoSample`,
  `TauCeti.ksTwoSample_nonneg` and `TauCeti.ksTwoSample_le_one`.
* `MeasureTheory.Measure.measurable_cvmStatistic`, `TauCeti.measurable_ksTwoSample`: the statistics
  are measurable functions of the samples.
* `MeasureTheory.Measure.cvmStatistic_quantile_comp`,
  `MeasureTheory.Measure.ksTwoSample_quantile_comp`: for continuous `F`, the statistics of samples
  transported by the quantile function of `P` are the statistics of the original samples in
  `(0, 1)` for the uniform law.
* `MeasureTheory.Measure.map_cvmStatistic_pi`: for a probability law `P` with continuous
  distribution function, the law of the Cramér–von Mises statistic under `P ^ n` is its law under
  the uniform law on `[0, 1]`.
* `MeasureTheory.Measure.map_ksTwoSample_pi_eq`: the law of the two-sample Kolmogorov–Smirnov
  statistic under `P ^ m ⊗ P ^ n` is the same for all probability laws `P` without atoms.

For an empty sample the empirical distribution function is the junk value `0`, so
`ksTwoSample x y` is the supremum of `F_y` when `x` is empty, which is `1` for nonempty `y`; the
statements above hold for all sample sizes.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Example 12.13,
  pp. 170–171, and Corollary 19.21 with its proof, pp. 277–278.

The definitions and the transport argument follow B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), `CKSD/Nonparametric/GoodnessOfFit.lean`
(`CKSD.cramerVonMisesStatistic`, `CKSD.twoSampleKolmogorovSmirnovStatistic`,
`CKSD.pi_eq_map_pi_quantile`, `CKSD.finiteEmpiricalCDF_quantile_comp`,
`CKSD.map_cramerVonMisesStatistic_eq_uniform`,
`CKSD.map_twoSampleKolmogorovSmirnovStatistic_eq_uniform`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

namespace MeasureTheory.Measure

open TauCeti

/-! ### Inverse transform sampling of a sample -/

/-- **Inverse transform sampling for a sample.** Applying the quantile function of a probability
law `P` on `ℝ` to every coordinate pushes the product of uniform laws on the open unit interval
forward to the product law `P ^ κ`. -/
theorem map_pi_quantile_volume_Ioo (P : Measure ℝ) [IsProbabilityMeasure P] (κ : Type*)
    [Fintype κ] :
    (Measure.pi fun _ : κ ↦ volume.restrict (Ioo (0 : ℝ) 1)).map
      (fun u i ↦ P.quantile (u i)) = Measure.pi fun _ : κ ↦ P := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  rw [Measure.pi_map_pi fun _ ↦ (measurable_quantile P).aemeasurable]
  simp only [map_quantile_volume_Ioo P]

/-- The empirical distribution function of a sample in `(0, 1)` transported by the quantile
function of `P` is the empirical distribution function of the sample, evaluated along the
distribution function of `P`. -/
theorem empiricalCdf_quantile_comp (P : Measure ℝ) {u : κ → ℝ} (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1)
    (t : ℝ) :
    empiricalCdf (fun i ↦ P.quantile (u i)) t = empiricalCdf u (cdf P t) := by
  rw [empiricalCdf_eq_card_filter_div, empiricalCdf_eq_card_filter_div]
  simp only [quantile_le_iff P (hu _).1 (hu _).2]

end MeasureTheory.Measure

namespace TauCeti

/-- Almost every sample from the uniform law on the open unit interval has all its values in the
open unit interval. -/
private theorem ae_forall_mem_Ioo_pi (κ : Type*) [Fintype κ] :
    ∀ᵐ u ∂(Measure.pi fun _ : κ ↦ volume.restrict (Ioo (0 : ℝ) 1)), ∀ i, u i ∈ Ioo (0 : ℝ) 1 := by
  rw [← Measure.restrict_pi_pi]
  exact (ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)).mono
    fun u hu i ↦ hu i (mem_univ i)

/-! ### The Cramér–von Mises statistic -/

/-- The **Cramér–von Mises statistic** `n ∫ (F_x - F)² dP` of a sample `x` of size `n`, where `F_x`
is the empirical distribution function of `x` and `F` the distribution function of `P`. -/
def cvmStatistic (P : Measure ℝ) (x : κ → ℝ) : ℝ :=
  Fintype.card κ * ∫ t, (empiricalCdf x t - cdf P t) ^ 2 ∂P

/-- The defining formula of the Cramér–von Mises statistic. -/
theorem cvmStatistic_def (P : Measure ℝ) (x : κ → ℝ) :
    cvmStatistic P x = Fintype.card κ * ∫ t, (empiricalCdf x t - cdf P t) ^ 2 ∂P := (rfl)

/-- The Cramér–von Mises statistic of a sample indexed by `Fin n` is `n ∫ (F_x - F)² dP`. -/
theorem cvmStatistic_fin (P : Measure ℝ) {n : ℕ} (x : Fin n → ℝ) :
    cvmStatistic P x = n * ∫ t, (empiricalCdf x t - cdf P t) ^ 2 ∂P := by
  rw [cvmStatistic_def, Fintype.card_fin]

/-- The Cramér–von Mises statistic of the empty sample is `0`. -/
@[simp]
theorem cvmStatistic_of_isEmpty [IsEmpty κ] (P : Measure ℝ) (x : κ → ℝ) :
    cvmStatistic P x = 0 := by
  rw [cvmStatistic_def, Fintype.card_eq_zero, Nat.cast_zero, zero_mul]

/-- The Cramér–von Mises statistic is nonnegative. -/
theorem cvmStatistic_nonneg (P : Measure ℝ) (x : κ → ℝ) : 0 ≤ cvmStatistic P x := by
  rw [cvmStatistic_def]
  exact mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun t ↦ sq_nonneg _)

/-! ### The two-sample Kolmogorov–Smirnov statistic -/

/-- The **two-sample Kolmogorov–Smirnov statistic** `sup_t |F_x(t) - F_y(t)|` of samples `x`, `y`
with empirical distribution functions `F_x`, `F_y`, as a supremum over the rationals. It is the
supremum over the reals, see `TauCeti.ksTwoSample_eq_iSup_real`. -/
def ksTwoSample (x : κ → ℝ) (y : κ' → ℝ) : ℝ :=
  ⨆ t : ℚ, |empiricalCdf x t - empiricalCdf y t|

/-- The defining formula of the two-sample Kolmogorov–Smirnov statistic. -/
theorem ksTwoSample_def (x : κ → ℝ) (y : κ' → ℝ) :
    ksTwoSample x y = ⨆ t : ℚ, |empiricalCdf x t - empiricalCdf y t| := (rfl)

/-- Two empirical distribution functions differ by at most `1`. -/
theorem abs_empiricalCdf_sub_le_one (x : κ → ℝ) (y : κ' → ℝ) (t : ℝ) :
    |empiricalCdf x t - empiricalCdf y t| ≤ 1 :=
  abs_sub_le_iff.2 ⟨by linarith [empiricalCdf_le_one x t, empiricalCdf_nonneg y t],
    by linarith [empiricalCdf_le_one y t, empiricalCdf_nonneg x t]⟩

/-- The differences defining the two-sample Kolmogorov–Smirnov statistic are bounded above. -/
private theorem bddAbove_range_abs_empiricalCdf_sub (x : κ → ℝ) (y : κ' → ℝ) :
    BddAbove (range fun t : ℚ ↦ |empiricalCdf x t - empiricalCdf y t|) :=
  ⟨1, forall_mem_range.2 fun t ↦ abs_empiricalCdf_sub_le_one x y t⟩

/-- The two-sample Kolmogorov–Smirnov statistic is nonnegative. -/
theorem ksTwoSample_nonneg (x : κ → ℝ) (y : κ' → ℝ) : 0 ≤ ksTwoSample x y :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- The two-sample Kolmogorov–Smirnov statistic is at most `1`. -/
theorem ksTwoSample_le_one (x : κ → ℝ) (y : κ' → ℝ) : ksTwoSample x y ≤ 1 :=
  ciSup_le fun t ↦ abs_empiricalCdf_sub_le_one x y t

/-- The two-sample Kolmogorov–Smirnov statistic is symmetric in the two samples. -/
theorem ksTwoSample_comm (x : κ → ℝ) (y : κ' → ℝ) : ksTwoSample x y = ksTwoSample y x := by
  simp only [ksTwoSample_def, abs_sub_comm]

/-- The two-sample Kolmogorov–Smirnov statistic bounds the difference of the empirical
distribution functions at every real point, not only at the rational ones: the empirical
distribution functions are right continuous. -/
theorem abs_empiricalCdf_sub_le_ksTwoSample (x : κ → ℝ) (y : κ' → ℝ) (t : ℝ) :
    |empiricalCdf x t - empiricalCdf y t| ≤ ksTwoSample x y := by
  have hcont : Tendsto (fun s ↦ |empiricalCdf x s - empiricalCdf y s|) (𝓝[>] t)
      (𝓝 |empiricalCdf x t - empiricalCdf y t|) :=
    (((continuousWithinAt_Ici_empiricalCdf x t).sub
      (continuousWithinAt_Ici_empiricalCdf y t)).abs).mono Ioi_subset_Ici_self
  refine le_of_tendsto_of_frequently hcont (frequently_iff.2 fun {U} hU ↦ ?_)
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hb
  exact ⟨q, hsub ⟨hq₁, hq₂⟩, le_ciSup (bddAbove_range_abs_empiricalCdf_sub x y) q⟩

/-- The two-sample Kolmogorov–Smirnov statistic is the supremum of `|F_x(t) - F_y(t)|` over all real
`t`. -/
theorem ksTwoSample_eq_iSup_real (x : κ → ℝ) (y : κ' → ℝ) :
    ksTwoSample x y = ⨆ t : ℝ, |empiricalCdf x t - empiricalCdf y t| :=
  le_antisymm
    (ciSup_le fun q ↦ le_ciSup (f := fun t : ℝ ↦ |empiricalCdf x t - empiricalCdf y t|)
      ⟨1, forall_mem_range.2 fun t ↦ abs_empiricalCdf_sub_le_one x y t⟩ (q : ℝ))
    (ciSup_le fun t ↦ abs_empiricalCdf_sub_le_ksTwoSample x y t)

/-- The two-sample Kolmogorov–Smirnov statistic is a measurable function of the two samples. -/
theorem measurable_ksTwoSample :
    Measurable fun z : (κ → ℝ) × (κ' → ℝ) ↦ ksTwoSample z.1 z.2 :=
  Measurable.iSup fun t : ℚ ↦ continuous_abs.measurable.comp
    (((measurable_empiricalCdf (t : ℝ)).comp measurable_fst).sub
      ((measurable_empiricalCdf (t : ℝ)).comp measurable_snd))

/-- Two samples with the same index type have the same empirical distribution function value at
points above all their respective observations: the value is `1` for a nonempty index type and the
junk value `0` for an empty one. -/
theorem empiricalCdf_eq_of_forall_le {x x' : κ → ℝ} {t t' : ℝ} (h : ∀ i, x i ≤ t)
    (h' : ∀ i, x' i ≤ t') : empiricalCdf x t = empiricalCdf x' t' := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rw [empiricalCdf_of_isEmpty, empiricalCdf_of_isEmpty]
  · rw [empiricalCdf_eq_one_iff.2 h, empiricalCdf_eq_one_iff.2 h']

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

/-! ### Distribution-freeness -/

/-- The Cramér–von Mises statistic is a measurable function of the sample. -/
theorem measurable_cvmStatistic (P : Measure ℝ) [SFinite P] :
    Measurable (cvmStatistic P : (κ → ℝ) → ℝ) := by
  have h : Measurable fun z : (κ → ℝ) × ℝ ↦ (empiricalCdf z.1 z.2 - cdf P z.2) ^ 2 :=
    (measurable_uncurry_empiricalCdf.sub ((cdf P).mono.measurable.comp measurable_snd)).pow_const 2
  exact measurable_const.mul (h.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

/-- The distribution function of the uniform law on the open unit interval is the identity
there. -/
private theorem cdf_volume_restrict_Ioo {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    cdf (volume.restrict (Ioo (0 : ℝ) 1)) s = s := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← Probability.uniformMeasure_zero_one_eq_restrict_Ioc,
    Probability.cdf_uniformMeasure zero_lt_one, ite_eq_right (not_le.2 hs.1),
    ite_eq_right (not_le.2 hs.2), sub_zero, sub_zero, div_one]

/-- For a probability law `P` with continuous distribution function, the Cramér–von Mises
statistic for `P` of a sample in `(0, 1)` transported by the quantile function of `P` is the
Cramér–von Mises statistic of the sample for the uniform law on the open unit interval. -/
theorem cvmStatistic_quantile_comp (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Continuous (cdf P)) {u : κ → ℝ} (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) :
    cvmStatistic P (fun i ↦ P.quantile (u i)) =
      cvmStatistic (volume.restrict (Ioo (0 : ℝ) 1)) u := by
  have hg : Measurable fun t ↦ (empiricalCdf (fun i ↦ P.quantile (u i)) t - cdf P t) ^ 2 :=
    ((measurable_uncurry_empiricalCdf.comp (measurable_const.prodMk measurable_id)).sub
      (cdf P).mono.measurable).pow_const 2
  rw [cvmStatistic_def, cvmStatistic_def]
  congr 1
  nth_rewrite 1 [← map_quantile_volume_Ioo P]
  rw [integral_map (measurable_quantile P).aemeasurable hg.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [empiricalCdf_quantile_comp P hu, cdf_quantile P hP hs.1 hs.2, cdf_volume_restrict_Ioo hs]

/-- For a law `P` with continuous distribution function, the two-sample Kolmogorov–Smirnov
statistic of two samples in `(0, 1)` transported by the quantile function of `P` is the statistic
of the original samples. -/
theorem ksTwoSample_quantile_comp (P : Measure ℝ) (hP : Continuous (cdf P)) {u : κ → ℝ}
    {w : κ' → ℝ} (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) (hw : ∀ j, w j ∈ Ioo (0 : ℝ) 1) :
    ksTwoSample (fun i ↦ P.quantile (u i)) (fun j ↦ P.quantile (w j)) = ksTwoSample u w := by
  refine le_antisymm (ciSup_le fun q ↦ ?_) (ciSup_le fun q ↦ ?_)
  · rw [empiricalCdf_quantile_comp P hu, empiricalCdf_quantile_comp P hw]
    exact abs_empiricalCdf_sub_le_ksTwoSample u w _
  · rcases le_or_gt (q : ℝ) 0 with h₀ | h₀
    · rw [empiricalCdf_eq_zero_iff.2 fun i ↦ h₀.trans_lt (hu i).1,
        empiricalCdf_eq_zero_iff.2 fun j ↦ h₀.trans_lt (hw j).1, sub_self, abs_zero]
      exact ksTwoSample_nonneg _ _
    rcases lt_or_ge (q : ℝ) 1 with h₁ | h₁
    · have h := abs_empiricalCdf_sub_le_ksTwoSample (fun i ↦ P.quantile (u i))
        (fun j ↦ P.quantile (w j)) (P.quantile q)
      rwa [empiricalCdf_quantile_comp P hu, empiricalCdf_quantile_comp P hw,
        cdf_quantile P hP h₀ h₁] at h
    · obtain ⟨T₁, hT₁⟩ := (finite_range fun i ↦ P.quantile (u i)).bddAbove
      obtain ⟨T₂, hT₂⟩ := (finite_range fun j ↦ P.quantile (w j)).bddAbove
      rw [empiricalCdf_eq_of_forall_le (x' := fun i ↦ P.quantile (u i)) (t' := max T₁ T₂)
          (fun i ↦ (hu i).2.le.trans h₁) fun i ↦ (hT₁ (mem_range_self i)).trans (le_max_left _ _),
        empiricalCdf_eq_of_forall_le (x' := fun j ↦ P.quantile (w j)) (t' := max T₁ T₂)
          (fun j ↦ (hw j).2.le.trans h₁) fun j ↦ (hT₂ (mem_range_self j)).trans (le_max_right _ _)]
      exact abs_empiricalCdf_sub_le_ksTwoSample _ _ _

/-- **The Cramér–von Mises statistic is distribution-free.** For a probability law `P` on `ℝ`
with continuous distribution function, the law of the Cramér–von Mises statistic for `P` of a
sample from `P` is the law of the Cramér–von Mises statistic for the uniform law on `[0, 1]` of a
sample from that law. -/
theorem map_cvmStatistic_pi (P : Measure ℝ) [IsProbabilityMeasure P] (hP : Continuous (cdf P)) :
    (Measure.pi fun _ : κ ↦ P).map (cvmStatistic P) =
      (Measure.pi fun _ : κ ↦ volume.restrict (Icc (0 : ℝ) 1)).map
        (cvmStatistic (volume.restrict (Icc (0 : ℝ) 1))) := by
  have hQ : Measurable fun (u : κ → ℝ) (i : κ) ↦ P.quantile (u i) := by fun_prop
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).symm,
    ← map_pi_quantile_volume_Ioo P κ, Measure.map_map (measurable_cvmStatistic P) hQ]
  exact Measure.map_congr ((ae_forall_mem_Ioo_pi κ).mono fun u hu ↦
    cvmStatistic_quantile_comp P hP hu)

/-- For a probability law `P` without atoms, the law of the two-sample Kolmogorov–Smirnov
statistic of two samples from `P` is its law for two samples from the uniform law on the open
unit interval. -/
private theorem map_ksTwoSample_pi_eq_volume_Ioo (P : Measure ℝ) [IsProbabilityMeasure P]
    [NullSingletonClass P] :
    ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ' ↦ P)).map
        (fun z ↦ ksTwoSample z.1 z.2) =
      ((Measure.pi fun _ : κ ↦ volume.restrict (Ioo (0 : ℝ) 1)).prod
        (Measure.pi fun _ : κ' ↦ volume.restrict (Ioo (0 : ℝ) 1))).map
        (fun z ↦ ksTwoSample z.1 z.2) := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hQ : Measurable fun (u : κ → ℝ) (i : κ) ↦ P.quantile (u i) := by fun_prop
  have hQ' : Measurable fun (u : κ' → ℝ) (i : κ') ↦ P.quantile (u i) := by fun_prop
  rw [← map_pi_quantile_volume_Ioo P κ, ← map_pi_quantile_volume_Ioo P κ',
    Measure.map_prod_map _ _ hQ hQ', Measure.map_map measurable_ksTwoSample (hQ.prodMap hQ')]
  exact Measure.map_congr (((Measure.quasiMeasurePreserving_fst.ae (ae_forall_mem_Ioo_pi κ)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_forall_mem_Ioo_pi κ'))).mono fun z hz ↦
      ksTwoSample_quantile_comp P (continuous_cdf_of_noAtoms P) hz.1 hz.2)

/-- **The two-sample Kolmogorov–Smirnov statistic is distribution-free.** The law of the
statistic of two independent samples from a common probability law without atoms is the same for
all such laws. -/
theorem map_ksTwoSample_pi_eq (P P' : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] [NullSingletonClass P] [NullSingletonClass P'] :
    ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ' ↦ P)).map
        (fun z ↦ ksTwoSample z.1 z.2) =
      ((Measure.pi fun _ : κ ↦ P').prod (Measure.pi fun _ : κ' ↦ P')).map
        (fun z ↦ ksTwoSample z.1 z.2) :=
  (map_ksTwoSample_pi_eq_volume_Ioo P).trans (map_ksTwoSample_pi_eq_volume_Ioo P').symm

end MeasureTheory.Measure
