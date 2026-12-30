/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Analysis.SpecialFunctions.Pow.GrowthExponent
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.Data.ENNReal.Inv
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Upper and lower box-counting dimensions

For a subset `A` of a pseudo-emetric space, write `N(ε, A)` for Mathlib's covering number
`Metric.coveringNumber ε A`: the least cardinality, in `ℕ∞`, of a subset of `A` such that every
point of `A` lies at distance at most `ε` from one of its points. The *upper box-counting
dimension* of `A` is the infimum of the exponents `d ≥ 0` such that `N(ε, A) ≤ ε ^ (-d)` for all
sufficiently small `ε > 0`, and the *lower box-counting dimension* is the infimum of the exponents
`d ≥ 0` such that `N(ε, A) ≤ ε ^ (-d)` for arbitrarily small `ε > 0`. Both take values in `ℝ≥0∞`,
an infimum over no exponent being `∞`. These are the upper and lower Minkowski dimensions.

The box-counting dimensions measure a set by covers at a single scale, so they bound the
Hausdorff dimension from above: a cover of `A` by `N(ε, A)` closed balls of radius `ε` has
`∑ (diam)^t ≤ 2 ^ t ε ^ (t - d)` when `N(ε, A) ≤ ε ^ (-d)`, which tends to `0` for `t > d`.

## Main definitions

* `TauCeti.upperBoxDim A`: the upper box-counting dimension of `A`.
* `TauCeti.lowerBoxDim A`: the lower box-counting dimension of `A`.

## Main results

* `TauCeti.upperBoxDim_def` and `TauCeti.lowerBoxDim_def`: defining expressions of `upperBoxDim`
  and `lowerBoxDim`.
* `TauCeti.upperBoxDim_le_iff` and `TauCeti.lowerBoxDim_le_iff`: the dimension is at most `D`
  exactly when, for every exponent `d > D`, the covering numbers are eventually (respectively
  frequently) at most `ε ^ (-d)`.
* `TauCeti.upperBoxDim_le_of_eventually_le_mul` and `TauCeti.lowerBoxDim_le_of_frequently_le_mul`:
  a bound `N(ε, A) ≤ C ε ^ (-d)` for all small (respectively arbitrarily small) `ε > 0`, with a
  finite constant `C`, gives `upperBoxDim A ≤ d` (respectively `lowerBoxDim A ≤ d`).
* `TauCeti.le_lowerBoxDim_of_eventually_mul_le` and `TauCeti.le_upperBoxDim_of_frequently_mul_le`:
  a bound `c ε ^ (-d) ≤ N(ε, A)` for all small (respectively arbitrarily small) `ε > 0`, with
  `c ≠ 0`, gives `d ≤ lowerBoxDim A` (respectively `d ≤ upperBoxDim A`).
* `TauCeti.upperBoxDim_le_of_eventually_geometric_le_mul`: it is enough to have the bound
  `N(ε, A) ≤ C ε ^ (-d)`, with a finite constant `C`, at all but finitely many radii
  `ε = c * r ^ m` of a geometric sequence, with `0 < c` and `0 < r < 1`.
* `TauCeti.ae_upperBoxDim_le_of_lintegral_le_mul`: the first-moment method for random sets. Let
  `N m` be a.e.-measurable functions of `ω` that almost surely dominate the covering numbers of
  `A ω` at all but finitely many of these radii. If, for all but finitely many `m`, the mean of
  `N m` is at most `C ε ^ (-d)` with `ε = c * r ^ m`, then `upperBoxDim (A ω) ≤ d` almost surely.
* `TauCeti.lowerBoxDim_le_upperBoxDim`.
* `Set.Finite.upperBoxDim_eq_zero` and `Set.Finite.lowerBoxDim_eq_zero`: finite sets have both
  dimensions zero, although for two points at positive distance the exponent `0` itself does not
  satisfy the defining inequality.
* `TauCeti.upperBoxDim_eq_top_of_not_totallyBounded` and
  `TauCeti.lowerBoxDim_eq_top_of_not_totallyBounded`: a set that is not totally bounded has both
  dimensions infinite.
* `TauCeti.upperBoxDim_mono` and `TauCeti.lowerBoxDim_mono`: both dimensions are monotone in the
  set, although the covering number itself is not.
* `TauCeti.upperBoxDim_eq_zero_of_ediam_eq_zero` and `TauCeti.lowerBoxDim_eq_zero_of_ediam_eq_zero`:
  sets of extended diameter zero have both dimensions zero.
* `TauCeti.upperBoxDim_closure` and `TauCeti.lowerBoxDim_closure`: taking the closure preserves
  both dimensions.
* `Isometry.upperBoxDim_image`, `Isometry.lowerBoxDim_image`, `IsometryEquiv.upperBoxDim_image`,
  `IsometryEquiv.lowerBoxDim_image`, `IsometryEquiv.upperBoxDim_preimage`, and
  `IsometryEquiv.lowerBoxDim_preimage`: isometries and isometric equivalences preserve both
  dimensions.
* `HolderOnWith.upperBoxDim_image_le`, `HolderOnWith.lowerBoxDim_image_le`, and the corresponding
  `HolderWith`, `LipschitzOnWith`, `LipschitzWith`, and `AntilipschitzWith` bounds: a Hölder map
  of exponent `r > 0` divides either dimension by at most `r`, Lipschitz maps do not increase
  either dimension, and bi-Lipschitz maps (`LipschitzOnWith.upperBoxDim_image_eq_of_leftInvOn`,
  `LipschitzOnWith.lowerBoxDim_image_eq_of_leftInvOn`) preserve both.
* `TauCeti.upperBoxDim_union` and `TauCeti.upperBoxDim_insert`: the upper dimension of a union is
  the maximum of the two dimensions, using `Metric.coveringNumber_union_le`, so inserting a point
  leaves it unchanged.
* `TauCeti.max_lowerBoxDim_le_lowerBoxDim_union`: the lower dimension of a union is at least the
  maximum of the two
  lower dimensions, by monotonicity.
* `TauCeti.lowerBoxDim_union_eq_of_upperBoxDim_le`, `Set.Finite.lowerBoxDim_union`, and
  `TauCeti.lowerBoxDim_insert`: taking a union with a set whose upper dimension is at most
  `lowerBoxDim B` (in particular, a finite set or a single point) leaves the lower
  box-counting dimension unchanged.
* `TauCeti.coveringNumber_ne_top_of_le_mul_inv_rpow` and `TauCeti.tsum_minimalCover_rpow_le`: a
  bound `N(ε, A) ≤ C ε ^ (-d)` at one radius makes the minimal cover finite and bounds
  `t`-dimensional sums over it by `C * 2 ^ t * ε ^ (t - d)`.
* `TauCeti.hausdorffMeasure_eq_zero_of_frequently_coveringNumber_le`: if `N(ε, A) ≤ ε ^ (-d)` for
  arbitrarily small `ε`, then `μH[t] A = 0` for every `t > d`.
* `TauCeti.dimH_le_lowerBoxDim`: the Hausdorff dimension is at most the lower box-counting
  dimension, in every extended metric space.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Section 1.1 (the
  definitions) and inequality (1.2.3) (the comparison with the Hausdorff dimension).
-/

public section

open Filter Metric MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti

section PseudoEMetricSpace

variable {X : Type*} [PseudoEMetricSpace X] {A B : Set X}

/-- The **upper box-counting dimension** (upper Minkowski dimension) of a set `A`: the infimum of
the exponents `d ≥ 0` such that the covering number of `A` at radius `ε` is at most `ε ^ (-d)` for
all sufficiently small `ε > 0`. It is `∞` when no exponent qualifies. -/
noncomputable def upperBoxDim (A : Set X) : ℝ≥0∞ :=
  ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
    (coveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)

/-- The **lower box-counting dimension** (lower Minkowski dimension) of a set `A`: the infimum of
the exponents `d ≥ 0` such that the covering number of `A` at radius `ε` is at most `ε ^ (-d)` for
arbitrarily small `ε > 0`. It is `∞` when no exponent qualifies. -/
noncomputable def lowerBoxDim (A : Set X) : ℝ≥0∞ :=
  ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
    (coveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)

/-- Defining expression of `upperBoxDim`. -/
theorem upperBoxDim_def :
    upperBoxDim A = ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
      (coveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := (rfl)

/-- Defining expression of `lowerBoxDim`. -/
theorem lowerBoxDim_def :
    lowerBoxDim A = ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
      (coveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := (rfl)

/-- An exponent at which the covering numbers are eventually bounded bounds the upper box-counting
dimension. -/
theorem upperBoxDim_le_of_eventually {d : ℝ≥0}
    (h : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, (coveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)) :
    upperBoxDim A ≤ d :=
  iInf₂_le d h

/-- An exponent at which the covering numbers are frequently bounded bounds the lower box-counting
dimension. -/
theorem lowerBoxDim_le_of_frequently {d : ℝ≥0}
    (h : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, (coveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)) :
    lowerBoxDim A ≤ d :=
  iInf₂_le d h

/-- Above the upper box-counting dimension, the covering numbers are eventually bounded:
if `upperBoxDim A < d`, then `N(ε, A) ≤ ε ^ (-d)` for all small `ε > 0`. -/
theorem eventually_coveringNumber_le_of_upperBoxDim_lt {d : ℝ≥0} (h : upperBoxDim A < d) :
    ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, (coveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by
  simp only [upperBoxDim, iInf_lt_iff, exists_prop] at h
  obtain ⟨d₀, hd₀, hlt⟩ := h
  filter_upwards [hd₀, ENNReal.eventually_mul_inv_rpow_le ENNReal.one_ne_top
    (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hlt))] with ε h₁ h₂
  exact h₁.trans (by simpa using h₂)

/-- Above the lower box-counting dimension, the covering numbers are frequently bounded:
if `lowerBoxDim A < d`, then `N(ε, A) ≤ ε ^ (-d)` for arbitrarily small `ε > 0`. -/
theorem frequently_coveringNumber_le_of_lowerBoxDim_lt {d : ℝ≥0} (h : lowerBoxDim A < d) :
    ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, (coveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by
  simp only [lowerBoxDim, iInf_lt_iff, exists_prop] at h
  obtain ⟨d₀, hd₀, hlt⟩ := h
  refine hd₀.mp ?_
  filter_upwards [ENNReal.eventually_mul_inv_rpow_le ENNReal.one_ne_top
    (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hlt))] with ε h₂ h₁
  exact h₁.trans (by simpa using h₂)

/-- The upper box-counting dimension of `A` is at most `D` exactly when, for every exponent
`d > D`, the covering number of `A` at radius `ε` is at most `ε ^ (-d)` for all small `ε > 0`. -/
theorem upperBoxDim_le_iff {D : ℝ≥0∞} :
    upperBoxDim A ≤ D ↔ ∀ d : ℝ≥0, D < d →
      ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, (coveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) :=
  ⟨fun h _ hd => eventually_coveringNumber_le_of_upperBoxDim_lt (h.trans_lt hd),
    fun h => ENNReal.le_of_forall_nnreal_gt fun d hd => upperBoxDim_le_of_eventually (h d hd)⟩

/-- The lower box-counting dimension of `A` is at most `D` exactly when, for every exponent
`d > D`, the covering number of `A` at radius `ε` is at most `ε ^ (-d)` for arbitrarily small
`ε > 0`. -/
theorem lowerBoxDim_le_iff {D : ℝ≥0∞} :
    lowerBoxDim A ≤ D ↔ ∀ d : ℝ≥0, D < d →
      ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, (coveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) :=
  ⟨fun h _ hd => frequently_coveringNumber_le_of_lowerBoxDim_lt (h.trans_lt hd),
    fun h => ENNReal.le_of_forall_nnreal_gt fun d hd => lowerBoxDim_le_of_frequently (h d hd)⟩

/-- A bound `N(ε, A) ≤ C ε ^ (-d)` for all small `ε > 0`, with a finite constant `C`, bounds the
upper box-counting dimension by `d`. -/
theorem upperBoxDim_le_of_eventually_le_mul {C : ℝ≥0∞} (hC : C ≠ ∞) {d : ℝ≥0}
    (h : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, (coveringNumber ε A : ℝ≥0∞) ≤ C * (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)) :
    upperBoxDim A ≤ d :=
  upperBoxDim_le_iff.2 fun d' hd' => by
    filter_upwards [h, ENNReal.eventually_mul_inv_rpow_le hC
      (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd'))] with ε h₁ h₂
    exact h₁.trans h₂

/-- A bound `N(ε, A) ≤ C ε ^ (-d)` for arbitrarily small `ε > 0`, with a finite constant `C`,
bounds the lower box-counting dimension by `d`. -/
theorem lowerBoxDim_le_of_frequently_le_mul {C : ℝ≥0∞} (hC : C ≠ ∞) {d : ℝ≥0}
    (h : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, (coveringNumber ε A : ℝ≥0∞) ≤ C * (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)) :
    lowerBoxDim A ≤ d :=
  lowerBoxDim_le_iff.2 fun _ hd' =>
    h.mp <| (ENNReal.eventually_mul_inv_rpow_le hC
      (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd'))).mono fun _ h₂ h₁ => h₁.trans h₂

/-- A bound `c ε ^ (-d) ≤ N(ε, A)` for all small `ε > 0`, with `c ≠ 0`, bounds the lower
box-counting dimension from below by `d`. -/
theorem le_lowerBoxDim_of_eventually_mul_le {c : ℝ≥0∞} (hc : c ≠ 0) {d : ℝ≥0}
    (h : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, c * (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) ≤ (coveringNumber ε A : ℝ≥0∞)) :
    (d : ℝ≥0∞) ≤ lowerBoxDim A := by
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨d', hAd', hd'd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  obtain ⟨ε, hup, hlo, hlt'⟩ :=
    ((frequently_coveringNumber_le_of_lowerBoxDim_lt hAd').and_eventually
      (h.and (ENNReal.eventually_inv_rpow_lt_mul hc
        (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd'd))))).exists
  exact lt_irrefl _ (hlt'.trans_le (hlo.trans hup))

/-- A bound `c ε ^ (-d) ≤ N(ε, A)` for arbitrarily small `ε > 0`, with `c ≠ 0`, bounds the upper
box-counting dimension from below by `d`. -/
theorem le_upperBoxDim_of_frequently_mul_le {c : ℝ≥0∞} (hc : c ≠ 0) {d : ℝ≥0}
    (h : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, c * (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) ≤ (coveringNumber ε A : ℝ≥0∞)) :
    (d : ℝ≥0∞) ≤ upperBoxDim A := by
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨d', hAd', hd'd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  obtain ⟨ε, hlo, hup, hlt'⟩ := (h.and_eventually
    ((eventually_coveringNumber_le_of_upperBoxDim_lt hAd').and
      (ENNReal.eventually_inv_rpow_lt_mul hc
        (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd'd))))).exists
  exact lt_irrefl _ (hlt'.trans_le (hlo.trans hup))

/-- **Box dimension along a geometric sequence of radii.** If `N(ε, A) ≤ C ε ^ (-d)` for all but
finitely many of the radii `ε = c * r ^ m`, with `0 < c`, `0 < r < 1` and a finite constant `C`,
then the upper box-counting dimension of `A` is at most `d`. -/
theorem upperBoxDim_le_of_eventually_geometric_le_mul {c r : ℝ≥0} (hc : 0 < c) (hr₀ : 0 < r)
    (hr₁ : r < 1) {C : ℝ≥0∞} (hC : C ≠ ∞) {d : ℝ≥0}
    (h : ∀ᶠ m : ℕ in atTop, (coveringNumber (c * r ^ m) A : ℝ≥0∞) ≤
      C * ((c * r ^ m : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)) :
    upperBoxDim A ≤ d := by
  rw [upperBoxDim_def, AntitoneOn.iInf_eventually_le_inv_rpow_eq_geometric
    (fun _ _ _ _ hle => ENat.toENNReal_le.2 (coveringNumber_anti hle)) hc hr₀ hr₁]
  exact ((tendsto_mul_pow_nhdsGT_zero hc hr₀ hr₁).iInf_eventually_le_inv_rpow_le_of_le_mul hC h)
    |>.trans (iInf₂_le d (.of_forall fun _ => le_rfl))

/-- The lower box-counting dimension is at most the upper one. -/
theorem lowerBoxDim_le_upperBoxDim : lowerBoxDim A ≤ upperBoxDim A :=
  le_iInf₂ fun _ hd => lowerBoxDim_le_of_frequently hd.frequently

/-- A finite set has upper box-counting dimension zero: its covering numbers are bounded, by its
cardinality, so every positive exponent qualifies. The infimum is not attained when `A` consists
of two points at positive distance, since then `N(ε, A) = 2 > ε ^ 0` for small `ε`. -/
theorem _root_.Set.Finite.upperBoxDim_eq_zero (hA : A.Finite) : upperBoxDim A = 0 := by
  refine le_antisymm
    (ENNReal.le_of_forall_nnreal_gt fun d hd => upperBoxDim_le_of_eventually ?_) bot_le
  have hcard : (A.encard : ℝ≥0∞) ≠ ∞ := ENat.toENNReal_ne_top.2 hA.encard_lt_top.ne
  filter_upwards [ENNReal.eventually_mul_inv_rpow_le hcard (d := 0) (d' := d)
    (NNReal.coe_pos.2 (ENNReal.coe_pos.1 hd))] with ε hε
  calc (coveringNumber ε A : ℝ≥0∞) ≤ A.encard :=
        ENat.toENNReal_le.2 (coveringNumber_le_encard_self A)
    _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by simpa using hε

/-- A finite set has lower box-counting dimension zero. -/
theorem _root_.Set.Finite.lowerBoxDim_eq_zero (hA : A.Finite) : lowerBoxDim A = 0 :=
  le_antisymm (lowerBoxDim_le_upperBoxDim.trans_eq hA.upperBoxDim_eq_zero) bot_le

@[simp]
theorem upperBoxDim_empty : upperBoxDim (∅ : Set X) = 0 :=
  finite_empty.upperBoxDim_eq_zero

@[simp]
theorem lowerBoxDim_empty : lowerBoxDim (∅ : Set X) = 0 :=
  finite_empty.lowerBoxDim_eq_zero

@[simp]
theorem upperBoxDim_singleton (x : X) : upperBoxDim ({x} : Set X) = 0 :=
  (finite_singleton x).upperBoxDim_eq_zero

@[simp]
theorem lowerBoxDim_singleton (x : X) : lowerBoxDim ({x} : Set X) = 0 :=
  (finite_singleton x).lowerBoxDim_eq_zero

/-- A set of extended diameter zero has upper box-counting dimension zero. -/
theorem upperBoxDim_eq_zero_of_ediam_eq_zero (hA : ediam A = 0) : upperBoxDim A = 0 := by
  refine le_antisymm
    (upperBoxDim_le_of_eventually_le_mul (C := 1) ENNReal.one_ne_top (d := 0)
      (Eventually.of_forall fun ε ↦ ?_)) bot_le
  simpa using ENat.toENNReal_le.2 (coveringNumber_le_one_of_ediam_le (by simp [hA]))

/-- A set of extended diameter zero has lower box-counting dimension zero. -/
theorem lowerBoxDim_eq_zero_of_ediam_eq_zero (hA : ediam A = 0) : lowerBoxDim A = 0 :=
  le_antisymm (lowerBoxDim_le_upperBoxDim.trans_eq (upperBoxDim_eq_zero_of_ediam_eq_zero hA))
    bot_le

/-- A bound `N(ε, A) ≤ C ε ^ (-d)` at a radius `ε > 0`, with a finite constant `C`, forces the
covering number to be finite. -/
theorem coveringNumber_ne_top_of_le_mul_inv_rpow {C ε d : ℝ≥0} (hε : 0 < ε)
    (h : (coveringNumber ε A : ℝ≥0∞) ≤ C * (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)) : coveringNumber ε A ≠ ⊤ :=
  ENat.toENNReal_ne_top.1 <| ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg d.coe_nonneg
      (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 hε.ne')))) h

/-- If `N(ε, A) ≤ C ε ^ (-d)` at a radius `ε > 0`, then numbers `f y ≤ 2 ε`, one for each point `y`
of a minimal cover of `A`, have `∑ (f y) ^ t ≤ C * 2 ^ t * ε ^ (t - d)` for every `t ≥ 0`. This
applies to the diameters of the closed balls of radius `ε` about the points of the cover. -/
theorem tsum_minimalCover_rpow_le {C ε d : ℝ≥0} {t : ℝ} (ht : 0 ≤ t) (hε : 0 < ε)
    (h : (coveringNumber ε A : ℝ≥0∞) ≤ C * (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ))
    {f : minimalCover ε A → ℝ≥0∞} (hf : ∀ y, f y ≤ 2 * ε) :
    ∑' y, f y ^ t ≤ C * 2 ^ t * (ε : ℝ≥0∞) ^ (t - d) := by
  have h0 : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hε.ne'
  calc ∑' y, f y ^ t
      ≤ ∑' _ : minimalCover ε A, (2 * (ε : ℝ≥0∞)) ^ t :=
        tsum_le_tsum fun y => ENNReal.rpow_le_rpow (hf y) ht
    _ = coveringNumber ε A * (2 * (ε : ℝ≥0∞)) ^ t := by
        rw [ENNReal.tsum_const, ENat.card_coe_set_eq,
          encard_minimalCover (coveringNumber_ne_top_of_le_mul_inv_rpow hε h)]
    _ ≤ C * (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) * (2 * (ε : ℝ≥0∞)) ^ t := by gcongr
    _ = C * 2 ^ t * (ε : ℝ≥0∞) ^ (t - d) := by
        rw [ENNReal.rpow_sub _ _ h0 ENNReal.coe_ne_top, ENNReal.mul_rpow_of_nonneg _ _ ht,
          ENNReal.inv_rpow, div_eq_mul_inv]
        ring

/-- A set that is not totally bounded has infinite lower box-counting dimension: its covering
numbers are infinite at every small radius. -/
theorem lowerBoxDim_eq_top_of_not_totallyBounded (hA : ¬TotallyBounded A) :
    lowerBoxDim A = ∞ := by
  -- Some radius `ε₀ > 0` admits no finite cover of `A`.
  obtain ⟨ε₀, hε₀, hN⟩ : ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ coveringNumber ε₀ A = ⊤ := by
    by_contra! h
    refine hA (EMetric.totallyBounded_iff.2 fun r hr => ?_)
    obtain ⟨ε₀, hε₀, hε₀r⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
    obtain ⟨C, -, hCfin, hC, -⟩ :=
      exists_set_encard_eq_coveringNumber (h ε₀ (ENNReal.coe_pos.1 hε₀))
    refine ⟨C, hCfin, (isCover_iff_subset_iUnion_closedEBall.1 hC).trans ?_⟩
    exact iUnion₂_mono fun y _ z hz =>
      mem_eball.2 ((mem_closedEBall.1 hz).trans_lt hε₀r)
  simp only [lowerBoxDim, iInf_eq_top, ENNReal.coe_ne_top, imp_false]
  intro d hd
  obtain ⟨ε, hle, hε⟩ := (hd.and_eventually (Ioo_mem_nhdsGT hε₀)).exists
  exact coveringNumber_ne_top_of_le_mul_inv_rpow (C := 1) hε.1 (by simpa using hle)
    (top_unique (hN ▸ coveringNumber_anti hε.2.le))

/-- A set that is not totally bounded has infinite upper box-counting dimension. -/
theorem upperBoxDim_eq_top_of_not_totallyBounded (hA : ¬TotallyBounded A) :
    upperBoxDim A = ∞ :=
  top_unique ((lowerBoxDim_eq_top_of_not_totallyBounded hA).symm.trans_le
    lowerBoxDim_le_upperBoxDim)

/-- For `A ⊆ B` and `d₀ < d`, a bound `N(ε / 2, B) ≤ (ε / 2) ^ (-d₀)` gives
`N(ε, A) ≤ ε ^ (-d)` for all small `ε > 0`. -/
private theorem eventually_coveringNumber_le_of_subset (hAB : A ⊆ B) {d₀ d : ℝ≥0} (hd : d₀ < d) :
    ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
      (coveringNumber (ε / 2) B : ℝ≥0∞) ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) →
        (coveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by
  have h2 : (2 : ℝ≥0∞) ^ (d₀ : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg d₀.coe_nonneg ENNReal.ofNat_ne_top
  filter_upwards [ENNReal.eventually_mul_inv_rpow_le h2 (NNReal.coe_lt_coe.2 hd)] with ε hε hB
  calc (coveringNumber ε A : ℝ≥0∞) ≤ coveringNumber (ε / 2) B :=
        ENat.toENNReal_le.2 (coveringNumber_subset_le hAB)
    _ ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := hB
    _ = 2 ^ (d₀ : ℝ) * (ε : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ d₀.coe_nonneg]
      simp [ENNReal.coe_div, ENNReal.div_eq_inv_mul, ENNReal.mul_inv]
    _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := hε

/-- The upper box-counting dimension is monotone in the set. The covering number itself is not,
because the centres of a cover must lie in the set. -/
@[gcongr]
theorem upperBoxDim_mono (hAB : A ⊆ B) : upperBoxDim A ≤ upperBoxDim B := by
  refine upperBoxDim_le_iff.2 fun d hd => ?_
  obtain ⟨d₀, hBd₀, hd₀d⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hd
  have h2 : Tendsto (fun ε : ℝ≥0 => ε / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    (tendsto_const_mul_nhdsGT_zero (inv_pos.2 two_pos)).congr fun ε => inv_mul_eq_div 2 ε
  exact (h2.eventually
    (eventually_coveringNumber_le_of_upperBoxDim_lt hBd₀)).mp
    (eventually_coveringNumber_le_of_subset hAB (ENNReal.coe_lt_coe.1 hd₀d))

/-- The upper box-counting dimension of `A ∪ B` is the maximum of the upper box-counting
dimensions of `A` and `B`. -/
@[simp]
theorem upperBoxDim_union (A B : Set X) :
    upperBoxDim (A ∪ B) = max (upperBoxDim A) (upperBoxDim B) := by
  refine le_antisymm (upperBoxDim_le_iff.2 fun d hd => ?_) ?_
  · obtain ⟨d₀, hdim, hd₀d⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hd
    have hA : upperBoxDim A < d₀ := (le_max_left _ _).trans_lt hdim
    have hB : upperBoxDim B < d₀ := (le_max_right _ _).trans_lt hdim
    have hexp : (d₀ : ℝ) < (d : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd₀d)
    filter_upwards [eventually_coveringNumber_le_of_upperBoxDim_lt hA,
      eventually_coveringNumber_le_of_upperBoxDim_lt hB,
      ENNReal.eventually_mul_inv_rpow_le (c := 2) ENNReal.ofNat_ne_top hexp] with ε hεA hεB hε
    calc
      (coveringNumber ε (A ∪ B) : ℝ≥0∞)
          ≤ (coveringNumber ε A : ℝ≥0∞) + (coveringNumber ε B : ℝ≥0∞) := by
            rw [← ENat.toENNReal_add]
            exact ENat.toENNReal_le.2 (coveringNumber_union_le ε A B)
      _ ≤ 2 * (ε : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := by
        rw [two_mul]
        exact add_le_add hεA hεB
      _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := hε
  · exact max_le (upperBoxDim_mono Set.subset_union_left) (upperBoxDim_mono Set.subset_union_right)

/-- Inserting a point does not change the upper box-counting dimension. -/
@[simp]
theorem upperBoxDim_insert (x : X) (A : Set X) : upperBoxDim (insert x A) = upperBoxDim A := by
  rw [← singleton_union, upperBoxDim_union, upperBoxDim_singleton, max_eq_right zero_le]

/-- The lower box-counting dimension is monotone in the set. -/
@[gcongr]
theorem lowerBoxDim_mono (hAB : A ⊆ B) : lowerBoxDim A ≤ lowerBoxDim B := by
  refine lowerBoxDim_le_iff.2 fun d hd => ?_
  obtain ⟨d₀, hBd₀, hd₀d⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hd
  -- Substituting `ε = 2 ε'` turns the frequent bound for `B` at `ε'` into one at `ε / 2`.
  have hB : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
      (coveringNumber (ε / 2) B : ℝ≥0∞) ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) :=
    (tendsto_const_mul_nhdsGT_zero two_pos).frequently (p := fun ε : ℝ≥0 =>
      (coveringNumber (ε / 2) B : ℝ≥0∞) ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ))
      (by simpa using frequently_coveringNumber_le_of_lowerBoxDim_lt hBd₀)
  exact hB.mp (eventually_coveringNumber_le_of_subset hAB (ENNReal.coe_lt_coe.1 hd₀d))

/-- An isometry preserves the upper box-counting dimension. -/
theorem _root_.Isometry.upperBoxDim_image {Y : Type*} [PseudoEMetricSpace Y] {f : X → Y}
    (hf : Isometry f) (A : Set X) : upperBoxDim (f '' A) = upperBoxDim A := by
  simp only [upperBoxDim, hf.coveringNumber_image_eq]

/-- Taking the closure of a set does not change its upper box-counting dimension
(Bishop and Peres, Section 1.1). -/
@[simp]
theorem upperBoxDim_closure (A : Set X) : upperBoxDim (closure A) = upperBoxDim A := by
  refine le_antisymm ?_ (upperBoxDim_mono subset_closure)
  exact le_iInf₂ fun d hd ↦ upperBoxDim_le_of_eventually <| hd.mono fun ε hε ↦
    (ENat.toENNReal_le.2 (coveringNumber_closure_le ε A)).trans hε

/-- Taking the closure of a set does not change its lower box-counting dimension
(Bishop and Peres, Section 1.1). -/
@[simp]
theorem lowerBoxDim_closure (A : Set X) : lowerBoxDim (closure A) = lowerBoxDim A := by
  refine le_antisymm ?_ (lowerBoxDim_mono subset_closure)
  exact le_iInf₂ fun d hd ↦ lowerBoxDim_le_of_frequently <| hd.mono fun ε hε ↦
    (ENat.toENNReal_le.2 (coveringNumber_closure_le ε A)).trans hε

/-- An isometry preserves the lower box-counting dimension. -/
theorem _root_.Isometry.lowerBoxDim_image {Y : Type*} [PseudoEMetricSpace Y] {f : X → Y}
    (hf : Isometry f) (A : Set X) : lowerBoxDim (f '' A) = lowerBoxDim A := by
  simp only [lowerBoxDim, hf.coveringNumber_image_eq]

private theorem tendsto_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ≥0 ↦ ε ^ r) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((NNReal.continuous_rpow_const hr.le).tendsto' 0 0 (NNReal.zero_rpow hr.ne')).mono_left
      nhdsWithin_le_nhds)
    (Eventually.mono self_mem_nhdsWithin fun _ hε ↦ NNReal.rpow_pos hε)

private theorem tendsto_const_mul_rpow_nhdsGT_zero {C : ℝ≥0} (hC : 0 < C) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ≥0 ↦ C * ε ^ r) (𝓝[>] 0) (𝓝[>] 0) :=
  (tendsto_const_mul_nhdsGT_zero hC).comp (tendsto_rpow_nhdsGT_zero hr)

private theorem const_rpow_mul_const_mul_rpow_inv_rpow {C ε d r : ℝ≥0} (hC : 0 < C) (hr : 0 < r) :
    (C : ℝ≥0∞) ^ ((d / r : ℝ≥0) : ℝ) * ((C * ε ^ (r : ℝ) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ ((d / r : ℝ≥0) : ℝ) =
      (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by
  have hC0 : (C : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hC.ne'
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ r.coe_nonneg,
    ENNReal.mul_inv (.inl hC0) (.inl ENNReal.coe_ne_top),
    ENNReal.mul_rpow_of_nonneg _ _ (d / r : ℝ≥0).coe_nonneg, ← mul_assoc,
    ← ENNReal.mul_rpow_of_nonneg _ _ (d / r : ℝ≥0).coe_nonneg,
    ENNReal.mul_inv_cancel hC0 ENNReal.coe_ne_top, ENNReal.one_rpow, one_mul,
    ← ENNReal.inv_rpow, ← ENNReal.rpow_mul, NNReal.coe_div,
    mul_div_cancel₀ _ (NNReal.coe_pos.2 hr).ne']

/-- If `f` is Hölder continuous on `A` with exponent `r > 0`, then
`upperBoxDim (f '' A) ≤ upperBoxDim A / r`. -/
theorem _root_.HolderOnWith.upperBoxDim_image_le {Y : Type*} [PseudoEMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} (hf : HolderOnWith C r f A) (hr : 0 < r) :
    upperBoxDim (f '' A) ≤ upperBoxDim A / r := by
  rcases eq_zero_or_pos C with rfl | hC
  · have hdiam : ediam (f '' A) = 0 :=
      le_antisymm (by simpa using hf.ediam_image_le) bot_le
    rw [upperBoxDim_eq_zero_of_ediam_eq_zero hdiam]
    exact bot_le
  · rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.coe_ne_zero.2 hr.ne')) (.inl ENNReal.coe_ne_top)]
    refine ENNReal.le_of_forall_nnreal_gt fun d hd ↦ ?_
    rw [← ENNReal.le_div_iff_mul_le (.inl (ENNReal.coe_ne_zero.2 hr.ne'))
      (.inl ENNReal.coe_ne_top), ← ENNReal.coe_div hr.ne']
    have hr' : (0 : ℝ) < r := NNReal.coe_pos.2 hr
    let φ : ℝ≥0 → ℝ≥0 := fun δ ↦ (δ / C) ^ (r : ℝ)⁻¹
    have hφ : Tendsto φ (𝓝[>] 0) (𝓝[>] 0) :=
      (tendsto_rpow_nhdsGT_zero (inv_pos.2 hr')).comp
        ((tendsto_const_mul_nhdsGT_zero (inv_pos.2 hC)).congr fun δ ↦ inv_mul_eq_div C δ)
    refine upperBoxDim_le_of_eventually_le_mul
      (C := (C : ℝ≥0∞) ^ ((d / r : ℝ≥0) : ℝ))
      (ENNReal.rpow_ne_top_of_nonneg (d / r : ℝ≥0).coe_nonneg ENNReal.coe_ne_top) ?_
    filter_upwards [hφ.eventually (eventually_coveringNumber_le_of_upperBoxDim_lt hd)] with δ hδ
    have hCφ : C * φ δ ^ (r : ℝ) = δ := by
      simp only [φ, ← NNReal.rpow_mul, inv_mul_cancel₀ hr'.ne', NNReal.rpow_one,
        mul_div_cancel₀ _ hC.ne']
    calc (coveringNumber δ (f '' A) : ℝ≥0∞)
        = (coveringNumber (C * φ δ ^ (r : ℝ)) (f '' A) : ℝ≥0∞) := by rw [hCφ]
      _ ≤ (coveringNumber (φ δ) A : ℝ≥0∞) := ENat.toENNReal_le.2 (hf.coveringNumber_image_le _)
      _ ≤ (φ δ : ℝ≥0∞)⁻¹ ^ (d : ℝ) := hδ
      _ = (C : ℝ≥0∞) ^ ((d / r : ℝ≥0) : ℝ) * (δ : ℝ≥0∞)⁻¹ ^ ((d / r : ℝ≥0) : ℝ) := by
          rw [← const_rpow_mul_const_mul_rpow_inv_rpow (ε := φ δ) hC hr, hCφ]

/-- If `f` is Hölder continuous on `A` with exponent `r > 0`, then
`lowerBoxDim (f '' A) ≤ lowerBoxDim A / r`. -/
theorem _root_.HolderOnWith.lowerBoxDim_image_le {Y : Type*} [PseudoEMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} (hf : HolderOnWith C r f A) (hr : 0 < r) :
    lowerBoxDim (f '' A) ≤ lowerBoxDim A / r := by
  rcases eq_zero_or_pos C with rfl | hC
  · have hdiam : ediam (f '' A) = 0 :=
      le_antisymm (by simpa using hf.ediam_image_le) bot_le
    rw [lowerBoxDim_eq_zero_of_ediam_eq_zero hdiam]
    exact bot_le
  · rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.coe_ne_zero.2 hr.ne')) (.inl ENNReal.coe_ne_top)]
    refine ENNReal.le_of_forall_nnreal_gt fun d hd ↦ ?_
    rw [← ENNReal.le_div_iff_mul_le (.inl (ENNReal.coe_ne_zero.2 hr.ne'))
      (.inl ENNReal.coe_ne_top), ← ENNReal.coe_div hr.ne']
    have hfreq := (tendsto_const_mul_rpow_nhdsGT_zero hC (NNReal.coe_pos.2 hr)).frequently
      (p := fun δ : ℝ≥0 ↦ (coveringNumber δ (f '' A) : ℝ≥0∞) ≤
        (C : ℝ≥0∞) ^ ((d / r : ℝ≥0) : ℝ) * (δ : ℝ≥0∞)⁻¹ ^ ((d / r : ℝ≥0) : ℝ))
      ((frequently_coveringNumber_le_of_lowerBoxDim_lt hd).mono fun ε hε ↦ by
        calc (coveringNumber (C * ε ^ (r : ℝ)) (f '' A) : ℝ≥0∞)
            ≤ (coveringNumber ε A : ℝ≥0∞) := ENat.toENNReal_le.2 (hf.coveringNumber_image_le ε)
          _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := hε
          _ = (C : ℝ≥0∞) ^ ((d / r : ℝ≥0) : ℝ) *
                ((C * ε ^ (r : ℝ) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ ((d / r : ℝ≥0) : ℝ) :=
              (const_rpow_mul_const_mul_rpow_inv_rpow hC hr).symm)
    exact lowerBoxDim_le_of_frequently_le_mul
      (ENNReal.rpow_ne_top_of_nonneg (d / r : ℝ≥0).coe_nonneg ENNReal.coe_ne_top) hfreq

/-- If `f` is Hölder continuous with exponent `r > 0`, then
`upperBoxDim (f '' A) ≤ upperBoxDim A / r`. -/
theorem _root_.HolderWith.upperBoxDim_image_le {Y : Type*} [PseudoEMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} (hf : HolderWith C r f) (hr : 0 < r) (A : Set X) :
    upperBoxDim (f '' A) ≤ upperBoxDim A / r :=
  (hf.holderOnWith A).upperBoxDim_image_le hr

/-- If `f` is Hölder continuous with exponent `r > 0`, then
`lowerBoxDim (f '' A) ≤ lowerBoxDim A / r`. -/
theorem _root_.HolderWith.lowerBoxDim_image_le {Y : Type*} [PseudoEMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} (hf : HolderWith C r f) (hr : 0 < r) (A : Set X) :
    lowerBoxDim (f '' A) ≤ lowerBoxDim A / r :=
  (hf.holderOnWith A).lowerBoxDim_image_le hr

/-- If `f` is Hölder continuous with exponent `r > 0`, then
`upperBoxDim (range f) ≤ upperBoxDim univ / r`. -/
theorem _root_.HolderWith.upperBoxDim_range_le {Y : Type*} [PseudoEMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} (hf : HolderWith C r f) (hr : 0 < r) :
    upperBoxDim (range f) ≤ upperBoxDim (univ : Set X) / r :=
  image_univ (f := f) ▸ hf.upperBoxDim_image_le hr univ

/-- If `f` is Hölder continuous with exponent `r > 0`, then
`lowerBoxDim (range f) ≤ lowerBoxDim univ / r`. -/
theorem _root_.HolderWith.lowerBoxDim_range_le {Y : Type*} [PseudoEMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} (hf : HolderWith C r f) (hr : 0 < r) :
    lowerBoxDim (range f) ≤ lowerBoxDim (univ : Set X) / r :=
  image_univ (f := f) ▸ hf.lowerBoxDim_image_le hr univ

/-- A Lipschitz map on `A` does not increase the upper box-counting dimension of `A`. -/
theorem _root_.LipschitzOnWith.upperBoxDim_image_le {Y : Type*} [PseudoEMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzOnWith K f A) :
    upperBoxDim (f '' A) ≤ upperBoxDim A := by
  simpa using hf.holderOnWith.upperBoxDim_image_le zero_lt_one

/-- A Lipschitz map on `A` does not increase the lower box-counting dimension of `A`. -/
theorem _root_.LipschitzOnWith.lowerBoxDim_image_le {Y : Type*} [PseudoEMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzOnWith K f A) :
    lowerBoxDim (f '' A) ≤ lowerBoxDim A := by
  simpa using hf.holderOnWith.lowerBoxDim_image_le zero_lt_one

/-- A Lipschitz map does not increase the upper box-counting dimension of any set. -/
theorem _root_.LipschitzWith.upperBoxDim_image_le {Y : Type*} [PseudoEMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) (A : Set X) :
    upperBoxDim (f '' A) ≤ upperBoxDim A :=
  hf.lipschitzOnWith.upperBoxDim_image_le

/-- A Lipschitz map does not increase the lower box-counting dimension of any set. -/
theorem _root_.LipschitzWith.lowerBoxDim_image_le {Y : Type*} [PseudoEMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) (A : Set X) :
    lowerBoxDim (f '' A) ≤ lowerBoxDim A :=
  hf.lipschitzOnWith.lowerBoxDim_image_le

/-- The upper box-counting dimension of the range of a Lipschitz map is at most that of its
domain. -/
theorem _root_.LipschitzWith.upperBoxDim_range_le {Y : Type*} [PseudoEMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) :
    upperBoxDim (range f) ≤ upperBoxDim (univ : Set X) :=
  image_univ (f := f) ▸ hf.upperBoxDim_image_le univ

/-- The lower box-counting dimension of the range of a Lipschitz map is at most that of its
domain. -/
theorem _root_.LipschitzWith.lowerBoxDim_range_le {Y : Type*} [PseudoEMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) :
    lowerBoxDim (range f) ≤ lowerBoxDim (univ : Set X) :=
  image_univ (f := f) ▸ hf.lowerBoxDim_image_le univ

/-- A map that is Lipschitz on `A` with a Lipschitz left inverse on `f '' A` preserves the upper
box-counting dimension of `A`. -/
theorem _root_.LipschitzOnWith.upperBoxDim_image_eq_of_leftInvOn {Y : Type*}
    [PseudoEMetricSpace Y] {K₁ K₂ : ℝ≥0} {f : X → Y} {g : Y → X}
    (hf : LipschitzOnWith K₁ f A) (hg : LipschitzOnWith K₂ g (f '' A))
    (hinv : LeftInvOn g f A) : upperBoxDim (f '' A) = upperBoxDim A :=
  le_antisymm hf.upperBoxDim_image_le <| by
    simpa only [hinv.image_image] using hg.upperBoxDim_image_le

/-- A map that is Lipschitz on `A` with a Lipschitz left inverse on `f '' A` preserves the lower
box-counting dimension of `A`. -/
theorem _root_.LipschitzOnWith.lowerBoxDim_image_eq_of_leftInvOn {Y : Type*}
    [PseudoEMetricSpace Y] {K₁ K₂ : ℝ≥0} {f : X → Y} {g : Y → X}
    (hf : LipschitzOnWith K₁ f A) (hg : LipschitzOnWith K₂ g (f '' A))
    (hinv : LeftInvOn g f A) : lowerBoxDim (f '' A) = lowerBoxDim A :=
  le_antisymm hf.lowerBoxDim_image_le <| by
    simpa only [hinv.image_image] using hg.lowerBoxDim_image_le

/-- An antilipschitz map does not decrease the upper box-counting dimension of any set. -/
theorem _root_.AntilipschitzWith.le_upperBoxDim_image {Y : Type*} [PseudoEMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : AntilipschitzWith K f) (A : Set X) :
    upperBoxDim A ≤ upperBoxDim (f '' A) := by
  rcases eq_zero_or_pos K with rfl | hK
  · have hdiam : ediam A = 0 :=
      le_antisymm (ediam_le fun x _ y _ ↦ by simpa using hf x y) bot_le
    rw [upperBoxDim_eq_zero_of_ediam_eq_zero hdiam]
    exact bot_le
  · rw [upperBoxDim_def, upperBoxDim_def,
      ← iInf_eventually_le_inv_rpow_comp_const_mul (fun ε ↦ (coveringNumber ε A : ℝ≥0∞)) hK]
    exact (tendsto_id (x := 𝓝[>] (0 : ℝ≥0))).iInf_eventually_le_inv_rpow_le_of_le_mul
      (C := 1) ENNReal.one_ne_top
      (Eventually.of_forall fun ε ↦ by
        simpa using ENat.toENNReal_le.2 (hf.coveringNumber_le_image ε A))

/-- An antilipschitz map does not decrease the lower box-counting dimension of any set. -/
theorem _root_.AntilipschitzWith.le_lowerBoxDim_image {Y : Type*} [PseudoEMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : AntilipschitzWith K f) (A : Set X) :
    lowerBoxDim A ≤ lowerBoxDim (f '' A) := by
  rcases eq_zero_or_pos K with rfl | hK
  · have hdiam : ediam A = 0 :=
      le_antisymm (ediam_le fun x _ y _ ↦ by simpa using hf x y) bot_le
    rw [lowerBoxDim_eq_zero_of_ediam_eq_zero hdiam]
    exact bot_le
  · rw [lowerBoxDim_def, lowerBoxDim_def,
      ← iInf_frequently_le_inv_rpow_comp_const_mul (fun ε ↦ (coveringNumber ε A : ℝ≥0∞)) hK]
    exact (tendsto_id (x := 𝓝[>] (0 : ℝ≥0))).iInf_frequently_le_inv_rpow_le_of_le_mul
      (C := 1) ENNReal.one_ne_top
      (Eventually.of_forall fun ε ↦ by
        simpa using ENat.toENNReal_le.2 (hf.coveringNumber_le_image ε A))

/-- For an antilipschitz map `f`, the upper box-counting dimension of `f ⁻¹' B` is at most that
of `B`. -/
theorem _root_.AntilipschitzWith.upperBoxDim_preimage_le {Y : Type*} [PseudoEMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : AntilipschitzWith K f) (B : Set Y) :
    upperBoxDim (f ⁻¹' B) ≤ upperBoxDim B :=
  (hf.le_upperBoxDim_image (f ⁻¹' B)).trans (upperBoxDim_mono (image_preimage_subset f B))

/-- For an antilipschitz map `f`, the lower box-counting dimension of `f ⁻¹' B` is at most that
of `B`. -/
theorem _root_.AntilipschitzWith.lowerBoxDim_preimage_le {Y : Type*} [PseudoEMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : AntilipschitzWith K f) (B : Set Y) :
    lowerBoxDim (f ⁻¹' B) ≤ lowerBoxDim B :=
  (hf.le_lowerBoxDim_image (f ⁻¹' B)).trans (lowerBoxDim_mono (image_preimage_subset f B))

/-- An isometric equivalence preserves the upper box-counting dimension of images. -/
@[simp]
theorem _root_.IsometryEquiv.upperBoxDim_image {Y : Type*} [PseudoEMetricSpace Y] (e : X ≃ᵢ Y)
    (A : Set X) : upperBoxDim (e '' A) = upperBoxDim A :=
  e.isometry.upperBoxDim_image A

/-- An isometric equivalence preserves the lower box-counting dimension of images. -/
@[simp]
theorem _root_.IsometryEquiv.lowerBoxDim_image {Y : Type*} [PseudoEMetricSpace Y] (e : X ≃ᵢ Y)
    (A : Set X) : lowerBoxDim (e '' A) = lowerBoxDim A :=
  e.isometry.lowerBoxDim_image A

/-- An isometric equivalence preserves the upper box-counting dimension of preimages. -/
@[simp]
theorem _root_.IsometryEquiv.upperBoxDim_preimage {Y : Type*} [PseudoEMetricSpace Y] (e : X ≃ᵢ Y)
    (B : Set Y) : upperBoxDim (e ⁻¹' B) = upperBoxDim B := by
  rw [← e.image_symm, e.symm.upperBoxDim_image]

/-- An isometric equivalence preserves the lower box-counting dimension of preimages. -/
@[simp]
theorem _root_.IsometryEquiv.lowerBoxDim_preimage {Y : Type*} [PseudoEMetricSpace Y] (e : X ≃ᵢ Y)
    (B : Set Y) : lowerBoxDim (e ⁻¹' B) = lowerBoxDim B := by
  rw [← e.image_symm, e.symm.lowerBoxDim_image]

/-- The lower box-counting dimension of `A ∪ B` is at least the maximum of the lower dimensions
of `A` and `B`. -/
theorem max_lowerBoxDim_le_lowerBoxDim_union :
    max (lowerBoxDim A) (lowerBoxDim B) ≤ lowerBoxDim (A ∪ B) :=
  max_le (lowerBoxDim_mono Set.subset_union_left) (lowerBoxDim_mono Set.subset_union_right)

/-- Taking a union with a set whose upper box-counting dimension is at most `lowerBoxDim B` does
not change the lower box-counting dimension of `B`. -/
theorem lowerBoxDim_union_eq_of_upperBoxDim_le (h : upperBoxDim A ≤ lowerBoxDim B) :
    lowerBoxDim (A ∪ B) = lowerBoxDim B := by
  refine le_antisymm (ENNReal.le_of_forall_nnreal_gt fun d hd => ?_)
    (lowerBoxDim_mono Set.subset_union_right)
  refine lowerBoxDim_le_of_frequently_le_mul (C := 2) ENNReal.ofNat_ne_top ?_
  refine ((frequently_coveringNumber_le_of_lowerBoxDim_lt hd).and_eventually
    (eventually_coveringNumber_le_of_upperBoxDim_lt (h.trans_lt hd))).mono fun ε ⟨hεB, hεA⟩ => ?_
  calc (coveringNumber ε (A ∪ B) : ℝ≥0∞)
      ≤ (coveringNumber ε A : ℝ≥0∞) + (coveringNumber ε B : ℝ≥0∞) := by
        rw [← ENat.toENNReal_add]
        exact ENat.toENNReal_le.2 (coveringNumber_union_le ε A B)
    _ ≤ 2 * (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by
        rw [two_mul]
        exact add_le_add hεA hεB

/-- Adding a finite set does not change the lower box-counting dimension. -/
theorem _root_.Set.Finite.lowerBoxDim_union (hA : A.Finite) (B : Set X) :
    lowerBoxDim (A ∪ B) = lowerBoxDim B :=
  lowerBoxDim_union_eq_of_upperBoxDim_le (by simp [hA.upperBoxDim_eq_zero])

/-- Inserting a point does not change the lower box-counting dimension. -/
@[simp]
theorem lowerBoxDim_insert (x : X) (A : Set X) : lowerBoxDim (insert x A) = lowerBoxDim A := by
  rw [← singleton_union, (finite_singleton x).lowerBoxDim_union]

/-- The first-moment bound of `ae_upperBoxDim_le_of_lintegral_le_mul` at an exponent `q > d`, for
which the normalized counts `ε ^ q * N m` have summable means. -/
private theorem ae_upperBoxDim_le_of_lintegral_le_mul_of_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω}
    {A : Ω → Set X} {c r : ℝ≥0} (hc : 0 < c) (hr₀ : 0 < r) (hr₁ : r < 1) {N : ℕ → Ω → ℝ≥0∞}
    (hN : ∀ m, AEMeasurable (N m) μ)
    (hAN : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, (coveringNumber (c * r ^ m) (A ω) : ℝ≥0∞) ≤ N m ω)
    {C : ℝ≥0∞} (hC : C ≠ ∞) {d : ℝ≥0}
    (h : ∀ m, ∫⁻ ω, N m ω ∂μ ≤ C * ((c * r ^ m : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)) {q : ℝ≥0}
    (hq : d < q) : ∀ᵐ ω ∂μ, upperBoxDim (A ω) ≤ q := by
  have hε₀ (m : ℕ) : ((c * r ^ m : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (mul_pos hc (pow_pos hr₀ m)).ne'
  set e : ℝ := q - d
  have he : 0 < e := sub_pos.2 (NNReal.coe_lt_coe.2 hq)
  have hmean (m : ℕ) : ∫⁻ ω, ((c * r ^ m : ℝ≥0) : ℝ≥0∞) ^ (q : ℝ) * N m ω ∂μ ≤
      C * (c : ℝ≥0∞) ^ e * ((r : ℝ≥0∞) ^ e) ^ m := by
    rw [lintegral_const_mul'' _ (hN m)]
    calc ((c * r ^ m : ℝ≥0) : ℝ≥0∞) ^ (q : ℝ) * ∫⁻ ω, N m ω ∂μ
        ≤ ((c * r ^ m : ℝ≥0) : ℝ≥0∞) ^ (q : ℝ) *
          (C * ((c * r ^ m : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)) := by gcongr; exact h m
      _ = C * ((c * r ^ m : ℝ≥0) : ℝ≥0∞) ^ e := by
        rw [ENNReal.rpow_sub _ _ (hε₀ m) ENNReal.coe_ne_top, div_eq_mul_inv, ENNReal.inv_rpow]
        ring
      _ = C * (c : ℝ≥0∞) ^ e * ((r : ℝ≥0∞) ^ e) ^ m := by
        rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.mul_rpow_of_nonneg _ _ he.le,
          ENNReal.pow_rpow_comm, mul_assoc]
  have hsum : ∫⁻ ω, ∑' m, ((c * r ^ m : ℝ≥0) : ℝ≥0∞) ^ (q : ℝ) * N m ω ∂μ ≠ ∞ := by
    rw [lintegral_tsum fun m => (hN m).const_mul _]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hmean)
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg he.le ENNReal.coe_ne_top)) ?_
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2
      (tsub_pos_of_lt (ENNReal.rpow_lt_one (ENNReal.coe_lt_one_iff.2 hr₁) he)).ne'
  filter_upwards [hAN, ae_lt_top' (.tsum fun m => (hN m).const_mul _) hsum]
    with ω hω hfin
  refine upperBoxDim_le_of_eventually_geometric_le_mul hc hr₀ hr₁ ENNReal.one_ne_top ?_
  filter_upwards [hω, (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin.ne).eventually_le_const
    one_pos] with m hm hm₁
  rw [ENNReal.inv_rpow, ← div_eq_mul_inv]
  refine hm.trans (ENNReal.le_div_iff_mul_le (.inl ?_) (.inl ?_) |>.2 ?_)
  · exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 (hε₀ m)) ENNReal.coe_ne_top).ne'
  · exact ENNReal.rpow_ne_top_of_nonneg q.coe_nonneg ENNReal.coe_ne_top
  · rwa [mul_comm]

/-- **First-moment bound for the box dimension of a random set.** Let `A ω` be a family of sets, and
let `N m` be a.e.-measurable functions with values in `[0, ∞]` such that, for almost every `ω` and
all but finitely many `m` (depending on `ω`), `N m ω` is at least the covering number of `A ω` at
the radius `ε = c * r ^ m`, where `0 < c` and `0 < r < 1`. If the mean of `N m` is at most
`C * ε ^ (-d)` for all but finitely many `m`, with a finite constant `C`, then almost surely the
upper box-counting dimension of `A ω` is at most `d`. The covering numbers themselves need not be
measurable in `ω`. -/
theorem ae_upperBoxDim_le_of_lintegral_le_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {A : Ω → Set X} {c r : ℝ≥0} (hc : 0 < c) (hr₀ : 0 < r) (hr₁ : r < 1) {N : ℕ → Ω → ℝ≥0∞}
    (hN : ∀ m, AEMeasurable (N m) μ)
    (hAN : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, (coveringNumber (c * r ^ m) (A ω) : ℝ≥0∞) ≤ N m ω)
    {C : ℝ≥0∞} (hC : C ≠ ∞) {d : ℝ≥0}
    (h : ∀ᶠ m in atTop, ∫⁻ ω, N m ω ∂μ ≤ C * ((c * r ^ m : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)) :
    ∀ᵐ ω ∂μ, upperBoxDim (A ω) ≤ d := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  -- Starting the sequence of radii at `c * r ^ M` makes the bound on the means hold throughout.
  have hr (m : ℕ) : c * r ^ M * r ^ m = c * r ^ (m + M) := by ring
  have hall := ae_all_iff.2 fun k : ℕ => ae_upperBoxDim_le_of_lintegral_le_mul_of_lt
    (N := fun m => N (m + M)) (mul_pos hc (pow_pos hr₀ M)) hr₀ hr₁ (fun m => hN (m + M))
    (hAN.mono fun ω hω => by simpa only [hr] using (tendsto_add_atTop_nat M).eventually hω) hC
    (fun m => by simpa only [hr] using hM (m + M) (Nat.le_add_left M m)) (q := d + 1 / (k + 1))
    (lt_add_of_pos_right d (by positivity))
  filter_upwards [hall] with ω hω
  have hlim : Tendsto (fun k : ℕ => d + 1 / ((k : ℝ≥0) + 1)) atTop (𝓝 d) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  exact ge_of_tendsto' (ENNReal.tendsto_coe.2 hlim) hω

end PseudoEMetricSpace

section EMetricSpace

variable {X : Type*} [EMetricSpace X]

/-- The covers behind the box-counting dimensions control the Hausdorff measure: if
`N(ε, A) ≤ ε ^ (-d)` for arbitrarily small `ε > 0`, then `μH[t] A = 0` for every `t > d`. -/
theorem hausdorffMeasure_eq_zero_of_frequently_coveringNumber_le [MeasurableSpace X]
    [BorelSpace X] {A : Set X} {d : ℝ≥0} {t : ℝ}
    (h : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, (coveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ))
    (hdt : (d : ℝ) < t) : μH[t] A = 0 := by
  have ht : 0 < t := d.coe_nonneg.trans_lt hdt
  -- `l`: the radii `ε → 0⁺` at which the covering number is bounded by `ε ^ (-d)`.
  set l := 𝓝[>] (0 : ℝ≥0) ⊓ 𝓟 {ε | (coveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)}
  have : l.NeBot := frequently_iff_neBot.1 h
  have hpos : ∀ᶠ ε in l, 0 < ε := mem_inf_of_left self_mem_nhdsWithin
  have hgood : ∀ᶠ ε in l, 0 < ε ∧ (coveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) :=
    hpos.and (mem_inf_of_right (mem_principal_self _))
  have hcoe : Tendsto (fun ε : ℝ≥0 => (ε : ℝ≥0∞)) l (𝓝 0) :=
    (ENNReal.continuous_coe.tendsto' 0 0 ENNReal.coe_zero).mono_left
      (inf_le_left.trans nhdsWithin_le_nhds)
  have : ∀ ε : ℝ≥0, Countable (minimalCover ε A) := fun _ =>
    finite_minimalCover.countable.to_subtype
  -- The bounds `2 ^ t ε ^ (t - d)` on the sums over the covers tend to `0`.
  have hlim : Tendsto (fun ε : ℝ≥0 => 2 ^ t * (ε : ℝ≥0∞) ^ (t - d)) l (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_rpow_const (y := t - d)).tendsto 0 |>.comp hcoe)
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg ht.le ENNReal.ofNat_ne_top)) (a := 2 ^ t)
    rwa [ENNReal.zero_rpow_of_pos (sub_pos.2 hdt), mul_zero] at h
  refine le_antisymm ?_ bot_le
  calc μH[t] A
      ≤ liminf (fun ε : ℝ≥0 => ∑' i : minimalCover ε A, ediam (closedEBall (i : X) ε) ^ t) l :=
        Measure.hausdorffMeasure_le_liminf_tsum t A (fun ε : ℝ≥0 => 2 * (ε : ℝ≥0∞))
          (by simpa using ENNReal.Tendsto.const_mul hcoe (Or.inr ENNReal.ofNat_ne_top) (a := 2))
          (fun ε (i : minimalCover ε A) => closedEBall (i : X) ε)
          (Eventually.of_forall fun _ _ => ediam_closedEBall_le)
          (hgood.mono fun ε hε => by
            simpa only [iUnion_coe_set] using isCover_iff_subset_iUnion_closedEBall.1
              (isCover_minimalCover (coveringNumber_ne_top_of_le_mul_inv_rpow (C := 1) hε.1
                (by simpa using hε.2))))
    _ ≤ liminf (fun ε : ℝ≥0 => 2 ^ t * (ε : ℝ≥0∞) ^ (t - d)) l :=
        liminf_le_liminf (hgood.mono fun _ hε => by
          simpa using tsum_minimalCover_rpow_le (C := 1) ht.le hε.1 (by simpa using hε.2)
            fun _ => ediam_closedEBall_le)
    _ = 0 := hlim.liminf_eq

/-- **The Hausdorff dimension is at most the lower box-counting dimension**, in every extended
metric space (Bishop and Peres, inequality (1.2.3)). -/
theorem dimH_le_lowerBoxDim (A : Set X) : dimH A ≤ lowerBoxDim A := by
  borelize X
  refine dimH_le fun t ht => le_of_not_gt fun hlt => ?_
  obtain ⟨d, hAd, hdt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  have h0 := hausdorffMeasure_eq_zero_of_frequently_coveringNumber_le
    (frequently_coveringNumber_le_of_lowerBoxDim_lt hAd)
    (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hdt))
  rw [h0] at ht
  exact ENNReal.zero_ne_top ht

/-- The Hausdorff dimension is at most the upper box-counting dimension. -/
theorem dimH_le_upperBoxDim (A : Set X) : dimH A ≤ upperBoxDim A :=
  (dimH_le_lowerBoxDim A).trans lowerBoxDim_le_upperBoxDim

end EMetricSpace

end TauCeti
