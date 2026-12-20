/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs
public import TauCeti.RingTheory.Valuation.Discrete.AddVal
public import TauCeti.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic
public import TauCeti.RingTheory.Valuation.Continuous.Basic
public import TauCeti.RingTheory.Valuation.NormNormalization

import TauCeti.FieldTheory.Minpoly.Lifts
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.RingTheory.Valuation.Discrete.HasExtension
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The spectral valuation and additive spectral valuation of an algebraic extension

Let `K` be a complete nontrivially normed field with an ultrametric norm and `L` an algebraic
field extension of `K`. Mathlib's spectral norm `spectralNorm K L` is then the unique
power-multiplicative `K`-algebra norm on `L` extending the norm of `K` (`spectralNorm_unique`),
and it is multiplicative and nonarchimedean. So it is a rank-one valuation on `L`, the
*spectral valuation* `TauCeti.spectralValuation K L`: Mathlib's `NormedField.valuation` for the
normed field structure `spectralNorm.normedField K L`.

More generally, over any complete ultrametric normed field `K` (including trivially normed fields)
and any base `b > 1`, `TauCeti.spectralAddValuation K L b hb` is the canonical real additive
valuation `-Real.logb b (spectralNorm K L x)` on `L` sending `0` to `⊤`. It recovers the spectral
norm through `spectralNorm K L x = b ^ (-v x)` for `x ≠ 0`, restricts on `K` to
`AddValuation.ofNorm b hb` (and hence to any real additive valuation recovering the norm of `K` at
base `b`), is invariant under `K`-algebra homomorphisms and towers, and agrees with
`AddValuation.ofNorm b hb` whenever `L` already carries a normed `K`-algebra structure.

The spectral normed field structure is not installed as an instance, because `L` often carries a
topology of its own. The typical case is a residue field `A ⧸ 𝔪` of a topological `K`-algebra,
with the quotient topology. When `L` is finite over `K` and that topology makes it a Hausdorff
topological `K`-vector space, the spectral valuation is continuous for it
(`TauCeti.isContinuous_spectralValuation`). This is how a maximal ideal with finite residue field
gives a point of an adic spectrum.

Up to equivalence the spectral valuation is the only valuation on `L` extending the norm of `K`
(`Valuation.isEquiv_spectralValuation_iff`). An element of spectral norm at most one is integral
over the closed unit ball of `K`, so every such valuation is at most one on it. An element of
spectral norm below one has a power dominated by a scalar of norm below one, so its value is below
one. This makes the point of an adic spectrum attached to a maximal ideal the only one with that
support.

## Main definitions

* `TauCeti.spectralValuation`: the spectral norm of an algebraic extension, as a valuation with
  values in `ℝ≥0`.
* `TauCeti.spectralAddValuation`: the real additive valuation `-Real.logb b (spectralNorm K L x)`
  on an algebraic extension `L` of a complete ultrametric field `K`, with values in `WithTop ℝ`.

## Main results

* `TauCeti.coe_spectralValuation`: the spectral valuation is the spectral norm.
* `TauCeti.spectralValuation_algebraMap`, `TauCeti.comap_spectralValuation`, and
  `TauCeti.hasExtension_spectralValuation`: it extends the norm of `K`.
* `TauCeti.isIntegral_of_spectralNorm_le_one` and
  `TauCeti.spectralValuation_valuationSubring_isIntegralClosure`: integral elements are
  precisely the closed unit ball.
* `TauCeti.spectralValuation_valuationSubring_moduleFinite`: the integral closure in a finite
  separable extension of a discretely normed field is a finite module.
* `TauCeti.spectralNorm_eq_rpow_ord_div_ord` and
  `TauCeti.spectralValuation_ord_natCast_eq_padicValNat_mul`: spectral norms and the normalized
  discrete order of elements and natural numbers.
* `Valuation.isEquiv_spectralValuation_iff`: a valuation on `L` is equivalent to the spectral
  valuation exactly when it compares elements of `K` by their norms.
* `TauCeti.isContinuous_spectralValuation`: on a finite extension it is continuous for every
  Hausdorff topological `K`-vector space structure.
* `TauCeti.isRankOneDiscrete_spectralValuation`: on a finite extension of a discretely normed
  ultrametric field, the spectral valuation is rank-one discrete.
* `TauCeti.spectralAddValuation_eq_coe_iff`,
  `TauCeti.spectralNorm_eq_rpow_neg_spectralAddValuation`, and
  `AddValuation.eq_spectralAddValuation_of_spectralNorm_eq_rpow`: spectral norm recovery and
  uniqueness at a fixed base `b > 1`.
* `TauCeti.spectralAddValuation_algebraMap`, `AddValuation.spectralAddValuation_algebraMap_eq`,
  `AlgHom.spectralAddValuation_map`, and `TauCeti.spectralAddValuation_eq_ofNorm`: compatibility
  with scalars, `K`-algebra maps, towers, and normed `K`-algebra extensions.
-/

public section

noncomputable section

open scoped NNReal

namespace TauCeti

section Integral

variable {K L : Type*} [NormedField K] [IsUltrametricDist K] [Field L] [Algebra K L]

private theorem mem_normedField_valuationSubring_iff_norm_le_one (c : K) :
    c ∈ (NormedField.valuation (K := K)).valuationSubring ↔ ‖c‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe,
    coe_nnNorm, NNReal.coe_one]

/-- An algebraic element of spectral norm at most one is integral over the valuation subring
of the base. -/
theorem isIntegral_of_spectralNorm_le_one {a : L} (haInt : IsIntegral K a)
    (ha : spectralNorm K L a ≤ 1) :
    IsIntegral (NormedField.valuation (K := K)).valuationSubring a := by
  rw [spectralNorm] at ha
  have hcoeff := (spectralValue_le_one_iff (minpoly.monic haInt)).mp ha
  apply haInt.of_minpoly_mem_lifts
  exact (Polynomial.lifts_iff_coeff_lifts _).mpr fun n ↦
    ⟨⟨_, (mem_normedField_valuationSubring_iff_norm_le_one _).mpr (hcoeff n)⟩, rfl⟩

end Integral

variable (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Field L] [Algebra K L]

section IsAlgebraic

variable [Algebra.IsAlgebraic K L]

/-- **The spectral valuation** of an algebraic extension `L` of a complete ultrametric field `K`:
the spectral norm `spectralNorm K L`, which is multiplicative and nonarchimedean, as a valuation
with values in `ℝ≥0`. -/
def spectralValuation : Valuation L ℝ≥0 :=
  letI := spectralNorm.normedField K L
  haveI : IsUltrametricDist L :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  NormedField.valuation

variable {K L}

/-- The norm valuation for the spectral normed field structure is the spectral valuation. -/
theorem valuation_spectralNorm_normedField :
    letI : NormedField L := spectralNorm.normedField K L
    letI : IsUltrametricDist L :=
      IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
    NormedField.valuation (K := L) = spectralValuation K L :=
  (rfl)

/-- The spectral valuation is the spectral norm. -/
@[simp]
theorem coe_spectralValuation (x : L) : (spectralValuation K L x : ℝ) = spectralNorm K L x :=
  (rfl)

/-- The spectral valuation extends the norm of `K`. -/
@[simp]
theorem spectralValuation_algebraMap (c : K) :
    spectralValuation K L (algebraMap K L c) = ‖c‖₊ :=
  NNReal.eq <| by rw [coe_spectralValuation, spectralNorm_extends, coe_nnNorm]

/-- The spectral valuation pulled back to `K` is the norm valuation of `K`. -/
@[simp]
theorem comap_spectralValuation :
    (spectralValuation K L).comap (algebraMap K L) = NormedField.valuation :=
  Valuation.ext fun c ↦ by simp [NormedField.valuation_apply]

/-- An element of spectral norm at most one has value at most one for every valuation that is at
most one on the image of the closed unit ball of `K`. -/
private theorem le_one_of_spectralValuation_le_one {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] {w : Valuation L Γ₀}
    (hw : ∀ c : K, ‖c‖ ≤ 1 → w (algebraMap K L c) ≤ 1) {a : L}
    (ha : spectralValuation K L a ≤ 1) : w a ≤ 1 := by
  have ha' : spectralNorm K L a ≤ 1 := by
    rwa [← coe_spectralValuation, ← NNReal.coe_one, NNReal.coe_le_coe]
  have hi := isIntegral_of_spectralNorm_le_one (Algebra.IsIntegral.isIntegral a) ha'
  have hc : (NormedField.valuation (K := K)).valuationSubring ≤
      w.valuationSubring.comap (algebraMap K L) := by
    intro c hc
    exact hw c ((mem_normedField_valuationSubring_iff_norm_le_one c).mp hc)
  exact ((NormedField.valuation (K := K)).valuationSubring.isIntegral_iff_forall_comap_le.mp hi)
    w.valuationSubring hc

/-- **Uniqueness of the extension of the norm.** A valuation on an algebraic extension `L` of a
complete ultrametric field `K` is equivalent to the spectral valuation exactly when it compares
elements of `K` by their norms. In particular every such valuation has rank at most one. -/
theorem _root_.Valuation.isEquiv_spectralValuation_iff {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation L Γ₀) :
    w.IsEquiv (spectralValuation K L) ↔
      ∀ c d : K, w (algebraMap K L c) ≤ w (algebraMap K L d) ↔ ‖c‖ ≤ ‖d‖ := by
  refine ⟨fun h c d ↦ ?_, fun hK ↦ ?_⟩
  · rw [h, spectralValuation_algebraMap, spectralValuation_algebraMap, ← NNReal.coe_le_coe,
      coe_nnNorm, coe_nnNorm]
  have hle (c : K) (hc : ‖c‖ ≤ 1) : w (algebraMap K L c) ≤ 1 := by
    simpa using (hK c 1).mpr (by simpa using hc)
  -- an element of spectral norm below one has value below one: compare a power of it with a
  -- scalar of norm strictly between zero and one
  have hlt {a : L} (ha : spectralValuation K L a < 1) : w a < 1 := by
    obtain ⟨c, hc₀, hc₁⟩ := NormedField.exists_norm_lt_one K
    have hwc : w (algebraMap K L c) < 1 := lt_of_not_ge fun h ↦
      hc₁.not_ge (by simpa using (hK 1 c).mp (by simpa using h))
    have hwc₀ : w (algebraMap K L c) ≠ 0 := by simpa using norm_pos_iff.mp hc₀
    obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (nnNorm_pos.mpr (norm_pos_iff.mp hc₀)) ha
    have hdiv : w (a ^ n / algebraMap K L c) ≤ 1 := le_one_of_spectralValuation_le_one hle <| by
      rw [map_div₀, map_pow, spectralValuation_algebraMap]
      exact div_le_one_of_le₀ hn.le zero_le
    rw [map_div₀, map_pow, div_le_one₀ (pos_iff_ne_zero.mpr hwc₀)] at hdiv
    by_contra! h1
    exact (one_le_pow₀ h1).trans hdiv |>.not_gt hwc
  refine Valuation.isEquiv_of_val_le_one fun a ↦ ⟨fun ha ↦ ?_,
    le_one_of_spectralValuation_le_one hle⟩
  by_contra! h
  have ha₀ : a ≠ 0 := by rintro rfl; simp at h
  have := hlt (a := a⁻¹) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h)
  rw [map_inv₀, inv_lt_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr ha₀))] at this
  exact this.not_ge ha

end IsAlgebraic

/-- **The spectral valuation is continuous** on a finite extension `L` of `K`, for every topology
making `L` a Hausdorff topological `K`-vector space. The spectral norm is a `K`-seminorm on `L`,
and every seminorm on a finite-dimensional Hausdorff topological vector space is continuous. -/
theorem isContinuous_spectralValuation [FiniteDimensional K L] [TopologicalSpace L]
    [IsTopologicalAddGroup L] [ContinuousSMul K L] [T2Space L] :
    (spectralValuation K L).IsContinuous := by
  have hcont : Continuous (spectralNorm K L) :=
    (spectralAlgNorm K L).toSeminorm.continuous_of_finiteDimensional
  refine Valuation.isContinuous_of_forall_isOpen_lt fun γ ↦ ?_
  simpa [← NNReal.coe_lt_coe] using isOpen_lt hcont continuous_const

section Extension

variable {K L}

/-- The spectral valuation on an algebraic extension `L / K` extends `NormedField.valuation` on
`K`. -/
instance hasExtension_spectralValuation [Algebra.IsAlgebraic K L] :
    (NormedField.valuation (K := K)).HasExtension (spectralValuation K L) where
  val_isEquiv_comap := by
    rw [comap_spectralValuation]
    exact Valuation.IsEquiv.refl

/-- **Discreteness of the spectral valuation.** For a finite extension `L` of a complete discretely
normed ultrametric field `K`, `TauCeti.spectralValuation K L` is rank-one discrete. -/
instance isRankOneDiscrete_spectralValuation [FiniteDimensional K L]
    [(NormedField.valuation (K := K)).IsRankOneDiscrete] :
    (spectralValuation K L).IsRankOneDiscrete :=
  .of_finite (NormedField.valuation (K := K)) (spectralValuation K L)

variable (K L)

local notation "v" => (NormedField.valuation (K := K))
local notation "w" => spectralValuation K L

section IsAlgebraic

variable [Algebra.IsAlgebraic K L]

/-- The valuation subring of the spectral valuation consists of the elements integral
over the valuation subring of the complete base. -/
theorem spectralValuation_valuationSubring_isIntegralClosure :
    IsIntegralClosure (w).valuationSubring (v).valuationSubring L := by
  refine ⟨Subtype.val_injective, fun {x} ↦ ?_⟩
  have hc : (w).valuationSubring.comap (algebraMap K L) = (v).valuationSubring := by
    rw [← Valuation.valuationSubring_comap, comap_spectralValuation]
  constructor
  · intro hx
    have hm : x ∈ (w).valuationSubring :=
      ((v).valuationSubring.isIntegral_iff_forall_comap_le.mp hx) (w).valuationSubring hc.ge
    exact ⟨⟨x, hm⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    apply isIntegral_of_spectralNorm_le_one (Algebra.IsIntegral.isIntegral _)
    have ha := a.property
    rw [Valuation.mem_valuationSubring_iff] at ha
    rwa [← coe_spectralValuation, ← NNReal.coe_one, NNReal.coe_le_coe]

end IsAlgebraic

/-- In a finite separable extension of a complete discretely normed ultrametric field,
the spectral valuation subring is finite over the base valuation subring. -/
instance spectralValuation_valuationSubring_moduleFinite
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [(NormedField.valuation (K := K)).IsRankOneDiscrete] :
    Module.Finite (v).valuationSubring (w).valuationSubring := by
  have := spectralValuation_valuationSubring_isIntegralClosure K L
  exact IsIntegralClosure.finite (v).valuationSubring K L (w).valuationSubring

section DiscreteOrder

variable [Algebra.IsAlgebraic K L] [(spectralValuation K L).IsRankOneDiscrete]

/-- A nonzero element of spectral norm less than one has positive discrete order. -/
theorem ord_discreteNormalization_pos_of_spectralNorm_lt_one {b : L}
    (hb : b ≠ 0) (hb1 : spectralNorm K L b < 1) :
    0 < Valuation.ord (w).discreteNormalization b := by
  have hbv : w b < 1 := by
    rwa [← NNReal.coe_lt_coe, coe_spectralValuation, NNReal.coe_one]
  rw [← Valuation.ord_one (w).discreteNormalization]
  exact (Valuation.ord_lt_ord_iff_valuation_gt (w).discreteNormalization (by simp)
    ((w).discreteNormalization.ne_zero_iff.mpr hb)).mpr
    (by rw [map_one]; exact (w).discreteNormalization_lt_one_iff.mpr hbv)

/-- The spectral norm of a nonzero element can be recovered from its discrete order relative
to any element of norm strictly between zero and one. -/
theorem spectralNorm_eq_rpow_ord_div_ord {b x : L}
    (hb : b ≠ 0) (hb1 : spectralNorm K L b < 1) (hx : x ≠ 0) :
    spectralNorm K L x = spectralNorm K L b ^
      ((Valuation.ord (w).discreteNormalization x : ℝ) /
        (Valuation.ord (w).discreteNormalization b : ℝ)) := by
  let r : ℝ := ((Valuation.IsRankOneDiscrete.generator w : ℝ≥0) : ℝ)
  have hn (a : L) (ha : a ≠ 0) :
      spectralNorm K L a = r ^ (Valuation.ord (w).discreteNormalization a : ℝ) := by
    have hv := ((w).ord_discreteNormalization_eq_iff ((w).ne_zero_iff.mpr ha)).mp rfl
    rw [Real.rpow_intCast, ← coe_spectralValuation]
    have hvR := congrArg (fun y : ℝ≥0 ↦ (y : ℝ)) hv
    simpa only [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow, r] using hvR
  have hr : 0 ≤ r := NNReal.coe_nonneg _
  have hpos := ord_discreteNormalization_pos_of_spectralNorm_lt_one K L hb hb1
  rw [hn x hx, hn b hb, ← Real.rpow_mul hr]
  congr 1
  field_simp [Int.cast_ne_zero.mpr hpos.ne']

/-- The order of a nonzero natural number in the spectral valuation is the order of p
times its p-adic divisibility exponent. -/
theorem spectralValuation_ord_natCast_eq_padicValNat_mul (p : ℕ) [Fact p.Prime]
    (hpK : ‖(p : K)‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    Valuation.ord (w).discreteNormalization (algebraMap K L (n : K)) =
      (padicValNat p n : ℤ) *
        Valuation.ord (w).discreteNormalization (algebraMap K L (p : K)) := by
  have he : w (algebraMap K L (n : K)) =
      w (algebraMap K L ((p : K) ^ padicValNat p n)) := by
    apply NNReal.eq
    rw [coe_spectralValuation, coe_spectralValuation, spectralNorm_extends, spectralNorm_extends,
      norm_pow, norm_natCast_eq_pow_multiplicity (Fact.out : p.Prime) hpK hn, Nat.padicValNat_def]
  rw [map_pow] at he
  have hw := (w).isEquiv_discreteNormalization.eq_iff.mpr he
  have ho : Valuation.ord (w).discreteNormalization (algebraMap K L (n : K)) =
      Valuation.ord (w).discreteNormalization ((algebraMap K L (p : K)) ^ padicValNat p n) := by
    rw [Valuation.ord_def, Valuation.ord_def, hw]
  rwa [Valuation.ord_pow] at ho

end DiscreteOrder

end Extension

end TauCeti

namespace TauCeti

section SpectralAddValuation

variable {K L : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

variable (K L) in
/-- **The additive spectral valuation** on an algebraic extension `L` of a complete ultrametric
field `K` at base `b > 1`: it sends `0` to `⊤` and a nonzero `x` to
`-Real.logb b (spectralNorm K L x) = -Real.log (spectralNorm K L x) / Real.log b`. -/
def spectralAddValuation (b : ℝ) (hb : 1 < b) : AddValuation L (WithTop ℝ) :=
  letI := spectralNormedField K L
  haveI := isUltrametricDist_spectralNormedField K L
  AddValuation.ofNorm b hb

/-- Explicit `if`-expression for `TauCeti.spectralAddValuation`. -/
theorem spectralAddValuation_apply {b : ℝ} (hb : 1 < b) (x : L) [Decidable (x = 0)] :
    spectralAddValuation K L b hb x =
      if x = 0 then ⊤ else ((-Real.logb b (spectralNorm K L x) : ℝ) : WithTop ℝ) := by
  let := spectralNormedField K L
  have := isUltrametricDist_spectralNormedField K L
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simp [hx, spectralAddValuation, AddValuation.ofNorm_of_ne_zero hb hx, norm_spectralNormedField]

/-- On a nonzero element, `TauCeti.spectralAddValuation` equals
`-Real.logb b (spectralNorm K L x)`. -/
theorem spectralAddValuation_of_ne_zero {b : ℝ} (hb : 1 < b) {x : L} (hx : x ≠ 0) :
    spectralAddValuation K L b hb x = ((-Real.logb b (spectralNorm K L x) : ℝ) : WithTop ℝ) :=
  let := spectralNormedField K L
  have := isUltrametricDist_spectralNormedField K L
  AddValuation.ofNorm_of_ne_zero hb hx

/-- `WithTop.untop₀` of `TauCeti.spectralAddValuation` is `-Real.logb b (spectralNorm K L x)` for
every `x`, including `0`. -/
@[simp]
theorem untop₀_spectralAddValuation {b : ℝ} (hb : 1 < b) (x : L) :
    (spectralAddValuation K L b hb x).untop₀ = -Real.logb b (spectralNorm K L x) :=
  let := spectralNormedField K L
  have := isUltrametricDist_spectralNormedField K L
  AddValuation.untop₀_ofNorm hb x

/-- **Spectral norm recovery**: `spectralAddValuation K L b hb x = t` if and only if
`spectralNorm K L x = b ^ (-t)`. -/
theorem spectralAddValuation_eq_coe_iff {b : ℝ} (hb : 1 < b) {x : L} {t : ℝ} :
    spectralAddValuation K L b hb x = t ↔ spectralNorm K L x = b ^ (-t) :=
  let := spectralNormedField K L
  have := isUltrametricDist_spectralNormedField K L
  AddValuation.ofNorm_eq_coe_iff hb

/-- Every nonzero element `x` of `L` satisfies
`spectralNorm K L x = b ^ (-(spectralAddValuation K L b hb x).untop₀)`. -/
theorem spectralNorm_eq_rpow_neg_spectralAddValuation {b : ℝ} (hb : 1 < b) {x : L} (hx : x ≠ 0) :
    spectralNorm K L x = b ^ (-(spectralAddValuation K L b hb x).untop₀) :=
  let := spectralNormedField K L
  have := isUltrametricDist_spectralNormedField K L
  AddValuation.norm_eq_rpow_neg_ofNorm_of_ne_zero hb hx

/-- `TauCeti.spectralAddValuation` reverses the order of `spectralNorm K L`. -/
theorem spectralAddValuation_le_spectralAddValuation_iff {b : ℝ} (hb : 1 < b) {x y : L} :
    spectralAddValuation K L b hb x ≤ spectralAddValuation K L b hb y ↔
      spectralNorm K L y ≤ spectralNorm K L x :=
  let := spectralNormedField K L
  have := isUltrametricDist_spectralNormedField K L
  AddValuation.ofNorm_le_ofNorm_iff hb

/-- `spectralAddValuation K L b hb x` is at least `t` if and only if
`spectralNorm K L x ≤ b ^ (-t)`. -/
theorem coe_le_spectralAddValuation_iff {b : ℝ} (hb : 1 < b) {x : L} {t : ℝ} :
    (t : WithTop ℝ) ≤ spectralAddValuation K L b hb x ↔ spectralNorm K L x ≤ b ^ (-t) :=
  let := spectralNormedField K L
  have := isUltrametricDist_spectralNormedField K L
  AddValuation.coe_le_ofNorm_iff hb

/-- `spectralAddValuation K L b hb x` exceeds `t` if and only if
`spectralNorm K L x < b ^ (-t)`. -/
theorem coe_lt_spectralAddValuation_iff {b : ℝ} (hb : 1 < b) {x : L} {t : ℝ} :
    (t : WithTop ℝ) < spectralAddValuation K L b hb x ↔ spectralNorm K L x < b ^ (-t) :=
  let := spectralNormedField K L
  have := isUltrametricDist_spectralNormedField K L
  AddValuation.coe_lt_ofNorm_iff hb

/-- On `K`, `TauCeti.spectralAddValuation` restricts to `AddValuation.ofNorm`. -/
@[simp]
theorem spectralAddValuation_algebraMap {b : ℝ} (hb : 1 < b) (c : K) :
    spectralAddValuation K L b hb (algebraMap K L c) = AddValuation.ofNorm b hb c :=
  let := spectralNormedField K L
  have := isUltrametricDist_spectralNormedField K L
  AddValuation.ofNorm_eq_of_norm_eq hb (spectralNorm_extends c)

/-- Pulling `TauCeti.spectralAddValuation` back to `K` gives `AddValuation.ofNorm`. -/
@[simp]
theorem comap_spectralAddValuation {b : ℝ} (hb : 1 < b) :
    (spectralAddValuation K L b hb).comap (algebraMap K L) = AddValuation.ofNorm b hb :=
  AddValuation.ext fun c ↦ spectralAddValuation_algebraMap hb c

/-- On `K`, `TauCeti.spectralAddValuation` restricts to any real additive valuation `v` recovering
the norm of `K` at base `b`. -/
theorem _root_.AddValuation.spectralAddValuation_algebraMap_eq (v : AddValuation K (WithTop ℝ))
    {b : ℝ} (hb : 1 < b) (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) (c : K) :
    spectralAddValuation K L b hb (algebraMap K L c) = v c := by
  rw [spectralAddValuation_algebraMap, ← v.eq_ofNorm_of_norm_eq_rpow hb hv]

/-- `K`-algebra homomorphisms of algebraic extensions preserve `TauCeti.spectralAddValuation`. -/
theorem _root_.AlgHom.spectralAddValuation_map {E : Type*} [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] (ψ : E →ₐ[K] L) {b : ℝ} (hb : 1 < b) (x : E) :
    spectralAddValuation K L b hb (ψ x) = spectralAddValuation K E b hb x := by
  let := spectralNormedField K L
  have := isUltrametricDist_spectralNormedField K L
  let := spectralNormedField K E
  have := isUltrametricDist_spectralNormedField K E
  exact AddValuation.ofNorm_eq_of_norm_eq hb (ψ.spectralNorm_map x)

/-- `K`-algebra isomorphisms of algebraic extensions preserve `TauCeti.spectralAddValuation`. -/
@[simp]
theorem _root_.AlgEquiv.spectralAddValuation_map {E : Type*} [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] (σ : E ≃ₐ[K] L) {b : ℝ} (hb : 1 < b) (x : E) :
    spectralAddValuation K L b hb (σ x) = spectralAddValuation K E b hb x := by
  simpa only [AlgEquiv.coe_toAlgHom] using (σ : E →ₐ[K] L).spectralAddValuation_map hb x

/-- In a tower `K → E → L` of algebraic extensions, `TauCeti.spectralAddValuation` on `L`
restricts to `TauCeti.spectralAddValuation` on `E`. -/
theorem spectralAddValuation_eq_of_tower {E : Type*} [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] [Algebra E L] [IsScalarTower K E L] {b : ℝ} (hb : 1 < b) (x : E) :
    spectralAddValuation K L b hb (algebraMap E L x) = spectralAddValuation K E b hb x :=
  (IsScalarTower.toAlgHom K E L).spectralAddValuation_map hb x

/-- **Uniqueness**: a real additive valuation on `L` recovering `spectralNorm K L` at base `b > 1`
equals `TauCeti.spectralAddValuation K L b hb`. -/
theorem _root_.AddValuation.eq_spectralAddValuation_of_spectralNorm_eq_rpow
    (w : AddValuation L (WithTop ℝ)) {b : ℝ} (hb : 1 < b)
    (hw : ∀ x ≠ 0, spectralNorm K L x = b ^ (-(w x).untop₀)) :
    w = spectralAddValuation K L b hb :=
  let := spectralNormedField K L
  have := isUltrametricDist_spectralNormedField K L
  w.eq_ofNorm_of_norm_eq_rpow hb hw

/-- Changing the base from `b` to `b'` scales `TauCeti.spectralAddValuation` by
`Real.log b / Real.log b'`. -/
theorem spectralAddValuation_eq_map_spectralAddValuation {b b' : ℝ} (hb : 1 < b) (hb' : 1 < b')
    (x : L) :
    spectralAddValuation K L b' hb' x =
      WithTop.map (fun t ↦ (Real.log b / Real.log b') * t) (spectralAddValuation K L b hb x) :=
  let := spectralNormedField K L
  have := isUltrametricDist_spectralNormedField K L
  AddValuation.ofNorm_eq_map_ofNorm hb hb' x

end SpectralAddValuation

/-- When `L` already carries a normed `K`-algebra structure, `TauCeti.spectralAddValuation` agrees
with `AddValuation.ofNorm` on `L`. -/
theorem spectralAddValuation_eq_ofNorm {K L : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
    [Algebra.IsAlgebraic K L] {b : ℝ} (hb : 1 < b) :
    spectralAddValuation K L b hb = AddValuation.ofNorm b hb :=
  AddValuation.eq_ofNorm_of_norm_eq_rpow _ hb fun x hx ↦
    (norm_eq_spectralNorm K (Algebra.IsAlgebraic.isAlgebraic x)).trans
      (spectralNorm_eq_rpow_neg_spectralAddValuation hb hx)

end TauCeti
