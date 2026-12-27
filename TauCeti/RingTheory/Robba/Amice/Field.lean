/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
public import TauCeti.Analysis.Normed.Ring.WithAbs
public import TauCeti.RingTheory.Robba.Amice.Basic
public import TauCeti.Topology.Algebra.Valued.DiscreteValuationRing
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.RingTheory.Robba.OpenDisc

/-!
# The Amice ring over a discretely valued field is a field

Let `K` be a complete nonarchimedean field. The Amice ring `E` over `K`
(`TauCeti.AmiceRing K`) consists of the Laurent series `f = ∑_{n ∈ ℤ} aₙ tⁿ` with bounded
coefficients tending to zero as `n → -∞`, and carries the Gauss norm `|f| = sup_n ‖aₙ‖`
(`TauCeti.laurentGaussNorm 1`). This file shows that when the valuation ring of `K` is a
discrete valuation ring, `E` is a field, its Gauss norm is multiplicative, and its integral
subring `O_E`, the series with all coefficients in the closed unit ball, is a valuation ring of
`E`. The Amice field is the coefficient field of Frobenius and differential modules on the
boundary of the open unit disc; it contains the bounded Robba ring
(`TauCeti.RobbaRing.boundedToAmice`).

Discreteness enters through the coefficients of largest norm. When `K` is discretely valued, a
nonzero `f ∈ E` has a coefficient of norm `|f|`, and since `aₙ → 0` at `-∞` there is a first
such index `N`; every earlier coefficient has norm at most `‖ϖ‖ |f|` for a uniformizer `ϖ`.

* Multiplicativity: in the product `fg` the coefficient of `t^(N + L)`, for the first indices `N`
  of `f` and `L` of `g`, is `a_N b_L` plus a convergent sum of terms of norm at most
  `‖ϖ‖ ‖a_N‖ ‖b_L‖`, so it has norm `|f| |g|`.
* Inverses: `g = a_N⁻¹ t⁻ᴺ f` has `g₀ = 1`, all coefficients in the unit ball and those of
  negative degree in `ϖ 𝒪[K]`. Its part `g⁺` of nonnegative degree is a power series over `𝒪[K]`
  with constant coefficient `1`, hence a unit with integral inverse `v`, and
  `g = g⁺ (1 + v g⁻)` with `|v g⁻| ≤ ‖ϖ‖ < 1`, so `g` is a unit by the geometric series
  (`TauCeti.AmiceRing.isUnit_one_sub`).

## Main results

* `TauCeti.AmiceRing.laurentGaussNorm_mul`: over a discretely valued field the Gauss norm is
  multiplicative.
* `TauCeti.AmiceRing.isField` and the instance `TauCeti.AmiceRing.instField`: over a complete
  discretely valued field the Amice ring is a field. The instance keeps the coefficientwise
  actions of `ℚ≥0` and `ℚ`.
* `TauCeti.AmiceRing.gaussAbsoluteValue`: the Gauss norm as an absolute value on the Amice ring.
* `TauCeti.AmiceField K`: the Amice field with the Gauss norm, an ultrametric normed field.
* `TauCeti.AmiceRing.laurentGaussNorm_inv`: the Gauss norm of an inverse is the inverse of the
  Gauss norm.
* `TauCeti.AmiceRing.valuationSubring`: the integral subring `O_E` is a valuation ring of the
  Amice field; its elements are those of Gauss norm at most `1`
  (`TauCeti.AmiceRing.mem_valuationSubring_iff_laurentGaussNorm_le_one`).

## References

* K. S. Kedlaya, *Local monodromy of p-adic differential equations: an overview*, Int. J. Number
  Theory 1 (2005), Definition 3.5.1.
* K. S. Kedlaya, *A p-adic local monodromy theorem*, Ann. of Math. 160 (2004), §2.3.
-/

public section

open Filter Topology
open scoped PowerSeries LaurentSeries NormedField Valued

namespace TauCeti

namespace AmiceRing

open IsConvolutionRing

/-! ### The Amice field -/

section IntegralPowerSeries

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- The coefficients of a power series over `𝒪[K]` have norm at most `1`. -/
private theorem norm_coeff_map_subtype_le_one (P : 𝒪[K]⟦X⟧) (k : ℕ) :
    ‖PowerSeries.coeff k (PowerSeries.map 𝒪[K].subtype P)‖ ≤ 1 := by
  simpa using Valued.integer.mem_iff.1 (PowerSeries.coeff k P).property

/-- A power series over `𝒪[K]` as an element of the Amice ring over `K`, through its coefficient
family as a formal Laurent series. -/
private noncomputable def ofIntegralPowerSeries (P : 𝒪[K]⟦X⟧) : AmiceRing K :=
  ⟨_, coeff_coe_mem_amiceCoeff (norm_coeff_map_subtype_le_one P)⟩

@[simp]
private theorem coe_ofIntegralPowerSeries (P : 𝒪[K]⟦X⟧) :
    (ofIntegralPowerSeries P : ℤ → K) = (PowerSeries.map 𝒪[K].subtype P : K⸨X⸩).coeff :=
  (rfl)

variable [CompleteSpace K]

/-- The embedding of power series over `𝒪[K]` into the Amice ring is multiplicative. -/
private theorem ofIntegralPowerSeries_mul (P Q : 𝒪[K]⟦X⟧) :
    ofIntegralPowerSeries (P * Q) = ofIntegralPowerSeries P * ofIntegralPowerSeries Q := by
  ext n
  rw [coe_mul, coe_ofIntegralPowerSeries, coe_ofIntegralPowerSeries, coe_ofIntegralPowerSeries,
    map_mul, coeff_coe_mul_eq_addRingConvolution]

/-- A power series `P` over `𝒪[K]` with constant coefficient `1` gives a unit `g⁺` of the Amice ring
with an inverse `v` whose Gauss norm is at most `1`. -/
private theorem exists_mul_eq_one_of_constantCoeff_eq_one {P : 𝒪[K]⟦X⟧}
    (hP : PowerSeries.constantCoeff P = 1) :
    ∃ v : AmiceRing K, laurentGaussNorm 1 (v : ℤ → K) ≤ 1 ∧ ofIntegralPowerSeries P * v = 1 := by
  obtain ⟨Q, hQ⟩ := (PowerSeries.isUnit_iff_constantCoeff.2 (hP ▸ isUnit_one)).exists_right_inv
  refine ⟨ofIntegralPowerSeries Q, laurentGaussNorm_le fun n ↦ ?_, ?_⟩
  · simpa using norm_coeff_coe_le (norm_coeff_map_subtype_le_one Q) n
  · rw [← ofIntegralPowerSeries_mul, hQ]
    ext n
    simp [HahnSeries.coeff_one, Pi.single_apply]

end IntegralPowerSeries

section Field

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing 𝒪[K]]

omit [CompleteSpace K] in
/-- A nonzero element `f` of the Amice ring over a discretely valued field has a first coefficient
of largest norm: there is `N` with `a_N ≠ 0`, `|f| = ‖a_N‖`, and `‖aₙ‖ ≤ ‖ϖ‖ ‖a_N‖` for `n < N`,
for a uniformizer `ϖ`. -/
private theorem exists_laurentGaussNorm_eq {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) {f : AmiceRing K}
    (hf : f ≠ 0) : ∃ N, (f : ℤ → K) N ≠ 0 ∧ laurentGaussNorm 1 (f : ℤ → K) = ‖(f : ℤ → K) N‖ ∧
      ∀ n < N, ‖(f : ℤ → K) n‖ ≤ ‖ϖ‖ * ‖(f : ℤ → K) N‖ := by
  set a : ℤ → K := (f : ℤ → K)
  obtain ⟨m, hm⟩ : ∃ m, a m ≠ 0 := by
    by_contra! h
    exact hf (ext fun n ↦ h n)
  have hM : 0 < laurentGaussNorm 1 a :=
    (norm_pos_iff.2 hm).trans_le (norm_coe_apply_le_laurentGaussNorm f m)
  -- A coefficient of norm above `‖ϖ‖ |f|` has the largest norm: a larger one would exceed `|f|`.
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ‖ϖ‖ * laurentGaussNorm 1 a < ‖a n₀‖ := by
    have h := mul_lt_of_lt_one_left hM (Valued.integer.norm_irreducible_lt_one hϖ)
    rw [laurentGaussNorm_def] at h
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup h
    exact ⟨n, by simpa [laurentGaussNorm_def] using hn⟩
  have hmax (n : ℤ) : ‖a n‖ ≤ ‖a n₀‖ := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (norm_coe_apply_le_laurentGaussNorm f n) (norm_nonneg ϖ)
    linarith [hϖ.norm_le_mul_of_norm_lt h]
  have hpos : 0 < ‖a n₀‖ := (mul_nonneg (norm_nonneg ϖ) hM.le).trans_lt hn₀
  -- The coefficients of largest norm are bounded below, since `aₙ → 0` at `-∞`.
  obtain ⟨B, hB⟩ := eventually_atBot.1 <|
    (tendsto_zero_iff_norm_tendsto_zero.1 (mem_amiceCoeff.1 f.property).2).eventually
      (gt_mem_nhds hpos)
  obtain ⟨N, hN, hleast⟩ := Int.exists_least_of_bdd (P := fun n ↦ ‖a n‖ = ‖a n₀‖)
    ⟨B, fun n hn ↦ not_lt.1 fun h ↦ (hB n h.le).ne hn⟩ ⟨n₀, rfl⟩
  refine ⟨N, norm_pos_iff.1 (hN ▸ hpos), le_antisymm (laurentGaussNorm_le fun n ↦ ?_)
    (norm_coe_apply_le_laurentGaussNorm f N), fun n hn ↦ ?_⟩
  · simpa [hN] using hmax n
  · refine hϖ.norm_le_mul_of_norm_lt (lt_of_le_of_ne (hN ▸ hmax n) fun h ↦ ?_)
    exact (hleast n (h.trans hN)).not_gt hn

/-- **The Gauss norm is multiplicative** on the Amice ring over a discretely valued field:
`|fg| = |f| |g|`. -/
theorem laurentGaussNorm_mul (f g : AmiceRing K) :
    laurentGaussNorm 1 ((f * g : AmiceRing K) : ℤ → K) =
      laurentGaussNorm 1 (f : ℤ → K) * laurentGaussNorm 1 (g : ℤ → K) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨N, hN₀, hfN, hNlt⟩ := exists_laurentGaussNorm_eq hϖ hf
  obtain ⟨L, hL₀, hgL, hLlt⟩ := exists_laurentGaussNorm_eq hϖ hg
  set a : ℤ → K := (f : ℤ → K)
  set b : ℤ → K := (g : ℤ → K)
  have ha (n : ℤ) : ‖a n‖ ≤ ‖a N‖ := hfN ▸ norm_coe_apply_le_laurentGaussNorm f n
  have hb (n : ℤ) : ‖b n‖ ≤ ‖b L‖ := hgL ▸ norm_coe_apply_le_laurentGaussNorm g n
  refine le_antisymm ?_ ?_
  · exact laurentGaussNorm_mul_le f g
  rw [hfN, hgL]
  -- The coefficient of `t^(N + L)` is `a_N b_L` plus terms of norm at most `‖ϖ‖ ‖a_N‖ ‖b_L‖`.
  refine le_of_eq_of_le ?_ (norm_coe_apply_le_laurentGaussNorm (f * g) (N + L))
  have hs := hasSum_coeff_mul f g (N + L)
  rw [← hs.tsum_eq, hs.summable.tsum_eq_add_tsum_ite L, add_sub_cancel_right]
  have hpos : 0 < ‖a N‖ * ‖b L‖ := mul_pos (norm_pos_iff.2 hN₀) (norm_pos_iff.2 hL₀)
  have hrest : ‖∑' y, if y = L then (0 : K) else a (N + L - y) * b y‖ ≤
      ‖ϖ‖ * (‖a N‖ * ‖b L‖) := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (mul_nonneg (norm_nonneg _) hpos.le) fun y ↦ ?_
    split_ifs with hy
    · simpa using mul_nonneg (norm_nonneg ϖ) hpos.le
    rw [norm_mul]
    rcases lt_or_gt_of_ne hy with hy | hy
    · calc ‖a (N + L - y)‖ * ‖b y‖ ≤ ‖a N‖ * (‖ϖ‖ * ‖b L‖) :=
            mul_le_mul (ha _) (hLlt y hy) (norm_nonneg _) (norm_nonneg _)
        _ = ‖ϖ‖ * (‖a N‖ * ‖b L‖) := by ring
    · calc ‖a (N + L - y)‖ * ‖b y‖ ≤ (‖ϖ‖ * ‖a N‖) * ‖b L‖ :=
            mul_le_mul (hNlt _ (by omega)) (hb y) (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖ϖ‖ * (‖a N‖ * ‖b L‖) := by ring
  have hlt : ‖∑' y, if y = L then (0 : K) else a (N + L - y) * b y‖ < ‖a N * b L‖ := by
    rw [norm_mul]
    exact hrest.trans_lt (mul_lt_of_lt_one_left hpos (Valued.integer.norm_irreducible_lt_one hϖ))
  have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
  rw [max_eq_left hlt.le, norm_mul] at h
  exact h.symm

variable (K) in
/-- **The Gauss absolute value** `f ↦ |f| = sup_n ‖aₙ‖` on the Amice ring over a complete discretely
valued field. It is multiplicative by `TauCeti.AmiceRing.laurentGaussNorm_mul`. -/
noncomputable def gaussAbsoluteValue : AbsoluteValue (AmiceRing K) ℝ where
  toFun f := laurentGaussNorm 1 (f : ℤ → K)
  map_mul' := laurentGaussNorm_mul
  nonneg' _ := laurentGaussNorm_nonneg _ _
  eq_zero' f := by
    refine ⟨fun h ↦ ext fun n ↦ norm_le_zero_iff.1 ?_, fun h ↦ by simp [h]⟩
    exact h ▸ norm_coe_apply_le_laurentGaussNorm f n
  add_le' f g := (laurentGaussNorm_add_le zero_le_one (bddAbove_of_mem_amiceCoeff f.property)
    (bddAbove_of_mem_amiceCoeff g.property)).trans
      (max_le_add_of_nonneg (laurentGaussNorm_nonneg _ _) (laurentGaussNorm_nonneg _ _))

theorem gaussAbsoluteValue_apply (f : AmiceRing K) :
    gaussAbsoluteValue K f = laurentGaussNorm 1 (f : ℤ → K) :=
  (rfl)

/-- Nonzero elements of the Amice ring over a complete discretely valued field are units. -/
private theorem isUnit_of_ne_zero {f : AmiceRing K} (hf : f ≠ 0) : IsUnit f := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨N, hN₀, hfN, hNlt⟩ := exists_laurentGaussNorm_eq hϖ hf
  set a : ℤ → K := (f : ℤ → K)
  -- Normalise to `g = a_N⁻¹ t⁻ᴺ f`, with `g₀ = 1`, coefficients in the unit ball, and those of
  -- negative degree of norm at most `‖ϖ‖`.
  set g : AmiceRing K := monomial (-N) (a N)⁻¹ * f
  suffices IsUnit g from (IsUnit.mul_iff.1 this).2
  have hg (n : ℤ) : (g : ℤ → K) n = (a N)⁻¹ * a (n + N) := by
    rw [coe_monomial_mul_apply, sub_neg_eq_add]
  have hg₁ (n : ℤ) : ‖(g : ℤ → K) n‖ ≤ 1 := by
    rw [hg, norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 hN₀), ← hfN]
    exact norm_coe_apply_le_laurentGaussNorm f _
  have hg₀ : (g : ℤ → K) 0 = 1 := by rw [hg, zero_add, inv_mul_cancel₀ hN₀]
  -- The part `g⁺` of nonnegative degree is a unit with inverse `v` of Gauss norm at most `1`.
  let P : 𝒪[K]⟦X⟧ := PowerSeries.mk fun k ↦ ⟨(g : ℤ → K) k, Valued.integer.mem_iff.2 (hg₁ k)⟩
  obtain ⟨v, hv, hgv⟩ := exists_mul_eq_one_of_constantCoeff_eq_one (P := P)
    (Subtype.ext (by simp [P, hg₀]))
  set gplus := ofIntegralPowerSeries P with hgplus
  -- The rest `g⁻ = g - g⁺` lives in negative degrees, with Gauss norm at most `‖ϖ‖`.
  have hminus : laurentGaussNorm 1 ((g - gplus : AmiceRing K) : ℤ → K) ≤ ‖ϖ‖ := by
    refine laurentGaussNorm_le fun n ↦ ?_
    simp only [one_zpow, mul_one, Submodule.coe_sub, Pi.sub_apply, hgplus,
      coe_ofIntegralPowerSeries]
    rcases lt_or_ge n 0 with hn | hn
    · simp only [PowerSeries.coeff_coe, hn, ite_true, sub_zero]
      rw [hg, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hN₀), mul_comm]
      exact hNlt _ (by omega)
    · lift n to ℕ using hn
      simp [P]
  have hw : laurentGaussNorm 1 ((-(v * (g - gplus)) : AmiceRing K) : ℤ → K) < 1 := by
    rw [Submodule.coe_neg, laurentGaussNorm_neg]
    refine (laurentGaussNorm_mul_le v (g - gplus)).trans_lt ?_
    calc _ ≤ 1 * ‖ϖ‖ := mul_le_mul hv hminus (laurentGaussNorm_nonneg _ _) zero_le_one
      _ < 1 := by simpa using Valued.integer.norm_irreducible_lt_one hϖ
  have hdecomp : g = gplus * (1 - -(v * (g - gplus))) := by
    linear_combination (gplus - g) * hgv
  rw [hdecomp]
  exact (IsUnit.of_mul_eq_one v hgv).mul (isUnit_one_sub hw)

/-- **The Amice ring over a complete discretely valued field is a field.** -/
theorem isField : IsField (AmiceRing K) where
  exists_pair_ne := ⟨0, 1, fun h ↦ by
    simpa using congr_arg (fun f : AmiceRing K ↦ (f : ℤ → K) 0) h⟩
  mul_comm := mul_comm
  mul_inv_cancel hf := (isUnit_of_ne_zero hf).exists_right_inv

/-- The field structure of the Amice ring over a complete discretely valued field. Its actions of
`ℚ≥0` and `ℚ` are the coefficientwise ones, which the Amice ring has as a submodule of `ℤ → K`. -/
noncomputable instance instField : Field (AmiceRing K) :=
  -- The casts from `ℚ≥0` and `ℚ` are those of `F`, which is a local instance here so that
  -- `map_nnratCast` and `map_ratCast` can identify them with the images under `algebraMap K`.
  letI F : Field (AmiceRing K) := isField.toField
  { F with
    nnqsmul := (· • ·)
    qsmul := (· • ·)
    nnqsmul_def q f := by
      rw [← map_nnratCast (algebraMap K (AmiceRing K)), ← Algebra.smul_def]
      ext n
      simp [NNRat.smul_def]
    qsmul_def q f := by
      rw [← map_ratCast (algebraMap K (AmiceRing K)), ← Algebra.smul_def]
      ext n
      simp [Rat.smul_def] }

/-- The Amice field over a field of characteristic zero has characteristic zero. -/
instance instCharZero [CharZero K] : CharZero (AmiceRing K) :=
  charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K (AmiceRing K))

/-- The Gauss norm of an inverse in the Amice field is the inverse of the Gauss norm:
`|f⁻¹| = |f|⁻¹`. -/
theorem laurentGaussNorm_inv (f : AmiceRing K) :
    laurentGaussNorm 1 ((f⁻¹ : AmiceRing K) : ℤ → K) = (laurentGaussNorm 1 (f : ℤ → K))⁻¹ :=
  map_inv₀ (gaussAbsoluteValue K) f

variable (K) in
/-- **The valuation ring `O_E` of the Amice field**: the elements of the Amice ring over a complete
discretely valued field with all coefficients in the closed unit ball. As a subring it is
`IsConvolutionRing.integral (amiceCoeff K)`. -/
noncomputable def valuationSubring : ValuationSubring (AmiceRing K) where
  toSubring := integral (amiceCoeff K)
  mem_or_inv_mem' f := by
    simp only [Subring.mem_carrier, mem_integral]
    -- `|f⁻¹| = |f|⁻¹`, so one of the two Gauss norms is at most `1`.
    rcases le_total (laurentGaussNorm 1 (f : ℤ → K)) 1 with h₁ | h₁
    · exact .inl (forall_norm_coe_apply_le_one_iff.2 h₁)
    · exact .inr (forall_norm_coe_apply_le_one_iff.2
        (laurentGaussNorm_inv f ▸ inv_le_one_of_one_le₀ h₁))

@[simp]
theorem mem_valuationSubring {f : AmiceRing K} :
    f ∈ valuationSubring K ↔ ∀ n, ‖(f : ℤ → K) n‖ ≤ 1 :=
  mem_integral

/-- An element of the Amice field lies in `O_E` exactly when its Gauss norm is at most `1`. -/
theorem mem_valuationSubring_iff_laurentGaussNorm_le_one {f : AmiceRing K} :
    f ∈ valuationSubring K ↔ laurentGaussNorm 1 (f : ℤ → K) ≤ 1 :=
  mem_valuationSubring.trans forall_norm_coe_apply_le_one_iff

theorem toSubring_valuationSubring :
    (valuationSubring K).toSubring = integral (amiceCoeff K) :=
  (rfl)

end Field

end AmiceRing

/-! ### The Amice field as a normed field -/

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing 𝒪[K]]

/-- **The Amice field as a normed field**, for the Gauss norm `|f| = sup_n ‖aₙ‖`. -/
abbrev AmiceField : Type _ :=
  WithAbs (AmiceRing.gaussAbsoluteValue K)

namespace AmiceField

open IsConvolutionRing WithAbs

variable {K}

/-- The norm of the Amice field is the Gauss norm. -/
theorem norm_eq_laurentGaussNorm (f : AmiceField K) :
    ‖f‖ = laurentGaussNorm 1 ((ofAbs f : AmiceRing K) : ℤ → K) := by
  rw [norm_eq_apply_ofAbs, AmiceRing.gaussAbsoluteValue_apply]

/-- The Gauss norm is bounded by `C` exactly when all coefficients are. -/
theorem norm_le_iff {f : AmiceField K} {C : ℝ} :
    ‖f‖ ≤ C ↔ ∀ n, ‖((ofAbs f : AmiceRing K) : ℤ → K) n‖ ≤ C := by
  rw [norm_eq_laurentGaussNorm,
    laurentGaussNorm_le_iff (bddAbove_of_mem_amiceCoeff (ofAbs f).property)]
  simp

/-- Each coefficient of an element of the Amice field is bounded by its norm. -/
theorem norm_ofAbs_apply_le (f : AmiceField K) (n : ℤ) :
    ‖((ofAbs f : AmiceRing K) : ℤ → K) n‖ ≤ ‖f‖ :=
  norm_le_iff.1 le_rfl n

instance : IsUltrametricDist (AmiceField K) :=
  IsNonarchimedean.isUltrametricDist_withAbs fun f g ↦ by
    rw [AmiceRing.gaussAbsoluteValue_apply, AmiceRing.gaussAbsoluteValue_apply,
      AmiceRing.gaussAbsoluteValue_apply, Submodule.coe_add]
    exact laurentGaussNorm_add_le zero_le_one (bddAbove_of_mem_amiceCoeff f.property)
      (bddAbove_of_mem_amiceCoeff g.property)

/-- The norm of a natural number in the Amice field is its norm in `K`. -/
theorem norm_natCast (n : ℕ) : ‖(n : AmiceField K)‖ = ‖(n : K)‖ := by
  have h : ofAbs (n : AmiceField K) = (monomial 0 (n : K) : AmiceRing K) := by
    rw [monomial_zero_left, map_natCast]
    exact map_natCast (WithAbs.equiv (AmiceRing.gaussAbsoluteValue K)) n
  rw [norm_eq_laurentGaussNorm, h, coe_monomial, laurentGaussNorm_single zero_le_one]
  simp

end AmiceField

end TauCeti
