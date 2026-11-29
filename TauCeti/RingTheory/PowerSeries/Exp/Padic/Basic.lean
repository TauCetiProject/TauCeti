/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Exp.Basic
public import TauCeti.RingTheory.PowerSeries.GaussNorm
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.Factorial
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.MvPowerSeries.Rescale
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quantitative bounds for rescaled p-adic exponential series

Over any seminormed commutative `ℚ_[p]`-algebra `A` with `[Algebra ℚ A]`, the positive-degree
coefficients of `exp(xX)` satisfy

`‖[Xⁿ] exp(xX)‖ cⁿ ≤ (p ^ (1 / (p - 1)) * ‖x‖ * c)ⁿ`,

which holds for `n = 0` as well when `‖(1 : A)‖ = 1`. Thus `exp(xX)` has a Gauss norm on
`‖x‖ * c ≤ p ^ (-1 / (p - 1))` without assuming `‖(1 : A)‖ = 1`, and is restricted on every
closed disc `‖x‖ * c < p ^ (-1 / (p - 1))` whenever `A` is a normed commutative `ℚ_[p]`-algebra
(with `[Algebra ℚ A]`); the same holds for `exp(xX) - 1`, whose Gauss norm is at most
`p ^ (1 / (p - 1)) * ‖x‖ * c`.

Over any nontrivial normed commutative `ℚ_[p]`-algebra `A` (with `[Algebra ℚ A]`), `exp X` is
restricted at `c ≥ 0` if and only if `c < p ^ (-1 / (p - 1))`. Over any normed commutative
`ℚ_[p]`-algebra `A` with `[Algebra ℚ A]` and multiplicative norm, `exp(xX)` is restricted at
`c ≥ 0` if and only if `‖x‖ * c < p ^ (-1 / (p - 1))`, and has a Gauss norm if and only if
`‖x‖ * c ≤ p ^ (-1 / (p - 1))`; when `‖(1 : A)‖ = 1`, its Gauss norm is `1` on that closed
disc (which holds on `‖x‖ * c ≤ p ^ (-1 / (p - 1))` even without multiplicativity). The strict
radius condition includes the dyadic case: there it reads `‖x‖ * c < 1 / 2`. At the critical
radius, the weighted coefficients of `exp X` (when `0 < ‖(1 : A)‖`), and of `exp(xX)` when the
norm is multiplicative, have constant positive norm in degrees `p ^ k`, proving failure of
restrictedness; `exp(xX)` and `exp(xX) - 1` nevertheless have a Gauss norm there.

The same bounds hold for a finite combination `∑ aᵢ exp(xᵢX)` of such series, an exponential
polynomial: over a normed commutative `ℚ_[p]`-algebra (with `[Algebra ℚ A]`) it is restricted on
every closed disc strictly inside the exponential discs of all the `xᵢ`, and over any
ultrametric seminormed commutative `ℚ_[p]`-algebra (with `[Algebra ℚ A]`) its Gauss norm on the
closed exponential discs is at most `max ‖aᵢ‖`, by the ultrametric inequality.

For `x = log u`, these estimates give discs of radius greater than one for normal series
interpolating powers of sufficiently deep units. A quantitative Gauss norm, rather than just
convergence at integral arguments, is needed in interpolation estimates for these series.
Neither completeness nor finite dimension over `ℚ_[p]` is needed for the coefficient bounds.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §1.
* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, 2nd ed., GTM 58,
  Chapter IV, §1.
-/

public section

namespace PowerSeries

open Filter Topology
open TauCeti.PowerSeries

/-- The closed p-adic exponential disc condition, rewritten as a geometric ratio at most one. -/
theorem rpow_inv_mul_norm_mul_le_one {p : ℕ} [hp : Fact p.Prime] {A : Type*} [Norm A]
    {x : A} {c : ℝ} (hxc : ‖x‖ * c ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) :
    (p : ℝ) ^ ((p - 1 : ℝ)⁻¹) * ‖x‖ * c ≤ 1 := by
  have hpos : 0 < (p : ℝ) ^ ((p - 1 : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ p)] at hxc
  simpa only [← mul_assoc, mul_inv_cancel₀ hpos.ne'] using
    mul_le_mul_of_nonneg_left hxc hpos.le

section SeminormedCommRing

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*}
  [SeminormedCommRing A] [Algebra ℚ A] [NormedAlgebra ℚ_[p] A]

/-- A geometric majorant for the positive-degree weighted coefficients of a rescaled p-adic
exponential, without assuming `‖(1 : A)‖ = 1`. -/
theorem norm_coeff_rescale_exp_mul_pow_le_of_ne_zero (x : A) {c : ℝ} (hc : 0 ≤ c)
    {n : ℕ} (hn : n ≠ 0) :
    ‖coeff n (rescale x (exp A))‖ * c ^ n ≤
      ((p : ℝ) ^ ((p - 1 : ℝ)⁻¹) * ‖x‖ * c) ^ n := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hbound : ‖(n.factorial : ℚ_[p])‖⁻¹ ≤ ((p : ℝ) ^ ((p - 1 : ℝ)⁻¹)) ^ n := by
    rw [← norm_inv]
    refine (TauCeti.norm_inv_factorial_le (p := p) (D := ℚ_[p]) n).trans_eq ?_
    rw [div_eq_mul_inv, mul_comm, Real.rpow_mul hp0, Real.rpow_natCast]
  rw [coeff_rescale, coeff_exp, ← RingHom.map_rat_algebraMap (algebraMap ℚ_[p] A),
    mul_comm (x ^ n), ← Algebra.smul_def]
  calc
    ‖(algebraMap ℚ ℚ_[p] (1 / (n.factorial : ℚ))) • x ^ n‖ * c ^ n
        ≤ (‖(n.factorial : ℚ_[p])‖⁻¹ * ‖x‖ ^ n) * c ^ n := by
          gcongr
          refine (norm_smul_le _ _).trans ?_
          rw [map_div₀, map_one, map_natCast, one_div, norm_inv]
          exact mul_le_mul_of_nonneg_left (norm_pow_le' x (Nat.pos_of_ne_zero hn)) (by positivity)
    _ ≤ (((p : ℝ) ^ ((p - 1 : ℝ)⁻¹)) ^ n * ‖x‖ ^ n) * c ^ n := by gcongr
    _ = ((p : ℝ) ^ ((p - 1 : ℝ)⁻¹) * ‖x‖ * c) ^ n := by simp only [mul_pow]

/-- A geometric majorant for the weighted coefficients of a rescaled p-adic exponential.
The norm on the coefficient algebra restricts to the usual norm on `ℚ_[p]`. -/
theorem norm_coeff_rescale_exp_mul_pow_le [NormOneClass A] (x : A) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    ‖coeff n (rescale x (exp A))‖ * c ^ n ≤
      ((p : ℝ) ^ ((p - 1 : ℝ)⁻¹) * ‖x‖ * c) ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact norm_coeff_rescale_exp_mul_pow_le_of_ne_zero x hc hn

/-- The rescaled exponential is restricted on every closed disc strictly inside the p-adic
exponential disc. In particular the condition is strict also for `p = 2`. -/
theorem isRestricted_rescale_exp {A : Type*} [NormedCommRing A] [Algebra ℚ A]
    [NormedAlgebra ℚ_[p] A] {x : A} {c : ℝ} (hc : 0 ≤ c)
    (hxc : ‖x‖ * c < (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) :
    (rescale x (exp A)).IsRestricted c := by
  have hpos : 0 < (p : ℝ) ^ ((p - 1 : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _
  have hlt : (p : ℝ) ^ ((p - 1 : ℝ)⁻¹) * ‖x‖ * c < 1 := by
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ p)] at hxc
    simpa only [← mul_assoc, mul_inv_cancel₀ hpos.ne'] using
      mul_lt_mul_of_pos_left hxc hpos
  rw [isRestricted_iff']
  refine squeeze_zero' (.of_forall fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hc n)) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact norm_coeff_rescale_exp_mul_pow_le_of_ne_zero x hc (Nat.one_le_iff_ne_zero.mp hn)

/-- On the closed exponential disc, when `‖(1 : A)‖ = 1`, the weighted coefficients of `exp(xX)`
are at most one. -/
theorem norm_coeff_rescale_exp_mul_pow_le_one [NormOneClass A] {x : A} {c : ℝ} (hc : 0 ≤ c)
    (hxc : ‖x‖ * c ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) (n : ℕ) :
    ‖coeff n (rescale x (exp A))‖ * c ^ n ≤ 1 :=
  (norm_coeff_rescale_exp_mul_pow_le x hc n).trans
    (pow_le_one₀ (by positivity) (rpow_inv_mul_norm_mul_le_one hxc))

/-- On the closed exponential disc, the weighted coefficients of `exp(xX) - 1` are at most the
geometric ratio. -/
private theorem norm_coeff_rescale_exp_sub_one_mul_pow_le {x : A} {c : ℝ} (hc : 0 ≤ c)
    (hxc : ‖x‖ * c ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) (n : ℕ) :
    ‖coeff n (rescale x (exp A) - 1)‖ * c ^ n ≤ (p : ℝ) ^ ((p - 1 : ℝ)⁻¹) * ‖x‖ * c := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [coeff_zero_eq_constantCoeff, map_sub, constantCoeff_rescale, constantCoeff_exp,
      constantCoeff_one, sub_self, norm_zero, pow_zero, mul_one]
    positivity
  · simpa [coeff_one, hn] using (norm_coeff_rescale_exp_mul_pow_le_of_ne_zero x hc hn).trans
      (pow_le_pow_of_le_one (by positivity) (rpow_inv_mul_norm_mul_le_one hxc)
        (Nat.one_le_iff_ne_zero.mpr hn))

/-- The rescaled exponential has a Gauss norm on the closed p-adic exponential disc, including
its boundary (without asserting restrictedness there; over a normed field it is not restricted at
the boundary). -/
theorem hasGaussNorm_rescale_exp {x : A} {c : ℝ} (hc : 0 ≤ c)
    (hxc : ‖x‖ * c ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) :
    (rescale x (exp A)).HasGaussNorm norm c := by
  refine ⟨max 1 ‖(1 : A)‖, Set.forall_mem_range.mpr fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact ((norm_coeff_rescale_exp_mul_pow_le_of_ne_zero x hc hn).trans
      (pow_le_one₀ (by positivity) (rpow_inv_mul_norm_mul_le_one hxc))).trans (le_max_left _ _)

/-- When `‖(1 : A)‖ = 1`, the Gauss norm of `exp(xX)` is exactly one as long as the coefficient
majorant has ratio at most one. This bound also applies at the boundary, without asserting
restrictedness there. -/
theorem gaussNorm_rescale_exp [NormOneClass A] {x : A} {c : ℝ} (hc : 0 ≤ c)
    (hxc : ‖x‖ * c ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) :
    (rescale x (exp A)).gaussNorm norm c = 1 := by
  have h := gaussNorm_eq_of_forall_le (s := 0) (a := rescale x (exp A)) (c := c)
    (v := norm) fun n ↦ (norm_coeff_rescale_exp_mul_pow_le_one hc hxc n).trans (by simp)
  simpa using h

/-- On the closed p-adic exponential disc, including its boundary, `exp(xX) - 1` has a Gauss norm.
-/
theorem hasGaussNorm_rescale_exp_sub_one {x : A} {c : ℝ} (hc : 0 ≤ c)
    (hxc : ‖x‖ * c ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) :
    (rescale x (exp A) - 1).HasGaussNorm norm c :=
  ⟨_, Set.forall_mem_range.mpr (norm_coeff_rescale_exp_sub_one_mul_pow_le hc hxc)⟩

/-- On a disc in the p-adic exponential range, subtracting the constant term leaves Gauss norm
at most the geometric ratio. This is a uniform estimate for the distance from `exp(xX)` to `1`.
-/
theorem gaussNorm_rescale_exp_sub_one_le {x : A} {c : ℝ} (hc : 0 ≤ c)
    (hxc : ‖x‖ * c ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) :
    (rescale x (exp A) - 1).gaussNorm norm c ≤
      (p : ℝ) ^ ((p - 1 : ℝ)⁻¹) * ‖x‖ * c := by
  rw [gaussNorm_eq]
  exact ciSup_le (norm_coeff_rescale_exp_sub_one_mul_pow_le hc hxc)

/-- Along the degrees `p ^ k`, the weighted coefficients of the exponential at its critical
radius have constant norm `p ^ (-(p - 1)⁻¹) * ‖(1 : A)‖`. When `0 < ‖(1 : A)‖` (for instance, when
`A` is a nontrivial normed ring), this is positive and obstructs convergence at the boundary. -/
theorem norm_coeff_exp_mul_pow_prime_pow (k : ℕ) :
    ‖coeff (p ^ k) (exp A)‖ *
        ((p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) ^ (p ^ k) =
      (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) * ‖(1 : A)‖ := by
  rw [coeff_exp, ← RingHom.map_rat_algebraMap (algebraMap ℚ_[p] A),
    Algebra.algebraMap_eq_smul_one, norm_smul, mul_right_comm]
  simpa using congrArg (· * ‖(1 : A)‖)
    (TauCeti.norm_inv_factorial_pow_prime_mul_rpow (p := p) (D := ℚ_[p]) k)

end SeminormedCommRing

section NormedCommRing

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*}
  [NormedCommRing A] [Algebra ℚ A] [NormedAlgebra ℚ_[p] A]

/-- The exact criterion for the p-adic exponential to be restricted at a nonnegative real radius:
the unscaled case `x = 1`, requiring neither multiplicativity of the norm nor `‖(1 : A)‖ = 1`.
The boundary is excluded. -/
theorem isRestricted_exp_iff [Nontrivial A] {c : ℝ} (hc : 0 ≤ c) :
    (exp A).IsRestricted c ↔ c < (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) := by
  refine ⟨fun hf ↦ ?_, fun h ↦ ?_⟩
  · by_contra hlt
    have hle := not_lt.mp hlt
    have hρ : 0 < (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _
    have hpos : 0 < (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) * ‖(1 : A)‖ :=
      mul_pos hρ (norm_pos_iff.mpr one_ne_zero)
    have hbound (k : ℕ) : (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) * ‖(1 : A)‖ ≤
        ‖coeff (p ^ k) (exp A)‖ * c ^ (p ^ k) :=
      (norm_coeff_exp_mul_pow_prime_pow (A := A) k).symm.trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hle _) (norm_nonneg _))
    have hlim := ((isRestricted_iff' c _).mp hf).comp
      (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt)
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
    exact (not_lt_of_ge (hbound k)) hk
  · have hq : (exp ℚ_[p]).IsRestricted c := by
      simpa using isRestricted_rescale_exp (A := ℚ_[p]) (x := (1 : ℚ_[p])) hc (by simpa using h)
    rw [isRestricted_iff'] at hq ⊢
    have hnorm (n : ℕ) :
        ‖coeff n (exp A)‖ * c ^ n = ‖(1 : A)‖ * (‖coeff n (exp ℚ_[p])‖ * c ^ n) := by
      rw [coeff_exp, coeff_exp, ← RingHom.map_rat_algebraMap (algebraMap ℚ_[p] A),
        Algebra.algebraMap_eq_smul_one, norm_smul]
      ring
    simpa only [hnorm, mul_zero] using hq.const_mul ‖(1 : A)‖

section NormMulClass

variable [NormMulClass A]

/-- The exact criterion for a rescaled p-adic exponential to be restricted at a real radius over
a normed commutative `ℚ_[p]`-algebra `A` with `[Algebra ℚ A]` and multiplicative norm. The boundary
is excluded for every prime, including `2`. The case `x = 0` is included. -/
theorem isRestricted_rescale_exp_iff {x : A} {c : ℝ} (hc : 0 ≤ c) :
    (rescale x (exp A)).IsRestricted c ↔
      ‖x‖ * c < (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · have hx0 : ‖x‖ * c < (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) := by
      rw [Subsingleton.elim x 0, norm_zero, zero_mul]
      exact Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _
    exact iff_of_true (isRestricted_rescale_exp hc hx0) hx0
  · rw [PowerSeries.IsRestricted, PowerSeries.rescale_eq,
      MvPowerSeries.isRestricted_rescale_iff (fun _ ↦ x) (fun _ ↦ norm_mul x) (fun _ ↦ rfl)]
    exact isRestricted_exp_iff (mul_nonneg (norm_nonneg x) hc)

/-- The exact criterion for a rescaled p-adic exponential to have a Gauss norm at a real radius
over a normed commutative `ℚ_[p]`-algebra `A` with `[Algebra ℚ A]` and multiplicative norm. Unlike
restrictedness, the boundary is included. The case `x = 0` is included. -/
theorem hasGaussNorm_rescale_exp_iff {x : A} {c : ℝ} (hc : 0 ≤ c) :
    (rescale x (exp A)).HasGaussNorm norm c ↔
      ‖x‖ * c ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) := by
  refine ⟨fun hf ↦ le_of_not_gt fun hlt ↦ ?_, hasGaussNorm_rescale_exp hc⟩
  have hρ : 0 < (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _
  have hx : 0 < ‖x‖ := pos_of_mul_pos_left (hρ.trans hlt) hc
  have hr : 0 ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) / ‖x‖ := (div_pos hρ hx).le
  have hf' := hf.isRestricted_of_abs_lt (by
    rw [abs_of_nonneg hr]
    exact (div_lt_iff₀' hx).mpr hlt)
  have hlt' := (isRestricted_rescale_exp_iff (p := p) hr).mp hf'
  rw [mul_div_cancel₀ _ hx.ne'] at hlt'
  exact (lt_irrefl _) hlt'

end NormMulClass

end NormedCommRing

end PowerSeries

open PowerSeries

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {ι : Type*}

/-- An exponential polynomial `∑ aᵢ exp(xᵢX)` over a normed commutative `ℚ_[p]`-algebra with
`[Algebra ℚ K]` is restricted on every closed disc strictly inside the p-adic exponential discs of
all its frequencies `xᵢ`. -/
theorem isRestricted_sum_smul_rescale_exp {K : Type*} [NormedCommRing K] [Algebra ℚ K]
    [NormedAlgebra ℚ_[p] K] (s : Finset ι) (a x : ι → K) {c : ℝ} (hc : 0 ≤ c)
    (hxc : ∀ i ∈ s, ‖x i‖ * c < (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) :
    (∑ i ∈ s, a i • rescale (x i) (exp K)).IsRestricted c :=
  MvPowerSeries.IsRestricted.sum fun i hi ↦ (isRestricted_rescale_exp hc (hxc i hi)).smul (a i)

section GaussNormSum

variable {K : Type*} [SeminormedCommRing K] [IsUltrametricDist K] [Algebra ℚ K]
  [NormedAlgebra ℚ_[p] K]

/-- A common coefficient bound for an exponential polynomial on the closed exponential discs. -/
private theorem norm_coeff_sum_smul_rescale_exp_mul_pow_le (s : Finset ι) (a x : ι → K) {c A : ℝ}
    (hc : 0 ≤ c) (hxc : ∀ i ∈ s, ‖x i‖ * c ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) (hA : 0 ≤ A)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ A) (n : ℕ) :
    ‖coeff n (∑ i ∈ s, a i • rescale (x i) (exp K))‖ * c ^ n ≤ A := by
  refine PowerSeries.norm_coeff_sum_mul_pow_le s _ n hA fun i hi ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [coeff_zero_eq_constantCoeff, map_smul, constantCoeff_rescale, constantCoeff_exp,
      smul_eq_mul, mul_one, pow_zero]
    exact ha i hi
  · simp only [coeff_smul, smul_eq_mul]
    calc
      ‖a i * coeff n (rescale (x i) (exp K))‖ * c ^ n
          ≤ ‖a i‖ * (‖coeff n (rescale (x i) (exp K))‖ * c ^ n) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (pow_nonneg hc n)
      _ ≤ A * ((p : ℝ) ^ ((p - 1 : ℝ)⁻¹) * ‖x i‖ * c) ^ n :=
            mul_le_mul (ha i hi) (PowerSeries.norm_coeff_rescale_exp_mul_pow_le_of_ne_zero
              (x i) hc hn) (by positivity) hA
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left
            (pow_le_one₀ (by positivity) (rpow_inv_mul_norm_mul_le_one (hxc i hi))) hA
      _ = A := mul_one A

/-- On a closed disc inside the p-adic exponential discs of all its frequencies `xᵢ`, the Gauss
norm of an exponential polynomial `∑ aᵢ exp(xᵢX)` is at most any common bound `A` for the
`‖aᵢ‖`. This includes the boundary of the discs. -/
theorem gaussNorm_sum_smul_rescale_exp_le (s : Finset ι) (a x : ι → K) {c A : ℝ} (hc : 0 ≤ c)
    (hxc : ∀ i ∈ s, ‖x i‖ * c ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) (hA : 0 ≤ A)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ A) :
    (∑ i ∈ s, a i • rescale (x i) (exp K)).gaussNorm norm c ≤ A := by
  rw [gaussNorm_eq]
  exact ciSup_le (norm_coeff_sum_smul_rescale_exp_mul_pow_le s a x hc hxc hA ha)

/-- An exponential polynomial has bounded weighted coefficients throughout the closed
exponential discs of its frequencies, including their boundaries. -/
theorem hasGaussNorm_sum_smul_rescale_exp (s : Finset ι) (a x : ι → K) {c : ℝ} (hc : 0 ≤ c)
    (hxc : ∀ i ∈ s, ‖x i‖ * c ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) :
    (∑ i ∈ s, a i • rescale (x i) (exp K)).HasGaussNorm norm c :=
  ⟨∑ i ∈ s, ‖a i‖, Set.forall_mem_range.mpr
    (norm_coeff_sum_smul_rescale_exp_mul_pow_le s a x hc hxc
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (fun _ hi ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hi))⟩

end GaussNormSum

end TauCeti
