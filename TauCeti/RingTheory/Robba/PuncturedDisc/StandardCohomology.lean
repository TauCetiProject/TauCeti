/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Companion.Cyclic
public import TauCeti.Algebra.Group.TwistedPeriodic
public import TauCeti.RingTheory.Robba.PuncturedDisc.CoeffFrobenius
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.Algebra.Module.LinearMap.UnitSMul
import TauCeti.Algebra.Order.Ring.IsPowMul
import TauCeti.Analysis.Normed.Ring.PowerRecursion
import TauCeti.Analysis.SpecificLimits.DoublingGrowth
import TauCeti.Topology.Algebra.InfiniteSum.NeumannSeries

/-!
# Cohomology of the standard Frobenius modules on the punctured open unit disc

Let `R` be a complete ultrametric normed ring of characteristic exponent `p` whose norm is
power-multiplicative, and let `φ : ∑ aᵢ tⁱ ↦ ∑ aᵢ ^ p ^ n tⁱ` be the coefficient Frobenius on the
series over the punctured open unit disc. The standard Frobenius module of rank `h` and degree `d`
is the free module of rank `h` whose Frobenius `F` permutes the basis cyclically and multiplies by
`t⁻ᵈ` once around the cycle. Eliminating coordinates, the kernel and the surjectivity of `F - 1`
are those of `φ ^ h - t ^ d` on series, and on coefficients the equation `φ ^ h f = t ^ d f` is the
recursion `aᵢ ^ p ^ (n * h) = aᵢ₋d`. Its behaviour depends on the sign of the slope `d / h`:

* for `d < 0`, going back by `-d` degrees takes roots of the coefficients, which then cannot decay
  near `t = 0`, so there is no nonzero solution;
* for `d > 0` and `R` perfect, `φ ^ h - t ^ d` is surjective, and if moreover `p ^ (n * h) > 1`, a
  solution is determined by `a₀, …, a_{d-1}`, which are arbitrary elements of norm less than one.

For `d = 0` and `h = 1` the solutions form the fixed ring of `φ`, which
`TauCeti.PuncturedDiscRing.laurentSeriesEquivFixedRing` identifies with a ring of formal Laurent
series if `p ^ n > 1`.

For a perfectoid affinoid algebra `(R, R⁺)` over the field `𝔽_q` with `q = p ^ n` elements and `h`
prime to `d`, these are the groups `H⁰` and `H¹` of the bundle `𝒪(d / h)` on the relative
Fargues–Fontaine curve over `Spa (R, R⁺)` for the local field `𝔽_q((t))`, computed as the kernel and
cokernel of `F - 1` on sections over its cover `Y`. The kernel and cokernel of `F - 1` are the
cohomology of the Frobenius complex of the module, by
`TauCeti.FrobeniusModuleCat.homologyZeroIso` and `TauCeti.FrobeniusModuleCat.homologyOneIso`. An
element of `R` has norm less than one exactly when it is topologically nilpotent
(`TauCeti.isTopologicallyNilpotent_iff_norm_lt_one_of_isPowMul`), so in positive slope `H⁰` is
`(R°°)ᵈ`.

## Main definitions

* `TauCeti.PuncturedDiscRing.standardDifference`: the operator `φ ^ h - t ^ d`.
* `TauCeti.PuncturedDiscRing.standardModule`: the standard module of rank `h > 0` and degree `d`, as
  an object of `TauCeti.FrobeniusModuleCat`, with the basis
  `TauCeti.PuncturedDiscRing.standardModuleBasis`.
* `TauCeti.PuncturedDiscRing.kerStandardModuleEquiv`: its Frobenius invariants are the solutions of
  `φ ^ h f = t ^ d f`.
* `TauCeti.PuncturedDiscRing.cokerStandardModuleEquiv`: its Frobenius coinvariants are the cokernel
  of `φ ^ h - t ^ d`.
* `TauCeti.PuncturedDiscRing.kerStandardDifferenceEquivOfPos`: the coordinates `a₀, …, a_{d-1}` on
  the solutions of `φ ^ h f = t ^ d f` for `d > 0`, `R` perfect and `p ^ (n * h) > 1`.
* `TauCeti.PuncturedDiscRing.kerStandardModuleEquivOfPos`: the resulting coordinates on the
  Frobenius invariants of the standard module of rank `h`, under the same hypotheses.

## Main results

* `TauCeti.PuncturedDiscRing.ker_standardDifference_eq_bot_of_neg`,
  `TauCeti.PuncturedDiscRing.ker_frobeniusSubOne_standardModule_eq_bot_of_neg`: vanishing of the
  invariants in negative slope.
* `TauCeti.PuncturedDiscRing.standardDifference_surjective`,
  `TauCeti.PuncturedDiscRing.frobeniusSubOne_standardModule_surjective`: vanishing of the
  coinvariants in positive slope, if `R` is perfect and its norm is power-multiplicative.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section II.2, in particular Proposition II.2.5.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018).
-/

public section

open Filter Topology

namespace TauCeti

open OpenAnnulusRing

namespace PuncturedDiscRing

variable (R : Type*) [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
  (p : ℕ) [ExpChar R p] (n h : ℕ) (d : ℤ)

/-- The operator `φ ^ h - t ^ d` on the series over the punctured open unit disc, for the
coefficient Frobenius `φ : ∑ aᵢ tⁱ ↦ ∑ aᵢ ^ p ^ n tⁱ`, linear over the fixed ring of `φ`. -/
noncomputable def standardDifference : Module.End (fixedRing R p n) (PuncturedDiscRing R) :=
  coeffFrobeniusEnd R p n ^ h - fixedMonomial R p n d • 1

theorem standardDifference_def :
    standardDifference R p n h d = coeffFrobeniusEnd R p n ^ h - fixedMonomial R p n d • 1 := (rfl)

variable {R}

theorem standardDifference_apply (f : PuncturedDiscRing R) :
    standardDifference R p n h d f = coeffFrobenius R p (n * h) f - monomial d 1 * f := by
  simp [standardDifference_def, Subring.smul_def]

/-- The coefficient of `tⁱ` in `φ ^ h f - t ^ d f` is `fᵢ ^ p ^ (n * h) - fᵢ₋d`. -/
@[simp]
theorem coe_standardDifference_apply (f : PuncturedDiscRing R) (i : ℤ) :
    (standardDifference R p n h d f : ℤ → R) i =
      (f : ℤ → R) i ^ p ^ (n * h) - (f : ℤ → R) (i - d) := by
  rw [standardDifference_apply, coe_sub, Pi.sub_apply, coe_monomial_mul_apply, coe_coeffFrobenius,
    Pi.pow_apply, one_mul]

/-- Over a perfect ring with a power-multiplicative norm, `φ ^ h - t ^ d` is the difference of a
linear automorphism and a scalar, over the fixed ring of `φ ^ h`. -/
private theorem coeffFrobeniusLinearEquiv_sub_smul [PerfectRing R p] (hR : IsPowMul (‖·‖ : R → ℝ))
    (f : PuncturedDiscRing R) :
    coeffFrobeniusLinearEquiv R p (n * h) hR f - fixedMonomial R p (n * h) d • f =
      standardDifference R p n h d f := by
  rw [standardDifference_apply, coeffFrobeniusLinearEquiv_apply, Subring.smul_def,
    coe_fixedMonomial, smul_eq_mul]

variable {p n h d}

/-- The equation `φ ^ h f = t ^ d f` on coefficients. -/
theorem mem_ker_standardDifference {f : PuncturedDiscRing R} :
    f ∈ LinearMap.ker (standardDifference R p n h d) ↔
      ∀ i, (f : ℤ → R) i ^ p ^ (n * h) = (f : ℤ → R) (i - d) := by
  rw [LinearMap.mem_ker]
  refine ⟨fun hf i ↦ ?_, fun hf ↦ ext fun i ↦ ?_⟩
  · rw [← sub_eq_zero, ← coe_standardDifference_apply, hf, coe_zero, Pi.zero_apply]
  · rw [coe_standardDifference_apply, hf i, sub_self, coe_zero, Pi.zero_apply]

/-- In a solution of `φ ^ h f = t ^ d f`, going back by `k * d` degrees raises the coefficient to
the power `p ^ (n * h * k)`. -/
theorem coeff_sub_mul_of_mem_ker_standardDifference {f : PuncturedDiscRing R}
    (hf : f ∈ LinearMap.ker (standardDifference R p n h d)) (i : ℤ) (k : ℕ) :
    (f : ℤ → R) (i - k * d) = (f : ℤ → R) i ^ p ^ (n * h * k) := by
  rw [apply_sub_mul_eq_pow_of_pow_eq (mem_ker_standardDifference.1 hf), ← pow_mul]

/-- Over a perfect ring, in a solution of `φ ^ h f = t ^ d f`, going forward by `k * d` degrees
takes the `p ^ (n * h * k)`-th root of the coefficient. -/
theorem coeff_add_mul_of_mem_ker_standardDifference [PerfectRing R p] {f : PuncturedDiscRing R}
    (hf : f ∈ LinearMap.ker (standardDifference R p n h d)) (i : ℤ) (k : ℕ) :
    (f : ℤ → R) (i + k * d) = (iterateFrobeniusEquiv R p (n * h * k)).symm ((f : ℤ → R) i) := by
  rw [RingEquiv.eq_symm_apply, iterateFrobeniusEquiv_def,
    ← coeff_sub_mul_of_mem_ker_standardDifference hf, add_sub_cancel_right]

/-- The operator `φ ^ h - t ^ d` commutes with changes of the coefficient ring. -/
theorem map_standardDifference {S : Type*} [NormedCommRing S] [IsUltrametricDist S]
    [CompleteSpace S] [ExpChar S p] {σ : R →+* S}
    {hann : ∀ a ∈ annularCoeff R 0, ⇑σ ∘ a ∈ annularCoeff S 0} (f : PuncturedDiscRing R) :
    (map σ hann (standardDifference R p n h d f) : PuncturedDiscRing S) =
      standardDifference S p n h d (map σ hann f) := by
  rw [standardDifference_apply, standardDifference_apply, map_sub, map_mul,
    map_coeffFrobenius, map_monomial, map_one]

/-! ### Negative slope -/

/-- **No invariants in negative slope.** For `d < 0` the equation `φ ^ h f = t ^ d f` has only the
zero solution. -/
theorem ker_standardDifference_eq_bot_of_neg (hd : d < 0) :
    LinearMap.ker (standardDifference R p n h d) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf ↦ ext fun i ↦ ?_
  have hx (i : ℤ) : (f : ℤ → R) i ^ p ^ (n * h) = (f : ℤ → R) (i + d.natAbs) := by
    rw [mem_ker_standardDifference.1 hf, Int.ofNat_natAbs_of_nonpos hd.le, sub_eq_add_neg]
  rw [eq_zero_of_pow_eq_of_tendsto_atBot (Int.natAbs_pos.2 hd.ne) hx f.tendsto_coeff_atBot,
    coe_zero]

/-! ### Positive slope, degree zero -/

section PositiveSections

/-- For a power-multiplicative norm, the coefficients of a solution of `φ ^ h f = t ^ d f` with
`d > 0` have norm less than one. -/
theorem norm_coeff_lt_one_of_mem_ker_standardDifference (hR : IsPowMul (‖·‖ : R → ℝ)) (hd : 0 < d)
    {f : PuncturedDiscRing R} (hf : f ∈ LinearMap.ker (standardDifference R p n h d)) (i : ℤ) :
    ‖(f : ℤ → R) i‖ < 1 := by
  lift d to ℕ using hd.le
  exact norm_lt_one_of_pow_eq_of_tendsto_atBot hR (Int.natCast_pos.1 hd)
    (mem_ker_standardDifference.1 hf) f.tendsto_coeff_atBot i

variable [PerfectRing R p] {d : ℕ}

private theorem mem_ker_standardDifference_iff_mem_twistedPeriodic {f : PuncturedDiscRing R} :
    f ∈ LinearMap.ker (standardDifference R p n h d) ↔
      (f : ℤ → R) ∈ (iterateFrobeniusEquiv R p (n * h)).toAddEquiv.twistedPeriodic d := by
  rw [mem_ker_standardDifference, AddEquiv.mem_twistedPeriodic_iff,
    ← (Equiv.addRight (d : ℤ)).forall_congr_right]
  simp [iterateFrobenius_def]

variable (R p n h d) in
/-- **Invariants in positive slope.** For `d > 0` and `p ^ (n * h) > 1`, over a perfect ring with a
power-multiplicative norm, a solution of `φ ^ h f = t ^ d f` is determined by its coefficients of
`1, t, …, t ^ (d - 1)`, and these are arbitrary elements of the open unit ball. -/
noncomputable def kerStandardDifferenceEquivOfPos [NeZero d] (hR : IsPowMul (‖·‖ : R → ℝ))
    (hq : 1 < p ^ (n * h)) :
    LinearMap.ker (standardDifference R p n h d) ≃+
      (Fin d → IsUltrametricDist.ball_openAddSubgroup R one_pos) where
  toFun f j := ⟨(f : ℤ → R) (j : ℕ), mem_ball_zero_iff.2 <|
    norm_coeff_lt_one_of_mem_ker_standardDifference hR (Int.natCast_pos.2 (NeZero.pos d))
      f.property _⟩
  invFun a :=
    let x := ((iterateFrobeniusEquiv R p (n * h)).toAddEquiv.twistedPeriodicEquiv d).symm
      fun j ↦ (a j : R)
    have hx (i : ℤ) : x.val i ^ p ^ (n * h) = x.val (i - d) := by
      simpa [iterateFrobenius_def] using AddEquiv.mem_twistedPeriodic_iff.1 x.property (i - d)
    ⟨ofCoeffs x.val <| mem_annularCoeff_of_pow_eq hR hq hx fun j ↦ by
      rw [AddEquiv.twistedPeriodicEquiv_symm_apply_coe]
      exact mem_ball_zero_iff.1 (a j).property,
      mem_ker_standardDifference_iff_mem_twistedPeriodic.2 <| by
        rw [coe_ofCoeffs]
        exact x.property⟩
  left_inv f := Subtype.ext <| ext fun i ↦ by
    rw [coe_ofCoeffs]
    have h := (AddEquiv.twistedPeriodicEquiv _ d).symm_apply_apply
      ⟨_, mem_ker_standardDifference_iff_mem_twistedPeriodic.1 f.property⟩
    rw [funext (AddEquiv.twistedPeriodicEquiv_apply _)] at h
    exact congrFun (congrArg Subtype.val h) i
  right_inv a := funext fun j ↦ Subtype.ext <| by
    dsimp only
    rw [coe_ofCoeffs, AddEquiv.twistedPeriodicEquiv_symm_apply_coe]
  map_add' f g := funext fun j ↦ Subtype.ext <| by simp

variable [NeZero d] (hR : IsPowMul (‖·‖ : R → ℝ)) (hq : 1 < p ^ (n * h))

@[simp]
theorem coe_kerStandardDifferenceEquivOfPos_apply
    (f : LinearMap.ker (standardDifference R p n h d)) (j : Fin d) :
    (kerStandardDifferenceEquivOfPos R p n h d hR hq f j : R) = (f : ℤ → R) (j : ℕ) := (rfl)

/-- The coefficients in degrees `0, …, d - 1` of the solution attached to `a` are those of `a`. The
others follow from `coeff_sub_mul_of_mem_ker_standardDifference` and
`coeff_add_mul_of_mem_ker_standardDifference`. -/
@[simp]
theorem coe_kerStandardDifferenceEquivOfPos_symm_apply
    (a : Fin d → IsUltrametricDist.ball_openAddSubgroup R one_pos) (j : Fin d) :
    ((kerStandardDifferenceEquivOfPos R p n h d hR hq).symm a : ℤ → R) (j : ℕ) = a j := by
  rw [← coe_kerStandardDifferenceEquivOfPos_apply hR hq, AddEquiv.apply_symm_apply]

/-- Multiplication by `t ^ d` acts on the coordinates of a solution of `φ ^ h f = t ^ d f` as the
`p ^ (n * h)`-th power map. -/
theorem coe_kerStandardDifferenceEquivOfPos_fixedMonomial_smul
    (f : LinearMap.ker (standardDifference R p n h d)) (j : Fin d) :
    (kerStandardDifferenceEquivOfPos R p n h d hR hq (fixedMonomial R p n d • f) j : R) =
      (kerStandardDifferenceEquivOfPos R p n h d hR hq f j : R) ^ p ^ (n * h) := by
  rw [coe_kerStandardDifferenceEquivOfPos_apply, coe_kerStandardDifferenceEquivOfPos_apply,
    mem_ker_standardDifference.1 f.property, Submodule.coe_smul, coe_fixedMonomial_smul_apply]

end PositiveSections

/-! ### Positive slope, degree one -/

section PositiveSurjective

variable [PerfectRing R p] {d : ℕ}

/-- Let `R` be perfect with a power-multiplicative norm and let `d > 0`. If the coefficients of `f`
vanish below a degree `N`, or if `p ^ n = 1`, the series `∑ tᵈʲ φ⁻⁽ʲ⁺¹⁾ f` converges. -/
private theorem summable_forward (hR : IsPowMul (‖·‖ : R → ℝ)) (hd : 0 < d) {N : ℤ}
    {f : PuncturedDiscRing R} (hf : p ^ n ≠ 1 → ∀ i < N, (f : ℤ → R) i = 0) :
    Summable fun j : ℕ ↦
      fixedMonomial R p n d ^ j • (coeffFrobeniusLinearEquiv R p n hR).symm^[j + 1] f := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  refine tendsto_zero_of_forall_norm_mul_zpow_le fun ρ h₀ _ h₁ ↦ ?_
  have hb := (mem_annularCoeff.1 f.coeff_mem ρ h₀ h₀ h₁).bddAbove
  set C := max (ρ ^ N) (laurentGaussNorm ρ (f : ℤ → R))
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg h₀.le d)
    (pow_lt_one₀ h₀.le h₁ hd.ne')).mul_const C
  rw [zero_mul] at hlim
  refine ⟨_, hlim, .of_forall fun j i ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, i = m + j * d := ⟨i - j * d, by ring⟩
  have hy := congrFun (coe_coeffFrobeniusLinearEquiv_symm_iterate_pow p n hR (j + 1) f) m
  rw [Pi.pow_apply] at hy
  set y := (coeffFrobeniusLinearEquiv R p n hR).symm^[j + 1] f
  have hk : (p ^ n) ^ (j + 1) ≠ 0 := pow_ne_zero _ (expChar_pow_pos R p n).ne'
  rw [fixedMonomial_pow, coe_fixedMonomial_smul_apply, add_sub_cancel_right,
    zpow_add_natCast_mul h₀.ne', zpow_natCast, ← mul_assoc, mul_comm _ C]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  by_cases hq : p ^ n = 1
  · rw [hq, one_pow, pow_one] at hy
    exact hy ▸ le_max_of_le_right (le_laurentGaussNorm hb m)
  rcases lt_or_ge m N with hm | hm
  · have hy₀ : ‖(y : ℤ → R) m‖ = 0 := (pow_eq_zero_iff hk).1 <|
      (hR _ (Nat.pos_of_ne_zero hk)).symm.trans <| norm_eq_zero.2 (hy.trans (hf hq m hm))
    rw [hy₀, zero_mul]
    exact le_max_of_le_left (by positivity)
  · calc ‖(y : ℤ → R) m‖ * ρ ^ m ≤ max 1 ‖(f : ℤ → R) m‖ * ρ ^ m := by
          gcongr
          exact hy ▸ hR.apply_le_max_one_apply_pow hk _
      _ = max (ρ ^ m) (‖(f : ℤ → R) m‖ * ρ ^ m) := by
          rw [max_mul_of_nonneg _ _ (by positivity), one_mul]
      _ ≤ C := max_le_max (zpow_le_zpow_right_of_le_one₀ h₀ h₁.le hm) (le_laurentGaussNorm hb m)

/-- Let `R` be perfect with a power-multiplicative norm and let `p ^ n > 1`. If the coefficients of
`f` have norm at most `1 / 2`, the series `∑ t⁻ᵈ⁽ʲ⁺¹⁾ φʲ f` converges. -/
private theorem summable_backward (hR : IsPowMul (‖·‖ : R → ℝ)) (hq : 1 < p ^ n)
    {f : PuncturedDiscRing R} (hf : ∀ i, ‖(f : ℤ → R) i‖ ≤ 1 / 2) :
    Summable fun j : ℕ ↦
      fixedMonomial R p n (-d) ^ (j + 1) • (coeffFrobeniusLinearEquiv R p n hR)^[j] f := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  refine tendsto_zero_of_forall_norm_mul_zpow_le fun ρ h₀ _ h₁ ↦ ?_
  have hb := (mem_annularCoeff.1 f.coeff_mem ρ h₀ h₀ h₁).bddAbove
  set G := laurentGaussNorm ρ (f : ℤ → R)
  have hlim := (tendsto_pow_mul_pow_pow_atTop_nhds_zero ((ρ ^ d)⁻¹)
    (by norm_num [abs_of_pos] : |(1 / 2 : ℝ)| < 1) hq).const_mul (2 * G * (ρ ^ d)⁻¹)
  rw [mul_zero] at hlim
  refine ⟨_, hlim, .of_forall fun j i ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, i = m - (j + 1 : ℕ) * d := ⟨i + (j + 1 : ℕ) * d, by ring⟩
  obtain ⟨k, hk⟩ : ∃ k, (p ^ n) ^ j = k + 1 :=
    Nat.exists_eq_add_one.2 (pow_pos (by omega) j)
  rw [fixedMonomial_pow, coe_fixedMonomial_smul_apply, mul_neg, sub_neg_eq_add, sub_add_cancel,
    coe_coeffFrobeniusLinearEquiv_iterate, Pi.pow_apply, hk, zpow_sub_natCast_mul h₀.ne',
    zpow_natCast]
  have h2 : ‖(f : ℤ → R) m ^ (k + 1)‖ ≤ (1 / 2) ^ k * ‖(f : ℤ → R) m‖ := by
    refine (hR _ k.succ_pos).trans_le ?_
    rw [pow_succ]
    gcongr
    exact hf m
  calc ‖(f : ℤ → R) m ^ (k + 1)‖ * (ρ ^ m * (ρ ^ d)⁻¹ ^ (j + 1))
      ≤ (1 / 2) ^ k * ‖(f : ℤ → R) m‖ * (ρ ^ m * (ρ ^ d)⁻¹ ^ (j + 1)) := by gcongr
    _ = (‖(f : ℤ → R) m‖ * ρ ^ m) * ((1 / 2) ^ k * (ρ ^ d)⁻¹ ^ (j + 1)) := by ring
    _ ≤ G * ((1 / 2) ^ k * (ρ ^ d)⁻¹ ^ (j + 1)) := by
        gcongr
        exact le_laurentGaussNorm hb m
    _ = 2 * G * (ρ ^ d)⁻¹ * ((ρ ^ d)⁻¹ ^ j * (1 / 2) ^ (k + 1)) := by ring

variable (h) in
/-- **Vanishing of the coinvariants in positive slope.** For `d > 0`, over a perfect ring with a
power-multiplicative norm, the operator `φ ^ h - t ^ d` is surjective. -/
theorem standardDifference_surjective (hR : IsPowMul (‖·‖ : R → ℝ)) {d : ℤ} (hd : 0 < d) :
    Function.Surjective (standardDifference R p n h d) := by
  lift d to ℕ using hd.le
  intro g
  have hφ : Continuous (coeffFrobeniusLinearEquiv R p (n * h) hR) :=
    (continuous_coeffFrobenius R p (n * h)).congr fun f ↦
      (coeffFrobeniusLinearEquiv_apply p _ hR f).symm
  rcases (Nat.one_le_iff_ne_zero.2 (expChar_pow_pos R p (n * h)).ne').eq_or_lt with hq | hq
  · -- If `φ ^ h` is the identity, the forward series of `g` itself converges.
    have key := (coeffFrobeniusLinearEquiv R p (n * h) hR).apply_eq_smul_add_of_hasSum_symm_iterate
      hφ _ (summable_forward (N := 0) (f := g) hR (Int.natCast_pos.1 hd)
        (absurd hq.symm)).hasSum
    rw [← sub_eq_iff_eq_add', coeffFrobeniusLinearEquiv_sub_smul] at key
    exact ⟨_, key⟩
  -- Split `g` in a degree below which its coefficients are small.
  obtain ⟨N, hN⟩ := eventually_atBot.1
    (g.tendsto_coeff_atBot.norm.eventually (ge_mem_nhds (by simp : ‖(0 : R)‖ < 1 / 2)))
  let a : PuncturedDiscRing R := ofCoeffs ((Set.Ici N).indicator g)
    (mem_annularCoeff_of_norm_le g.coeff_mem fun _ ↦ norm_indicator_le_norm_self _ _)
  let b : PuncturedDiscRing R := ofCoeffs ((Set.Ici N)ᶜ.indicator g)
    (mem_annularCoeff_of_norm_le g.coeff_mem fun _ ↦ norm_indicator_le_norm_self _ _)
  have hab : a + b = g := ext fun i ↦ by
    rw [coe_add, coe_ofCoeffs, coe_ofCoeffs, Set.indicator_self_add_compl]
  have ha : ∀ i < N, (a : ℤ → R) i = 0 := fun i hi ↦ by
    rw [coe_ofCoeffs, Set.indicator_of_notMem (by simpa using hi)]
  have hb (i : ℤ) : ‖(b : ℤ → R) i‖ ≤ 1 / 2 := by
    by_cases hi : i ∈ (Set.Ici N)ᶜ
    · rw [coe_ofCoeffs, Set.indicator_of_mem hi]
      exact hN i (by simpa using hi : i < N).le
    · rw [coe_ofCoeffs, Set.indicator_of_notMem hi, norm_zero]
      norm_num
  have hs := summable_forward (p := p) (n := n * h) hR (Int.natCast_pos.1 hd) fun _ ↦ ha
  have ht := summable_backward (p := p) (n := n * h) (d := d) hR hq hb
  have key := (coeffFrobeniusLinearEquiv R p (n * h) hR).apply_sub_smul_eq_add_of_hasSum
    hφ (by simp) hs.hasSum ht.hasSum
  rw [coeffFrobeniusLinearEquiv_sub_smul, hab] at key
  exact ⟨_, key⟩

end PositiveSurjective

/-! ### The standard modules of rank `h` -/

section StandardModule

variable (R p n h d) in
/-- `t⁻ᵈ φ ^ h - 1` is the unit `t⁻ᵈ` times `φ ^ h - t ^ d`. -/
private theorem smul_pow_sub_one_eq :
    fixedMonomial R p n (-d) • coeffFrobeniusEnd R p n ^ h - 1 =
      fixedMonomial R p n (-d) • standardDifference R p n h d := by
  rw [standardDifference_def, smul_sub, smul_smul, fixedMonomial_mul_fixedMonomial, neg_add_cancel,
    fixedMonomial_zero, one_smul]

variable [NeZero h]

variable (R p n h d) in
/-- **The standard Frobenius module of rank `h > 0` and degree `d`** over the series on the
punctured open unit disc: the cyclic module of the unit `t⁻ᵈ`. Its Frobenius sends each vector of
the basis `standardModuleBasis` to the next one and the last one to `t⁻ᵈ` times the first. -/
noncomputable abbrev standardModule : FrobeniusModuleCat (coeffFrobenius R p n) :=
  .cyclicModule _ (isUnit_coe_fixedMonomial R p n (-d)) (h - 1)

variable (R p n h d) in
/-- The basis of the standard module that its Frobenius permutes cyclically, up to the factor
`t⁻ᵈ`. -/
noncomputable def standardModuleBasis :
    Module.Basis (Fin h) (PuncturedDiscRing R) (standardModule R p n h d).carrier :=
  (FrobeniusModuleCat.cyclicModuleBasis _ (isUnit_coe_fixedMonomial R p n (-d)) (h - 1)).reindex
    (finCongr (Nat.sub_one_add_one (NeZero.ne h)))

omit [NeZero h] in
/-- The basis of the standard module of rank `h + 1` is that of the cyclic module: the difference
`h + 1 - 1` is `h` by definition, so the two modules agree and the reindexing is trivial. -/
private theorem standardModuleBasis_add_one :
    standardModuleBasis R p n (h + 1) d =
      FrobeniusModuleCat.cyclicModuleBasis _ (isUnit_coe_fixedMonomial R p n (-d)) h := by
  rw [standardModuleBasis]
  exact Module.Basis.reindex_refl _

omit [NeZero h] in
/-- The Frobenius of the standard module sends each basis vector before the last to the next one. -/
@[simp]
theorem frobenius_standardModuleBasis_castSucc (i : Fin h) :
    (standardModule R p n (h + 1) d).frobenius (standardModuleBasis R p n (h + 1) d i.castSucc) =
      standardModuleBasis R p n (h + 1) d i.succ := by
  rw [standardModuleBasis_add_one]
  exact FrobeniusModuleCat.frobenius_cyclicModuleBasis_castSucc _ i

omit [NeZero h] in
/-- The Frobenius of the standard module sends the last basis vector to `t⁻ᵈ` times the first. -/
@[simp]
theorem frobenius_standardModuleBasis_last :
    (standardModule R p n (h + 1) d).frobenius (standardModuleBasis R p n (h + 1) d (Fin.last h)) =
      (monomial (-d) 1 : PuncturedDiscRing R) • standardModuleBasis R p n (h + 1) d 0 := by
  rw [standardModuleBasis_add_one, ← coe_fixedMonomial R p n]
  exact FrobeniusModuleCat.frobenius_cyclicModuleBasis_last _

variable (R p n h d) in
/-- The Frobenius invariants of the standard module of rank `h` and degree `d` are the solutions
of `φ ^ h f = t ^ d f`, by the first coordinate. -/
noncomputable def kerStandardModuleEquiv :
    LinearMap.ker (standardModule R p n h d).frobeniusSubOne ≃ₗ[fixedRing R p n]
      LinearMap.ker (standardDifference R p n h d) :=
  (FrobeniusModuleCat.kerCyclicModuleEquiv _ _ (h - 1)).trans <| .ofEq _ _ <| by
    rw [Nat.sub_one_add_one (NeZero.ne h), smul_pow_sub_one_eq]
    ext f
    simp [(isUnit_fixedMonomial R p n (-d)).smul_eq_zero]

@[simp]
theorem coe_kerStandardModuleEquiv_apply
    (x : LinearMap.ker (standardModule R p n h d).frobeniusSubOne) :
    (kerStandardModuleEquiv R p n h d x : PuncturedDiscRing R) =
      (standardModuleBasis R p n h d).repr x.val 0 := by
  simp [kerStandardModuleEquiv, standardModuleBasis]

/-- The coordinate of index `i` of the invariant vector attached to `f` is `φ ^ i f`. -/
@[simp]
theorem repr_kerStandardModuleEquiv_symm_apply
    (f : LinearMap.ker (standardDifference R p n h d)) (i : Fin h) :
    (standardModuleBasis R p n h d).repr ((kerStandardModuleEquiv R p n h d).symm f).val i =
      coeffFrobenius R p (n * i) f := by
  simp [kerStandardModuleEquiv, standardModuleBasis]

section Positive

variable [PerfectRing R p] {d : ℕ} [NeZero d] (hR : IsPowMul (‖·‖ : R → ℝ))
  (hq : 1 < p ^ (n * h))

variable (R p n h d) in
/-- **Frobenius invariants of the standard modules of positive degree.** For `d > 0` and
`p ^ (n * h) > 1`, over a perfect ring with a power-multiplicative norm, a Frobenius invariant
vector of the standard module of rank `h` and degree `d` is determined by the coefficients of
`1, t, …, t ^ (d - 1)` in its first coordinate, and these are arbitrary elements of the open unit
ball. -/
noncomputable def kerStandardModuleEquivOfPos :
    LinearMap.ker (standardModule R p n h d).frobeniusSubOne ≃+
      (Fin d → IsUltrametricDist.ball_openAddSubgroup R one_pos) :=
  (kerStandardModuleEquiv R p n h d).toAddEquiv.trans
    (kerStandardDifferenceEquivOfPos R p n h d hR hq)

@[simp]
theorem coe_kerStandardModuleEquivOfPos_apply
    (x : LinearMap.ker (standardModule R p n h d).frobeniusSubOne) (j : Fin d) :
    (kerStandardModuleEquivOfPos R p n h d hR hq x j : R) =
      ((standardModuleBasis R p n h d).repr x.val 0 : ℤ → R) (j : ℕ) := by
  simp [kerStandardModuleEquivOfPos]

/-- The coordinate of index `i` of the invariant vector attached to `a` has the coefficients
`a j ^ p ^ (n * i)` in degrees `0, …, d - 1`. -/
@[simp]
theorem repr_kerStandardModuleEquivOfPos_symm_apply
    (a : Fin d → IsUltrametricDist.ball_openAddSubgroup R one_pos) (i : Fin h) (j : Fin d) :
    ((standardModuleBasis R p n h d).repr
        ((kerStandardModuleEquivOfPos R p n h d hR hq).symm a).val i : ℤ → R) (j : ℕ) =
      (a j : R) ^ p ^ (n * i) := by
  simp [kerStandardModuleEquivOfPos]

end Positive

variable (R p n h d) in
/-- The Frobenius coinvariants of the standard module of rank `h` and degree `d` are the cokernel
of `φ ^ h - t ^ d`: the class of the vector with coordinates `y` corresponds to the class of
`∑ i, t⁻ᵈ φ ^ (h - i) y_i`, and the class of `m` times the first basis vector to the class of
`m`. -/
noncomputable def cokerStandardModuleEquiv :
    ((standardModule R p n h d).carrier ⧸
        LinearMap.range (standardModule R p n h d).frobeniusSubOne) ≃ₗ[fixedRing R p n]
      PuncturedDiscRing R ⧸ LinearMap.range (standardDifference R p n h d) :=
  (FrobeniusModuleCat.cokerCyclicModuleEquiv _ _ (h - 1)).trans <|
    Submodule.quotEquivOfEq _ _ <| by
      rw [Nat.sub_one_add_one (NeZero.ne h), smul_pow_sub_one_eq,
        LinearMap.range_smul_of_isUnit _ (isUnit_fixedMonomial R p n (-d))]

@[simp]
theorem cokerStandardModuleEquiv_mk (y : (standardModule R p n h d).carrier) :
    cokerStandardModuleEquiv R p n h d (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (∑ i : Fin h, fixedMonomial R p n (-d) •
        coeffFrobenius R p (n * (h - i)) ((standardModuleBasis R p n h d).repr y i)) := by
  rw [← (finCongr (Nat.sub_one_add_one (NeZero.ne h))).sum_comp]
  simp [cokerStandardModuleEquiv, standardModuleBasis, Nat.sub_one_add_one (NeZero.ne h)]

@[simp]
theorem cokerStandardModuleEquiv_symm_mk (m : PuncturedDiscRing R) :
    (cokerStandardModuleEquiv R p n h d).symm (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (m • standardModuleBasis R p n h d 0) := by
  have h₀ : standardModuleBasis R p n h d 0 =
      FrobeniusModuleCat.cyclicModuleBasis _ (isUnit_coe_fixedMonomial R p n (-d)) (h - 1) 0 := by
    simp [standardModuleBasis]
  rw [LinearEquiv.symm_apply_eq, h₀, ← FrobeniusModuleCat.cokerCyclicModuleEquiv_symm_mk,
    cokerStandardModuleEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    Submodule.quotEquivOfEq_mk]

/-- The standard modules of negative degree have no nonzero Frobenius invariants. -/
theorem ker_frobeniusSubOne_standardModule_eq_bot_of_neg (hd : d < 0) :
    LinearMap.ker (standardModule R p n h d).frobeniusSubOne = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot,
    (kerStandardModuleEquiv R p n h d).toEquiv.subsingleton_congr,
    Submodule.subsingleton_iff_eq_bot]
  exact ker_standardDifference_eq_bot_of_neg hd

/-- **The standard modules of positive degree have no Frobenius coinvariants**: over a perfect ring
with a power-multiplicative norm, `F - 1` is surjective for the Frobenius `F` of the standard module
of rank `h` and degree `d > 0`. -/
theorem frobeniusSubOne_standardModule_surjective [PerfectRing R p] (hR : IsPowMul (‖·‖ : R → ℝ))
    (hd : 0 < d) : Function.Surjective (standardModule R p n h d).frobeniusSubOne := by
  rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff,
    (cokerStandardModuleEquiv R p n h d).toEquiv.subsingleton_congr,
    Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]
  exact standardDifference_surjective h hR hd

end StandardModule

end PuncturedDiscRing

end TauCeti
