/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
public import TauCeti.Analysis.Normed.Ring.WithAbs
public import TauCeti.RingTheory.Derivation.GenericSolution.Bounded
public import TauCeti.RingTheory.Robba.Amice.Field
public import TauCeti.RingTheory.Robba.Derivative
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Generic solutions over the Amice field

Let `K` be a complete discretely valued field of characteristic zero and `E` its Amice field, the
Laurent series over `K` with bounded coefficients tending to zero at `-∞`. This file makes `E` a
differential ultrametric normed field, `TauCeti.AmiceField K`, for the Gauss norm and the
derivation `d/dt`, so that the bounded generic solutions of
`TauCeti.RingTheory.Derivation.GenericSolution.Bounded` are available over it.

The divided powers `(d/dt)ⁿ / n!` do not increase the Gauss norm
(`TauCeti.AmiceField.norm_inv_factorial_smul_iterate_deriv_le`), because they multiply the
coefficients by binomial coefficients. So the generic Taylor expansion of an element of `E` has
bounded coefficients, and `E` itself, the unit object, has bounded solutions.

The *logarithmic module* is the extension of the unit object by itself with basis `e₁, e₂`,
`D e₁ = 0` and `D e₂ = t⁻¹ e₁`. The Taylor expansion of `log t` at a generic point has the
coefficients `±t⁻ⁿ / n`. It converges on the open unit disc, but it is unbounded when some positive
integer has norm less than one, as in mixed characteristic. Accordingly the kernel of the bounded
solutions is the line spanned by `e₁`, and the maximally bounded quotient has rank one.

## Main definitions

* `TauCeti.AmiceField K`: the Amice field with its Gauss norm and the derivation `d/dt`.
* `TauCeti.AmiceField.logDifferential K`: the operator of the logarithmic module.

## Main results

* `TauCeti.AmiceField.hasBoundedSolutions_deriv`: the unit object has bounded solutions.
* `TauCeti.AmiceField.openDiscSolutions_logDifferential`: all solutions of the logarithmic module
  converge on the open unit disc.
* `TauCeti.AmiceField.boundedKernel_logDifferential`: the kernel of the bounded solutions of the
  logarithmic module is the line spanned by `e₁`.
* `TauCeti.AmiceField.not_hasBoundedSolutions_logDifferential`: the logarithmic module has an
  unbounded solution.

## References

* B. Chiarellotto, N. Tsuzuki, *Log-growth filtration and Frobenius slope filtration of
  F-isocrystals at the generic and special points*, Doc. Math. 16 (2011), 33–69.
* N. Tsuzuki, *Minimal slope conjecture of F-isocrystals*,
  [arXiv:1910.03871v3](https://arxiv.org/abs/1910.03871v3), §3.
-/

public section

open Module
open scoped Differential Nat NormedField Valued

namespace TauCeti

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

/-- The derivation `d/dt` of the Amice field. -/
noncomputable instance : Differential (AmiceField K) where
  deriv := Derivation.mk'
    ((WithAbs.equiv (AmiceRing.gaussAbsoluteValue K)).symm.toAddMonoidHom.comp
      (((AmiceRing.derivative K : AmiceRing K →ₗ[K] AmiceRing K).toAddMonoidHom).comp
        (WithAbs.equiv (AmiceRing.gaussAbsoluteValue K)).toAddMonoidHom)).toIntLinearMap
    fun f g ↦ (WithAbs.equiv _).injective <| by simp

@[simp]
theorem ofAbs_deriv (f : AmiceField K) : ofAbs f′ = AmiceRing.derivative K (ofAbs f) :=
  (rfl)

/-- The coefficients of `(d/dt)ⁿ f` are `(m + 1) ⋯ (m + n) aₘ₊ₙ`. -/
theorem ofAbs_iterate_deriv_apply (f : AmiceField K) (n : ℕ) (m : ℤ) :
    ((ofAbs ((⇑(Differential.deriv : Derivation ℤ (AmiceField K) (AmiceField K)))^[n] f) :
      AmiceRing K) : ℤ → K) m =
      (∏ i ∈ Finset.range n, (m + 1 + i)) • ((ofAbs f : AmiceRing K) : ℤ → K) (m + n) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have hprod : ∏ i ∈ Finset.range (n + 1), (m + 1 + i) =
        (m + 1) * ∏ i ∈ Finset.range n, (m + 1 + 1 + i) := by
      rw [Finset.prod_range_succ', mul_comm]
      congr 1
      · simp
      · exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
    rw [Function.iterate_succ_apply', ofAbs_deriv, coe_derivative, laurentDerivative_apply, ih,
      smul_smul, hprod, Nat.cast_succ, add_assoc m 1 n, add_comm (1 : ℤ) n]

variable [CharZero K]

/-- **The divided derivatives `(d/dt)ⁿ / n!` do not increase the Gauss norm**: they multiply
the coefficients by binomial coefficients. -/
theorem norm_coeff_genericTaylor_le (f : AmiceField K) (n : ℕ) :
    ‖PowerSeries.coeff n (genericTaylor (AmiceField K) f)‖ ≤ ‖f‖ := by
  refine norm_le_iff.2 fun m ↦ ?_
  obtain ⟨c, hc⟩ := Nat.factorial_coe_dvd_prod n (m + 1)
  have h := congr_arg (fun g : AmiceField K ↦ ((ofAbs g : AmiceRing K) : ℤ → K) m)
    (factorial_nsmul_coeff_genericTaylor f n)
  have hn (g : AmiceField K) : ofAbs (n ! • g) = n ! • (ofAbs g : AmiceRing K) :=
    map_nsmul (WithAbs.equiv _) _ g
  simp only [ofAbs_iterate_deriv_apply, hc, hn, mul_smul, natCast_zsmul] at h
  rw [nsmul_right_injective n.factorial_ne_zero h]
  exact (IsUltrametricDist.norm_zsmul_le _ _).trans (norm_ofAbs_apply_le f _)

/-- The derivation `d/dt` does not increase the Gauss norm. -/
theorem norm_deriv_le (f : AmiceField K) : ‖f′‖ ≤ ‖f‖ := by
  have h := factorial_nsmul_coeff_genericTaylor f 1
  rw [Nat.factorial_one, one_smul, Function.iterate_one] at h
  exact h ▸ norm_coeff_genericTaylor_le f 1

/-- The derivation `d/dt` of the Amice field is bounded. -/
theorem exists_norm_deriv_le : ∃ C, ∀ f : AmiceField K, ‖f′‖ ≤ C * ‖f‖ :=
  ⟨1, fun f ↦ (one_mul ‖f‖).symm ▸ norm_deriv_le f⟩

/-- **The unit object over the Amice field has bounded solutions.** -/
theorem hasBoundedSolutions_deriv :
    HasBoundedSolutions (AmiceField K)
      ((Differential.deriv : Derivation ℤ (AmiceField K) (AmiceField K)) :
        AmiceField K →+ AmiceField K) :=
  hasBoundedSolutions_deriv_iff.2 fun f ↦
    mem_boundedSeries.2 ⟨‖f‖, Set.forall_mem_range.2 (norm_coeff_genericTaylor_le f)⟩

/-! ### The logarithmic module -/

variable (K) in
/-- The element `t⁻¹` of the Amice field. -/
noncomputable def invT : AmiceField K :=
  toAbs _ (monomial (-1) 1)

omit [CharZero K] in
theorem ofAbs_invT : ofAbs (invT K) = monomial (-1) 1 :=
  (rfl)

omit [CharZero K] in
/-- `(d/dt)ⁿ t⁻¹ = (-1)ⁿ n! t⁻ⁿ⁻¹`. -/
theorem ofAbs_iterate_deriv_invT (n : ℕ) :
    ofAbs ((⇑(Differential.deriv : Derivation ℤ (AmiceField K) (AmiceField K)))^[n] (invT K)) =
      (monomial (-1 - n) ((-1) ^ n * (n ! : K)) : AmiceRing K) := by
  induction n with
  | zero => simp [ofAbs_invT]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ofAbs_deriv, ih, derivative_monomial, Nat.factorial_succ,
      zsmul_eq_mul]
    congr 1
    · push_cast; ring
    · push_cast; ring

omit [CharZero K] in
/-- The norm of `(d/dt)ⁿ t⁻¹` is `‖n!‖`. -/
theorem norm_iterate_deriv_invT (n : ℕ) :
    ‖(⇑(Differential.deriv : Derivation ℤ (AmiceField K) (AmiceField K)))^[n] (invT K)‖ =
      ‖(n ! : K)‖ := by
  rw [norm_eq_laurentGaussNorm, ofAbs_iterate_deriv_invT, coe_monomial,
    laurentGaussNorm_single zero_le_one]
  simp

variable (K) in
/-- The operator of the **logarithmic module** over the Amice field: the extension of the unit
object by itself on `E × E` with class `t⁻¹`. With `e₁ = (1, 0)` and `e₂ = (0, 1)` it satisfies
`D e₁ = 0` and `D e₂ = t⁻¹ e₁`. -/
noncomputable def logDifferential : AmiceField K × AmiceField K →+ AmiceField K × AmiceField K :=
  IsDifferentialModuleMap.extensionMap (R := AmiceField K)
    (Differential.deriv : Derivation ℤ (AmiceField K) (AmiceField K))
    (Differential.deriv : Derivation ℤ (AmiceField K) (AmiceField K))
    (LinearMap.mulLeft (AmiceField K) (invT K))

omit [CharZero K] in
@[simp]
theorem logDifferential_apply (x : AmiceField K × AmiceField K) :
    logDifferential K x = (x.1′ + invT K * x.2, x.2′) := by
  simp [logDifferential]

variable (K) in
omit [CharZero K] in
/-- The logarithmic module is a differential module. -/
theorem isDifferentialModuleMap_logDifferential :
    IsDifferentialModuleMap (AmiceField K) (logDifferential K) :=
  isDifferentialModuleMap_deriv.extension isDifferentialModuleMap_deriv _

omit [CharZero K] in
/-- The iterated derivatives of the vector `e₂` of the logarithmic module are those of `t⁻¹`. -/
theorem iterate_logDifferential_zero_one (n : ℕ) :
    (logDifferential K)^[n + 1] (0, 1) =
      ((⇑(Differential.deriv : Derivation ℤ (AmiceField K) (AmiceField K)))^[n] (invT K), 0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [Function.iterate_succ_apply']

/-- The coefficients of the value at `e₂` of a solution of the logarithmic module with initial value
`x` at `e₁` are `± x t⁻ⁿ / n` for `n ≥ 1`, so their norms are `‖x‖ / ‖n‖`. -/
theorem norm_coeff_mul_norm_natCast_of_mem_genericSolutions
    {S : Submodule (AmiceField K) (PowerSeries (AmiceField K))}
    {f : AmiceField K × AmiceField K →ₛₗ[genericTaylor (AmiceField K)] PowerSeries (AmiceField K)}
    (hf : f ∈ genericSolutions S (logDifferential K)) (n : ℕ) :
    ‖PowerSeries.coeff (n + 1) (f (0, 1))‖ * ‖((n + 1 : ℕ) : K)‖ =
      ‖PowerSeries.constantCoeff (f (1, 0))‖ := by
  have h := factorial_nsmul_coeff_apply_of_mem_genericSolutions hf (0, 1) (n + 1)
  have hv (y : AmiceField K) : ((y, 0) : AmiceField K × AmiceField K) = y • (1, 0) := by simp
  rw [iterate_logDifferential_zero_one, hv, LinearMap.map_smulₛₗ, smul_eq_mul, map_mul,
    constantCoeff_genericTaylor, nsmul_eq_mul] at h
  have h' := congr_arg norm h
  rw [norm_mul, norm_mul, norm_natCast, norm_iterate_deriv_invT, Nat.factorial_succ, Nat.cast_mul,
    norm_mul, mul_right_comm, mul_comm ‖(n ! : K)‖] at h'
  rw [mul_comm]
  exact mul_right_cancel₀ (norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 n.factorial_ne_zero)) h'

/-- The value at `e₁` of a solution of the logarithmic module is constant. -/
theorem apply_one_zero_of_mem_genericSolutions
    {S : Submodule (AmiceField K) (PowerSeries (AmiceField K))}
    {f : AmiceField K × AmiceField K →ₛₗ[genericTaylor (AmiceField K)] PowerSeries (AmiceField K)}
    (hf : f ∈ genericSolutions S (logDifferential K)) :
    f (1, 0) = PowerSeries.C (PowerSeries.constantCoeff (f (1, 0))) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have h := factorial_nsmul_coeff_apply_of_mem_genericSolutions hf (1, 0) (n + 1)
    rw [Function.iterate_succ_apply, show logDifferential K (1, 0) = 0 by simp,
      iterate_map_zero, map_zero, map_zero] at h
    rw [PowerSeries.coeff_C, ite_eq_right n.succ_ne_zero]
    simpa [Nat.factorial_ne_zero] using h

variable (K) in
/-- **Every solution of the logarithmic module converges on the open unit disc.** -/
theorem openDiscSolutions_logDifferential :
    openDiscSolutions (AmiceField K) (logDifferential K) =
      genericSolutions ⊤ (logDifferential K) := by
  refine (genericSolutions_mono le_top).antisymm fun f hf ↦
    mem_genericSolutions_iff_top.2 ⟨hf, fun v ↦ mem_openDiscSeries.2 ?_⟩
  have hτ (a : AmiceField K) : (genericTaylor (AmiceField K) a).OnOpenDisc 1 :=
    PowerSeries.onOpenDisc_of_bddAbove_norm_coeff
      ⟨‖a‖, Set.forall_mem_range.2 (norm_coeff_genericTaylor_le a)⟩
  have h₂ : (f (0, 1)).OnOpenDisc 1 :=
    PowerSeries.onOpenDisc_one_of_norm_coeff_le_norm_mul (PowerSeries.constantCoeff (f (1, 0)))
      fun n hn ↦ by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        have hn' : ‖((n + 1 : ℕ) : K)‖ ≠ 0 := norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 hn)
        rw [norm_mul, norm_inv, norm_natCast,
          ← norm_coeff_mul_norm_natCast_of_mem_genericSolutions hf n, mul_inv_cancel_right₀ hn']
  have hv : v = v.1 • ((1, 0) : AmiceField K × AmiceField K) + v.2 • (0, 1) := by ext <;> simp
  rw [hv, map_add, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, smul_eq_mul, smul_eq_mul,
    apply_one_zero_of_mem_genericSolutions hf]
  exact ((hτ _).mul (PowerSeries.onOpenDisc_C _)).add ((hτ _).mul h₂)

/-- Every bounded solution of the logarithmic module has initial value zero at `e₁`, if some
positive integer has norm less than one in `K`. -/
private theorem constantCoeff_apply_one_zero_of_mem_boundedSolutions {q : ℕ} (hq₀ : q ≠ 0)
    (hq₁ : ‖(q : K)‖ < 1)
    {f : AmiceField K × AmiceField K →ₛₗ[genericTaylor (AmiceField K)] PowerSeries (AmiceField K)}
    (hf : f ∈ boundedSolutions (AmiceField K) (logDifferential K)) :
    PowerSeries.constantCoeff (f (1, 0)) = 0 := by
  obtain ⟨C, hC⟩ := mem_boundedSeries.1 (mem_genericSolutions.1 hf (0, 1)).1
  have hbound (n : ℕ) :
      ‖PowerSeries.constantCoeff (f (1, 0))‖ ≤ C * ‖((n + 1 : ℕ) : K)‖ := by
    rw [← norm_coeff_mul_norm_natCast_of_mem_genericSolutions hf n]
    exact mul_le_mul_of_nonneg_right (hC ⟨n + 1, rfl⟩) (norm_nonneg _)
  have hlim : Filter.Tendsto (fun k : ℕ ↦ C * ‖(q : K)‖ ^ k) Filter.atTop (nhds (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq₁).const_mul C
  rw [mul_zero] at hlim
  refine norm_le_zero_iff.1 (ge_of_tendsto' hlim fun k ↦ ?_)
  have h := hbound (q ^ k - 1)
  rwa [Nat.sub_add_cancel (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hq₀)), Nat.cast_pow,
    norm_pow] at h

/-- **The kernel of the bounded solutions of the logarithmic module is the line spanned by `e₁`**,
the pairs with second coordinate zero, if some positive integer has norm less than one in `K`: the
solution `log t` is unbounded. -/
theorem boundedKernel_logDifferential {q : ℕ} (hq₀ : q ≠ 0) (hq₁ : ‖(q : K)‖ < 1) :
    boundedKernel (AmiceField K) (logDifferential K) =
      LinearMap.ker (LinearMap.snd (AmiceField K) (AmiceField K) (AmiceField K)) := by
  refine le_antisymm (isDifferentialModuleMap_deriv.boundedKernel_le_ker hasBoundedSolutions_deriv
    fun x ↦ by simp) ?_
  rintro ⟨a, b⟩ (rfl : b = 0)
  have ha : ((a, 0) : AmiceField K × AmiceField K) = a • (1, 0) := by simp
  rw [ha]
  refine Submodule.smul_mem _ a (mem_boundedKernel.2 fun f hf ↦ ?_)
  rw [apply_one_zero_of_mem_genericSolutions hf,
    constantCoeff_apply_one_zero_of_mem_boundedSolutions hq₀ hq₁ hf, map_zero]

variable (K) in
/-- The logarithmic module has an unbounded generic solution, if some positive integer has norm less
than one in `K`. -/
theorem not_hasBoundedSolutions_logDifferential {q : ℕ} (hq₀ : q ≠ 0) (hq₁ : ‖(q : K)‖ < 1) :
    ¬ HasBoundedSolutions (AmiceField K) (logDifferential K) := by
  intro h
  have hker := (isDifferentialModuleMap_logDifferential K).boundedKernel_eq_bot h
  rw [boundedKernel_logDifferential hq₀ hq₁] at hker
  have h₁ : ((1, 0) : AmiceField K × AmiceField K) ∈
      LinearMap.ker (LinearMap.snd (AmiceField K) (AmiceField K) (AmiceField K)) := by simp
  simp [hker] at h₁

variable (K) in
/-- The maximally bounded quotient of the logarithmic module has rank one, if some positive integer
has norm less than one in `K`. -/
theorem finrank_quotient_boundedKernel_logDifferential {q : ℕ} (hq₀ : q ≠ 0)
    (hq₁ : ‖(q : K)‖ < 1) :
    finrank (AmiceField K) ((AmiceField K × AmiceField K) ⧸
      boundedKernel (AmiceField K) (logDifferential K)) = 1 := by
  rw [boundedKernel_logDifferential hq₀ hq₁,
    ((LinearMap.snd (AmiceField K) (AmiceField K) (AmiceField K)).quotKerEquivOfSurjective
      LinearMap.snd_surjective).finrank_eq, finrank_self]

end AmiceField

end TauCeti
