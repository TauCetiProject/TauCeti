/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.MvPowerSeries.VariableProjection

/-!
# Splitting restricted power series along the exponent of one variable

Let `R` be an ultrametric normed commutative ring and `c` a positive polyradius. This file
restricts the formal operations `MvPowerSeries.varTrunc` and `MvPowerSeries.varCoeff` to the ring
`R{X/c}` of restricted series.

The **truncation below degree `k` in `Xᵢ`**, `TauCeti.MvPowerSeries.restrictedVarTrunc i k`, keeps
the monomials of a series in which `Xᵢ` has exponent less than `k`. It is an idempotent continuous
linear map of norm at most one. The **coefficient of `Xᵢᵐ`**,
`TauCeti.MvPowerSeries.restrictedVarCoeff i m`, is the restricted series `fₘ` not involving `Xᵢ`
with `f = ∑ₘ fₘ Xᵢᵐ` coefficientwise; its norm is at most `cᵢ⁻ᵐ ‖f‖`, and the truncation is the
finite sum `∑_{m < k} fₘ Xᵢᵐ`. Unlike `TauCeti.MvPowerSeries.restrictedSplitEquiv`, which writes a
series as a power series in `Xᵢ` over the restricted series in the other variables, these maps
stay inside `R{X/c}`.

## Main definitions

* `TauCeti.MvPowerSeries.restrictedVarTrunc`: the truncation below degree `k` in `Xᵢ`.
* `TauCeti.MvPowerSeries.restrictedVarCoeff`: the coefficient of `Xᵢᵐ`, a restricted series not
  involving `Xᵢ`.

## Main results

* `TauCeti.MvPowerSeries.norm_restrictedVarTrunc_le`,
  `TauCeti.MvPowerSeries.restrictedVarTrunc_restrictedVarTrunc`: the truncation is an idempotent
  of norm at most one.
* `TauCeti.MvPowerSeries.restrictedVarTrunc_eq_zero_iff`: the kernel of the truncation consists
  of the series with no monomial of degree less than `k` in `Xᵢ`.
* `TauCeti.MvPowerSeries.norm_restrictedVarCoeff_le`: `‖fₘ‖ ≤ cᵢ⁻ᵐ ‖f‖`.
* `TauCeti.MvPowerSeries.restrictedVarTrunc_eq_sum`: the truncation is `∑_{m < k} fₘ Xᵢᵐ`.
-/

public section

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries Finsupp

variable {σ R : Type*} [NormedCommRing R] {c : σ → ℝ}

section VarTrunc

variable [IsUltrametricDist R]

/-- The monomials of a restricted series in which `Xᵢ` has exponent less than `k` form a
restricted series. -/
private theorem isRestricted_varTrunc (i : σ) (k : ℕ) (f : IsRestricted.subring (R := R) c) :
    IsRestricted c (varTrunc i k (f : _root_.MvPowerSeries σ R)) :=
  IsRestricted.of_norm_coeff_le (C := 1) f.property fun t ↦ by
    rw [coeff_varTrunc, one_mul]
    split_ifs <;> simp

variable [∀ i, Fact (0 < c i)]

/-- Truncation in one variable does not increase the Gauss norm. -/
private theorem norm_varTrunc_le (i : σ) (k : ℕ) (f : IsRestricted.subring (R := R) c) :
    ‖(⟨_, isRestricted_varTrunc i k f⟩ : IsRestricted.subring (R := R) c)‖ ≤ ‖f‖ :=
  norm_le_iff.2 fun t ↦ by
    rw [coeff_varTrunc]
    split_ifs
    · exact norm_coeff_mul_prod_le f t
    · simp

/-- The **truncation below degree `k` in `Xᵢ`**: the continuous linear projection of `R{X/c}`
keeping the monomials in which `Xᵢ` has exponent less than `k`, the restriction of
`MvPowerSeries.varTrunc i k`. It has norm at most one
(`TauCeti.MvPowerSeries.norm_restrictedVarTrunc_le`). -/
noncomputable def restrictedVarTrunc (i : σ) (k : ℕ) :
    IsRestricted.subring (R := R) c →L[R] IsRestricted.subring (R := R) c :=
  LinearMap.mkContinuous
    { toFun f := ⟨_, isRestricted_varTrunc i k f⟩
      map_add' f g := Subtype.ext (map_add (varTrunc i k) (f : _root_.MvPowerSeries σ R) g)
      map_smul' a f := Subtype.ext <| by
        simp only [coe_smul_isRestrictedSubring, map_smul, RingHom.id_apply] }
    1 fun f ↦ (one_mul ‖f‖).symm ▸ norm_varTrunc_le i k f

/-- The truncation below degree `k` in `Xᵢ` is the formal truncation. -/
@[simp]
theorem coe_restrictedVarTrunc (i : σ) (k : ℕ) (f : IsRestricted.subring (R := R) c) :
    (restrictedVarTrunc i k f : _root_.MvPowerSeries σ R) = varTrunc i k f :=
  (rfl)

/-- The coefficients of the truncation below degree `k` in `Xᵢ`. -/
theorem coeff_restrictedVarTrunc (i : σ) (k : ℕ) (f : IsRestricted.subring (R := R) c)
    (t : σ →₀ ℕ) :
    coeff t (restrictedVarTrunc i k f : _root_.MvPowerSeries σ R) =
      if t i < k then coeff t (f : _root_.MvPowerSeries σ R) else 0 :=
  coeff_varTrunc i k _ t

/-- The truncation below degree `k` in `Xᵢ` does not increase norms. -/
theorem norm_restrictedVarTrunc_le (i : σ) (k : ℕ) (f : IsRestricted.subring (R := R) c) :
    ‖restrictedVarTrunc i k f‖ ≤ ‖f‖ :=
  norm_varTrunc_le i k f

/-- Truncating twice in the same variable is truncating once, at the smaller degree. -/
@[simp]
theorem restrictedVarTrunc_restrictedVarTrunc (i : σ) (k l : ℕ)
    (f : IsRestricted.subring (R := R) c) :
    restrictedVarTrunc i k (restrictedVarTrunc i l f) = restrictedVarTrunc i (min k l) f :=
  Subtype.ext <| MvPowerSeries.ext fun t ↦ by
    simp only [coeff_restrictedVarTrunc, lt_min_iff]
    split_ifs <;> simp_all

/-- The kernel of the truncation below degree `k` in `Xᵢ`: it vanishes exactly on the series with
no monomial in which `Xᵢ` has exponent less than `k`. -/
theorem restrictedVarTrunc_eq_zero_iff {i : σ} {k : ℕ} {f : IsRestricted.subring (R := R) c} :
    restrictedVarTrunc i k f = 0 ↔
      ∀ t : σ →₀ ℕ, t i < k → coeff t (f : _root_.MvPowerSeries σ R) = 0 := by
  rw [← ZeroMemClass.coe_eq_zero, MvPowerSeries.ext_iff]
  refine forall_congr' fun t ↦ ?_
  rw [coeff_restrictedVarTrunc, map_zero]
  split_ifs with h <;> simp [h]

end VarTrunc

section VarCoeff

variable [IsUltrametricDist R] [∀ i, Fact (0 < c i)]

/-- The series of the coefficients of `Xᵢᵐ` in `f` is restricted: its weighted coefficient at an
exponent `t` with `tᵢ = 0` is `cᵢ⁻ᵐ` times the weighted coefficient of `f` at `t + m eᵢ`. -/
private theorem isRestricted_varCoeff (i : σ) (m : ℕ) (f : IsRestricted.subring (R := R) c) :
    IsRestricted c (varCoeff i m (f : _root_.MvPowerSeries σ R)) := by
  have hc : 0 < c i ^ m := pow_pos Fact.out m
  have hf := ((f.property.comp (add_left_injective (single i m)).tendsto_cofinite).const_mul
    (c i ^ m)⁻¹)
  rw [mul_zero] at hf
  refine squeeze_zero (fun t ↦ mul_nonneg (norm_nonneg _) (prod_pow_pos t).le) (fun t ↦ ?_) hf
  rw [coeff_varCoeff, Function.comp_apply, prod_pow_add, prod_pow_single]
  split_ifs
  · exact le_of_eq (by field_simp)
  · simpa using mul_nonneg (inv_nonneg.2 hc.le)
      (mul_nonneg (norm_nonneg _) (mul_nonneg (prod_pow_pos _).le hc.le))

/-- The coefficients of `Xᵢᵐ` have norm at most `cᵢ⁻ᵐ ‖f‖`. -/
private theorem norm_varCoeff_le (i : σ) (m : ℕ) (f : IsRestricted.subring (R := R) c) :
    ‖(⟨_, isRestricted_varCoeff i m f⟩ : IsRestricted.subring (R := R) c)‖ ≤
      (c i ^ m)⁻¹ * ‖f‖ := by
  have hc : 0 < c i ^ m := pow_pos Fact.out m
  refine norm_le_iff.2 fun t ↦ ?_
  rw [coeff_varCoeff]
  split_ifs
  · have := norm_coeff_mul_prod_le f (t + single i m)
    rwa [prod_pow_add, prod_pow_single, ← mul_assoc, ← le_div_iff₀ hc, div_eq_inv_mul] at this
  · simpa using mul_nonneg (inv_nonneg.2 hc.le) (norm_nonneg f)

/-- The **coefficient of `Xᵢᵐ`** of a restricted series `f`: the restricted series `fₘ` not
involving `Xᵢ` with `[Xᵗ] fₘ = [X^(t + m eᵢ)] f` when `tᵢ = 0`, so that `f = ∑ₘ fₘ Xᵢᵐ`
coefficientwise, the restriction of `MvPowerSeries.varCoeff i m`. It is a continuous linear map of
norm at most `cᵢ⁻ᵐ` (`TauCeti.MvPowerSeries.norm_restrictedVarCoeff_le`). -/
noncomputable def restrictedVarCoeff (i : σ) (m : ℕ) :
    IsRestricted.subring (R := R) c →L[R] IsRestricted.subring (R := R) c :=
  LinearMap.mkContinuous
    { toFun f := ⟨_, isRestricted_varCoeff i m f⟩
      map_add' f g := Subtype.ext (map_add (varCoeff i m) (f : _root_.MvPowerSeries σ R) g)
      map_smul' a f := Subtype.ext <| by
        simp only [coe_smul_isRestrictedSubring, map_smul, RingHom.id_apply] }
    (c i ^ m)⁻¹ (norm_varCoeff_le i m)

/-- The coefficient of `Xᵢᵐ` of a restricted series is the formal one. -/
@[simp]
theorem coe_restrictedVarCoeff (i : σ) (m : ℕ) (f : IsRestricted.subring (R := R) c) :
    (restrictedVarCoeff i m f : _root_.MvPowerSeries σ R) = varCoeff i m f :=
  (rfl)

/-- The coefficients of the coefficient of `Xᵢᵐ`. -/
theorem coeff_restrictedVarCoeff (i : σ) (m : ℕ) (f : IsRestricted.subring (R := R) c)
    (t : σ →₀ ℕ) :
    coeff t (restrictedVarCoeff i m f : _root_.MvPowerSeries σ R) =
      if t i = 0 then coeff (t + single i m) (f : _root_.MvPowerSeries σ R) else 0 :=
  coeff_varCoeff i m _ t

/-- The coefficient of `Xᵢᵐ` has norm at most `cᵢ⁻ᵐ ‖f‖`. -/
theorem norm_restrictedVarCoeff_le (i : σ) (m : ℕ) (f : IsRestricted.subring (R := R) c) :
    ‖restrictedVarCoeff i m f‖ ≤ (c i ^ m)⁻¹ * ‖f‖ :=
  norm_varCoeff_le i m f

/-- The monomials of `fₘ Xᵢᵐ` are the monomials of `f` in which `Xᵢ` has exponent `m`. -/
theorem coeff_restrictedVarCoeff_mul_X_pow (i : σ) (m : ℕ) (f : IsRestricted.subring (R := R) c)
    (t : σ →₀ ℕ) :
    coeff t ((restrictedVarCoeff i m f *
        ⟨X i, isRestricted_monomial c (single i 1) 1⟩ ^ m : IsRestricted.subring (R := R) c) :
          _root_.MvPowerSeries σ R) =
      if t i = m then coeff t (f : _root_.MvPowerSeries σ R) else 0 := by
  rw [Subring.coe_mul, SubmonoidClass.coe_pow, mul_comm, X_pow_eq, coeff_monomial_mul, one_mul]
  split_ifs with h h' h'
  · simp [h', tsub_add_cancel_of_le h]
  · have := single_le_iff.mp h
    rw [coeff_restrictedVarCoeff]
    exact ite_eq_right_iff.mpr fun h'' ↦ absurd h'' (by rw [tsub_apply, single_eq_same]; omega)
  · exact absurd (single_le_iff.mpr h'.ge) h
  · rfl

/-- **The truncation is a polynomial in `Xᵢ`**: `f_{<k} = ∑_{m < k} fₘ Xᵢᵐ`. -/
theorem restrictedVarTrunc_eq_sum (i : σ) (k : ℕ) (f : IsRestricted.subring (R := R) c) :
    restrictedVarTrunc i k f = ∑ m ∈ Finset.range k,
      restrictedVarCoeff i m f * ⟨X i, isRestricted_monomial c (single i 1) 1⟩ ^ m :=
  Subtype.ext <| MvPowerSeries.ext fun t ↦ by
    rw [coeff_restrictedVarTrunc, AddSubmonoidClass.coe_finsetSum, map_sum]
    simp_rw [coeff_restrictedVarCoeff_mul_X_pow]
    simp only [Finset.sum_ite_eq, Finset.mem_range]

end VarCoeff

end TauCeti.MvPowerSeries
