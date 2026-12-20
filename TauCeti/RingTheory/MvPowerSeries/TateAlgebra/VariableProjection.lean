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
restricts the formal operations `MvPowerSeries.restrictSupport`, `MvPowerSeries.varTrunc` and
`MvPowerSeries.varCoeff` to the ring `R{X/c}` of restricted series.

The **restriction of the support to a set `S` of exponents**,
`TauCeti.MvPowerSeries.restrictedRestrictSupport S`, keeps the monomials of a series whose
exponents lie in `S`. It is a continuous linear map of norm at most one, and restricting to `T` and
then to `S` restricts to `S ∩ T`. The **truncation below degree `k` in `Xᵢ`**,
`TauCeti.MvPowerSeries.restrictedVarTrunc i k`, is the case of the exponents in which `Xᵢ` has
exponent less than `k`, so it is an idempotent of norm at most one. The **coefficient of `Xᵢᵐ`**,
`TauCeti.MvPowerSeries.restrictedVarCoeff i m`, is the restricted series `fₘ` not involving `Xᵢ`
with `f = ∑ₘ fₘ Xᵢᵐ` coefficientwise; its norm is at most `cᵢ⁻ᵐ ‖f‖`, and the truncation is the
finite sum `∑_{m < k} fₘ Xᵢᵐ`. Unlike `TauCeti.MvPowerSeries.restrictedSplitEquiv`, which writes a
series as a power series in `Xᵢ` over the restricted series in the other variables, these maps
stay inside `R{X/c}`.

## Main definitions

* `TauCeti.MvPowerSeries.restrictedRestrictSupport`: the restriction of the support to a set of
  exponents.
* `TauCeti.MvPowerSeries.restrictedVarTrunc`: the truncation below degree `k` in `Xᵢ`.
* `TauCeti.MvPowerSeries.restrictedVarCoeff`: the coefficient of `Xᵢᵐ`, a restricted series not
  involving `Xᵢ`.

## Main results

* `TauCeti.MvPowerSeries.norm_restrictedRestrictSupport_le`,
  `TauCeti.MvPowerSeries.restrictedRestrictSupport_restrictedRestrictSupport`: the restriction of
  the support has norm at most one, and restrictions compose by intersecting the sets.
* `TauCeti.MvPowerSeries.restrictedRestrictSupport_eq_zero_iff`: the kernel of the restriction to
  `S` consists of the series with no monomial whose exponent lies in `S`.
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

section RestrictSupport

variable [IsUltrametricDist R]

/-- The monomials of a restricted series whose exponents lie in `S` form a restricted series. -/
private theorem isRestricted_restrictSupport (S : Set (σ →₀ ℕ))
    (f : IsRestricted.subring (R := R) c) :
    IsRestricted c (restrictSupport S (f : _root_.MvPowerSeries σ R)) :=
  IsRestricted.of_norm_coeff_le (C := 1) f.property fun t ↦ by
    classical
    rw [coeff_restrictSupport, one_mul]
    split_ifs <;> simp

variable [∀ i, Fact (0 < c i)]

/-- Restricting the support does not increase the Gauss norm. -/
private theorem norm_restrictSupport_le (S : Set (σ →₀ ℕ)) (f : IsRestricted.subring (R := R) c) :
    ‖(⟨_, isRestricted_restrictSupport S f⟩ : IsRestricted.subring (R := R) c)‖ ≤ ‖f‖ :=
  norm_le_iff.2 fun t ↦ by
    classical
    rw [coeff_restrictSupport]
    split_ifs
    · exact norm_coeff_mul_prod_le f t
    · simp

/-- The **restriction of the support to `S`**: the continuous linear projection of `R{X/c}`
keeping the monomials whose exponents lie in `S`, the restriction of
`MvPowerSeries.restrictSupport S`. It has norm at most one
(`TauCeti.MvPowerSeries.norm_restrictedRestrictSupport_le`). -/
noncomputable def restrictedRestrictSupport (S : Set (σ →₀ ℕ)) :
    IsRestricted.subring (R := R) c →L[R] IsRestricted.subring (R := R) c :=
  LinearMap.mkContinuous
    { toFun f := ⟨_, isRestricted_restrictSupport S f⟩
      map_add' f g := Subtype.ext (map_add (restrictSupport S) (f : _root_.MvPowerSeries σ R) g)
      map_smul' a f := Subtype.ext <| by
        simp only [coe_smul_isRestrictedSubring, map_smul, RingHom.id_apply] }
    1 fun f ↦ (one_mul ‖f‖).symm ▸ norm_restrictSupport_le S f

/-- The restriction of the support of a restricted series is the formal one. -/
@[simp]
theorem coe_restrictedRestrictSupport (S : Set (σ →₀ ℕ)) (f : IsRestricted.subring (R := R) c) :
    (restrictedRestrictSupport S f : _root_.MvPowerSeries σ R) = restrictSupport S f :=
  (rfl)

/-- The coefficients of the restriction of the support to `S`. -/
theorem coeff_restrictedRestrictSupport (S : Set (σ →₀ ℕ)) (f : IsRestricted.subring (R := R) c)
    (t : σ →₀ ℕ) [Decidable (t ∈ S)] :
    coeff t (restrictedRestrictSupport S f : _root_.MvPowerSeries σ R) =
      if t ∈ S then coeff t (f : _root_.MvPowerSeries σ R) else 0 :=
  coeff_restrictSupport S _ t

/-- Restricting the support does not increase norms. -/
theorem norm_restrictedRestrictSupport_le (S : Set (σ →₀ ℕ))
    (f : IsRestricted.subring (R := R) c) :
    ‖restrictedRestrictSupport S f‖ ≤ ‖f‖ :=
  norm_restrictSupport_le S f

/-- Restricting the support to `T` and then to `S` restricts it to `S ∩ T`. -/
@[simp]
theorem restrictedRestrictSupport_restrictedRestrictSupport (S T : Set (σ →₀ ℕ))
    (f : IsRestricted.subring (R := R) c) :
    restrictedRestrictSupport S (restrictedRestrictSupport T f) =
      restrictedRestrictSupport (S ∩ T) f :=
  Subtype.ext <| by simp

/-- The kernel of the restriction of the support to `S`: it vanishes exactly on the series with
no monomial whose exponent lies in `S`. -/
theorem restrictedRestrictSupport_eq_zero_iff {S : Set (σ →₀ ℕ)}
    {f : IsRestricted.subring (R := R) c} :
    restrictedRestrictSupport S f = 0 ↔ ∀ t ∈ S, coeff t (f : _root_.MvPowerSeries σ R) = 0 := by
  rw [← ZeroMemClass.coe_eq_zero, coe_restrictedRestrictSupport, restrictSupport_eq_zero_iff]

end RestrictSupport

section VarTrunc

variable [IsUltrametricDist R] [∀ i, Fact (0 < c i)]

/-- The **truncation below degree `k` in `Xᵢ`**: the continuous linear projection of `R{X/c}`
keeping the monomials in which `Xᵢ` has exponent less than `k`, the restriction of
`MvPowerSeries.varTrunc i k`. It is the restriction of the support to these exponents, so it has
norm at most one (`TauCeti.MvPowerSeries.norm_restrictedVarTrunc_le`). -/
noncomputable def restrictedVarTrunc (i : σ) (k : ℕ) :
    IsRestricted.subring (R := R) c →L[R] IsRestricted.subring (R := R) c :=
  restrictedRestrictSupport {t | t i < k}

/-- The truncation below degree `k` in `Xᵢ` is the formal truncation. -/
@[simp]
theorem coe_restrictedVarTrunc (i : σ) (k : ℕ) (f : IsRestricted.subring (R := R) c) :
    (restrictedVarTrunc i k f : _root_.MvPowerSeries σ R) = varTrunc i k f := by
  rw [varTrunc_eq_restrictSupport]
  exact coe_restrictedRestrictSupport _ f

/-- The coefficients of the truncation below degree `k` in `Xᵢ`. -/
theorem coeff_restrictedVarTrunc (i : σ) (k : ℕ) (f : IsRestricted.subring (R := R) c)
    (t : σ →₀ ℕ) :
    coeff t (restrictedVarTrunc i k f : _root_.MvPowerSeries σ R) =
      if t i < k then coeff t (f : _root_.MvPowerSeries σ R) else 0 := by
  rw [coe_restrictedVarTrunc, coeff_varTrunc]

/-- The truncation below degree `k` in `Xᵢ` does not increase norms. -/
theorem norm_restrictedVarTrunc_le (i : σ) (k : ℕ) (f : IsRestricted.subring (R := R) c) :
    ‖restrictedVarTrunc i k f‖ ≤ ‖f‖ :=
  norm_restrictedRestrictSupport_le _ f

/-- Truncating twice in the same variable is truncating once, at the smaller degree. -/
@[simp]
theorem restrictedVarTrunc_restrictedVarTrunc (i : σ) (k l : ℕ)
    (f : IsRestricted.subring (R := R) c) :
    restrictedVarTrunc i k (restrictedVarTrunc i l f) = restrictedVarTrunc i (min k l) f :=
  Subtype.ext <| by simp only [coe_restrictedVarTrunc, varTrunc_varTrunc]

/-- The kernel of the truncation below degree `k` in `Xᵢ`: it vanishes exactly on the series with
no monomial in which `Xᵢ` has exponent less than `k`. -/
theorem restrictedVarTrunc_eq_zero_iff {i : σ} {k : ℕ} {f : IsRestricted.subring (R := R) c} :
    restrictedVarTrunc i k f = 0 ↔
      ∀ t : σ →₀ ℕ, t i < k → coeff t (f : _root_.MvPowerSeries σ R) = 0 := by
  rw [← ZeroMemClass.coe_eq_zero, coe_restrictedVarTrunc, varTrunc_eq_zero_iff]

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

/-- **The truncation is a polynomial in `Xᵢ`**: `f_{<k} = ∑_{m < k} fₘ Xᵢᵐ`. -/
theorem restrictedVarTrunc_eq_sum (i : σ) (k : ℕ) (f : IsRestricted.subring (R := R) c) :
    restrictedVarTrunc i k f = ∑ m ∈ Finset.range k,
      restrictedVarCoeff i m f * ⟨X i, isRestricted_monomial c (single i 1) 1⟩ ^ m :=
  Subtype.ext <| by
    rw [coe_restrictedVarTrunc, varTrunc_eq_sum, AddSubmonoidClass.coe_finsetSum]
    rfl

end VarCoeff

end TauCeti.MvPowerSeries
