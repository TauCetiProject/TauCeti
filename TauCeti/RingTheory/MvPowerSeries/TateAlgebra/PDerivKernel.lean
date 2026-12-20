/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Derivative
import TauCeti.RingTheory.Derivation.Basic

/-!
# Kernels of iterated partial derivatives of restricted power series

Let `R` be an ultrametric normed commutative ring and `c` a positive polyradius. This file splits
the ring `R{X/c}` of restricted series along the exponent of one variable `Xᵢ`, and identifies the
kernel of the iterated partial derivative `∂ᵢᵏ`.

The **truncation below degree `k` in `Xᵢ`**, `TauCeti.MvPowerSeries.restrictedVarTrunc i k`, keeps
the monomials of a series in which `Xᵢ` has exponent less than `k`. It is an idempotent continuous
linear map of norm at most one. The **coefficient of `Xᵢᵐ`**,
`TauCeti.MvPowerSeries.restrictedVarCoeff i m`, is the restricted series `fₘ` not involving `Xᵢ`
with `f = ∑ₘ fₘ Xᵢᵐ` coefficientwise; its norm is at most `cᵢ⁻ᵐ ‖f‖`, and the truncation is the
finite sum `∑_{m < k} fₘ Xᵢᵐ`. Unlike `TauCeti.MvPowerSeries.restrictedSplitEquiv`, which writes a
series as a power series in `Xᵢ` over the restricted series in the other variables, these maps
stay inside `R{X/c}`, where the functions on the residue discs live.

Over a ring without additive torsion, such as a Banach algebra over a `p`-adic field,
`∂ᵢᵏ f = 0` exactly when the truncation fixes `f`, that is, exactly when `f` is a polynomial of
degree less than `k` in `Xᵢ` whose coefficients are restricted series not involving `Xᵢ`. The
kernel of `∂ᵢᵏ` is thus the image of a norm-one projection, and `∂ᵢᵏ` is injective on the
complementary closed subspace, the kernel of the truncation, spanned by the monomials of degree at
least `k` in `Xᵢ`.

A function analytic on a finite union of residue discs is a family `(f_D)_D` of restricted series,
`f_D` written in the coordinate `w` of the chart `z = s(D) + π w` of `D`, and a polynomial in `wᵢ`
of degree less than `k` is a polynomial in `zᵢ` of the same degree. Applied to each `f_D`, the
results here say that the kernel of `∂ᵢᵏ` on such functions consists of the functions that are
locally polynomial of degree less than `k` in the `i`-th coordinate. For an analytic weight of
classical shape `n` in the `i`-th coordinate, `∂ᵢⁿ⁺¹` is the partial theta operator
(`TauCeti.MvPowerSeries.AnalyticWeight.iterate_restrictedPDeriv_automorphyFactor_discSlash`), and
its kernel is the space of functions locally polynomial of degree at most `n`.

## Main definitions

* `TauCeti.MvPowerSeries.restrictedVarTrunc`: the truncation below degree `k` in `Xᵢ`.
* `TauCeti.MvPowerSeries.restrictedVarCoeff`: the coefficient of `Xᵢᵐ`, a restricted series not
  involving `Xᵢ`.

## Main results

* `TauCeti.MvPowerSeries.norm_restrictedVarTrunc_le`,
  `TauCeti.MvPowerSeries.restrictedVarTrunc_restrictedVarTrunc`: the truncation is an idempotent
  of norm at most one.
* `TauCeti.MvPowerSeries.restrictedVarTrunc_eq_sum`: the truncation is `∑_{m < k} fₘ Xᵢᵐ`.
* `TauCeti.MvPowerSeries.restrictedVarTrunc_eq_self_iff`: the truncation fixes exactly the kernel
  of `∂ᵢᵏ`.
* `TauCeti.MvPowerSeries.injOn_iterate_restrictedPDeriv`: `∂ᵢᵏ` is injective
  on the kernel of the truncation.
* `TauCeti.MvPowerSeries.iterate_restrictedPDeriv_eq_zero_iff_exists_sum`: `∂ᵢᵏ f = 0` exactly
  when `f` is a polynomial of degree less than `k` in `Xᵢ` with coefficients killed by `∂ᵢ`.

## References

* K. Buzzard, *On p-adic families of automorphic forms*, in *Modular curves and abelian
  varieties*, Progr. Math. 224 (2004), 23–44, §7.
-/

public section

namespace MvPowerSeries

open Finsupp

variable {σ R : Type*} [Semiring R]

/-- The formal series of the monomials of `f` in which `Xᵢ` has exponent less than `k`. -/
private def varTruncSeries (i : σ) (k : ℕ) (f : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun t ↦ if t i < k then coeff t f else 0

private theorem coeff_varTruncSeries (i : σ) (k : ℕ) (f : MvPowerSeries σ R) (t : σ →₀ ℕ) :
    coeff t (varTruncSeries i k f) = if t i < k then coeff t f else 0 :=
  coeff_apply _ t

/-- The formal series `fₘ` of the coefficients of `Xᵢᵐ` in `f`, as a series not involving
`Xᵢ`. -/
private noncomputable def varCoeffSeries (i : σ) (m : ℕ) (f : MvPowerSeries σ R) :
    MvPowerSeries σ R :=
  fun t ↦ if t i = 0 then coeff (t + single i m) f else 0

private theorem coeff_varCoeffSeries (i : σ) (m : ℕ) (f : MvPowerSeries σ R) (t : σ →₀ ℕ) :
    coeff t (varCoeffSeries i m f) = if t i = 0 then coeff (t + single i m) f else 0 :=
  coeff_apply _ t

end MvPowerSeries

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries Finsupp

variable {σ R : Type*} [NormedCommRing R] {c : σ → ℝ}

section VarTrunc

variable [IsUltrametricDist R]

/-- The monomials of a restricted series in which `Xᵢ` has exponent less than `k` form a
restricted series. -/
private theorem isRestricted_varTruncSeries (i : σ) (k : ℕ)
    (f : IsRestricted.subring (R := R) c) :
    IsRestricted c (varTruncSeries i k (f : MvPowerSeries σ R)) :=
  IsRestricted.of_norm_coeff_le (C := 1) f.property fun t ↦ by
    rw [coeff_varTruncSeries, one_mul]
    split_ifs <;> simp

variable [∀ i, Fact (0 < c i)]

/-- Truncation in one variable does not increase the Gauss norm. -/
private theorem norm_varTruncSeries_le (i : σ) (k : ℕ) (f : IsRestricted.subring (R := R) c) :
    ‖(⟨_, isRestricted_varTruncSeries i k f⟩ : IsRestricted.subring (R := R) c)‖ ≤ ‖f‖ :=
  norm_le_iff.2 fun t ↦ by
    rw [coeff_varTruncSeries]
    split_ifs
    · exact norm_coeff_mul_prod_le f t
    · simp

/-- The **truncation below degree `k` in `Xᵢ`**: the continuous linear projection of `R{X/c}`
keeping the monomials in which `Xᵢ` has exponent less than `k`. It has norm at most one
(`TauCeti.MvPowerSeries.norm_restrictedVarTrunc_le`), and over a ring without additive torsion its
image is the kernel of `∂ᵢᵏ` (`TauCeti.MvPowerSeries.restrictedVarTrunc_eq_self_iff`). -/
noncomputable def restrictedVarTrunc (i : σ) (k : ℕ) :
    IsRestricted.subring (R := R) c →L[R] IsRestricted.subring (R := R) c :=
  LinearMap.mkContinuous
    { toFun f := ⟨_, isRestricted_varTruncSeries i k f⟩
      map_add' f g := Subtype.ext <| MvPowerSeries.ext fun t ↦ by
        simp only [Subring.coe_add, coeff_varTruncSeries, map_add]
        split_ifs <;> simp
      map_smul' a f := Subtype.ext <| MvPowerSeries.ext fun t ↦ by
        simp only [coe_smul_isRestrictedSubring, coeff_varTruncSeries, map_smul,
          RingHom.id_apply]
        split_ifs <;> simp }
    1 fun f ↦ (one_mul ‖f‖).symm ▸ norm_varTruncSeries_le i k f

/-- The coefficients of the truncation below degree `k` in `Xᵢ`. -/
@[simp]
theorem coeff_restrictedVarTrunc (i : σ) (k : ℕ) (f : IsRestricted.subring (R := R) c)
    (t : σ →₀ ℕ) :
    coeff t (restrictedVarTrunc i k f : MvPowerSeries σ R) =
      if t i < k then coeff t (f : MvPowerSeries σ R) else 0 :=
  coeff_varTruncSeries i k _ t

/-- The truncation below degree `k` in `Xᵢ` does not increase norms. -/
theorem norm_restrictedVarTrunc_le (i : σ) (k : ℕ) (f : IsRestricted.subring (R := R) c) :
    ‖restrictedVarTrunc i k f‖ ≤ ‖f‖ :=
  norm_varTruncSeries_le i k f

/-- Truncating twice in the same variable is truncating once, at the smaller degree. -/
@[simp]
theorem restrictedVarTrunc_restrictedVarTrunc (i : σ) (k l : ℕ)
    (f : IsRestricted.subring (R := R) c) :
    restrictedVarTrunc i k (restrictedVarTrunc i l f) = restrictedVarTrunc i (min k l) f :=
  Subtype.ext <| MvPowerSeries.ext fun t ↦ by
    simp only [coeff_restrictedVarTrunc, lt_min_iff]
    split_ifs <;> simp_all

/-- The truncation below degree `k` in `Xᵢ` is idempotent. -/
theorem restrictedVarTrunc_idem (i : σ) (k : ℕ) (f : IsRestricted.subring (R := R) c) :
    restrictedVarTrunc i k (restrictedVarTrunc i k f) = restrictedVarTrunc i k f := by
  rw [restrictedVarTrunc_restrictedVarTrunc, min_self]

/-- The `k`-th partial derivative in `Xᵢ` kills the truncation below degree `k` in `Xᵢ`. -/
@[simp]
theorem iterate_restrictedPDeriv_restrictedVarTrunc (i : σ) (k : ℕ)
    (f : IsRestricted.subring (R := R) c) :
    (restrictedPDeriv i)^[k] (restrictedVarTrunc i k f) = 0 :=
  Subtype.ext <| by
    rw [coe_iterate_restrictedPDeriv, ZeroMemClass.coe_zero]
    exact iterate_pderiv_eq_zero fun n hn ↦ by simp [Nat.not_lt.mpr hn]

/-- The `k`-th partial derivative in `Xᵢ` does not see the truncation below degree `k`:
`∂ᵢᵏ (f - f_{<k}) = ∂ᵢᵏ f`. -/
theorem iterate_restrictedPDeriv_sub_restrictedVarTrunc (i : σ) (k : ℕ)
    (f : IsRestricted.subring (R := R) c) :
    (restrictedPDeriv i)^[k] (f - restrictedVarTrunc i k f) = (restrictedPDeriv i)^[k] f := by
  rw [iterate_map_sub, iterate_restrictedPDeriv_restrictedVarTrunc, sub_zero]

variable [IsAddTorsionFree R]

/-- **The kernel of `∂ᵢᵏ` is the image of the truncation.** Over a ring without additive torsion,
the truncation below degree `k` in `Xᵢ` fixes `f` exactly when `∂ᵢᵏ f = 0`. -/
theorem restrictedVarTrunc_eq_self_iff {i : σ} {k : ℕ} {f : IsRestricted.subring (R := R) c} :
    restrictedVarTrunc i k f = f ↔ (restrictedPDeriv i)^[k] f = 0 := by
  rw [iterate_restrictedPDeriv_eq_zero_iff, Subtype.ext_iff, MvPowerSeries.ext_iff]
  refine forall_congr' fun n ↦ ?_
  rw [coeff_restrictedVarTrunc]
  split_ifs with h
  · simp [Nat.not_le.mpr h]
  · simp [Nat.not_lt.mp h, eq_comm]

/-- Over a ring without additive torsion, the image of the truncation below degree `k` in `Xᵢ` is
the kernel of `∂ᵢᵏ`. -/
theorem mem_range_restrictedVarTrunc_iff {i : σ} {k : ℕ} {f : IsRestricted.subring (R := R) c} :
    f ∈ Set.range (restrictedVarTrunc i k) ↔ (restrictedPDeriv i)^[k] f = 0 := by
  refine ⟨?_, fun h ↦ ⟨f, restrictedVarTrunc_eq_self_iff.mpr h⟩⟩
  rintro ⟨g, rfl⟩
  exact iterate_restrictedPDeriv_restrictedVarTrunc i k g

/-- **`∂ᵢᵏ` is injective on the complement of its kernel.** Over a ring without additive torsion,
the `k`-th partial derivative in `Xᵢ` is injective on the series with no monomial of degree less
than `k` in `Xᵢ`, the kernel of the truncation. -/
theorem injOn_iterate_restrictedPDeriv (i : σ) (k : ℕ) :
    Set.InjOn (restrictedPDeriv (R := R) (c := c) i)^[k] {f | restrictedVarTrunc i k f = 0} := by
  intro f hf g hg hfg
  have h : (restrictedPDeriv i)^[k] (f - g) = 0 := by rw [iterate_map_sub, hfg, sub_self]
  rw [Set.mem_ofPred_eq] at hf hg
  rw [← sub_eq_zero, ← restrictedVarTrunc_eq_self_iff.mpr h, map_sub, hf, hg, sub_zero]

end VarTrunc

section VarCoeff

/-- The weight of `t + m eᵢ` is `cᵢᵐ` times the weight of `t`. -/
private theorem prod_add_single_pow (i : σ) (m : ℕ) (t : σ →₀ ℕ) :
    (t + single i m).prod (c · ^ ·) = t.prod (c · ^ ·) * c i ^ m := by
  rw [prod_add_index' (h := fun j n ↦ c j ^ n) (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _,
    prod_single_index (h := fun j n ↦ c j ^ n) (pow_zero _)]

variable [IsUltrametricDist R] [∀ i, Fact (0 < c i)]

/-- The series of the coefficients of `Xᵢᵐ` in `f` is restricted: its weighted coefficient at an
exponent `t` with `tᵢ = 0` is `cᵢ⁻ᵐ` times the weighted coefficient of `f` at `t + m eᵢ`. -/
private theorem isRestricted_varCoeffSeries (i : σ) (m : ℕ)
    (f : IsRestricted.subring (R := R) c) :
    IsRestricted c (varCoeffSeries i m (f : MvPowerSeries σ R)) := by
  have hc : 0 < c i ^ m := pow_pos Fact.out m
  have hf := ((f.property.comp (add_left_injective (single i m)).tendsto_cofinite).const_mul
    (c i ^ m)⁻¹)
  rw [mul_zero] at hf
  refine squeeze_zero (fun t ↦ mul_nonneg (norm_nonneg _) (prod_pow_pos t).le) (fun t ↦ ?_) hf
  rw [coeff_varCoeffSeries, Function.comp_apply, prod_add_single_pow]
  split_ifs
  · exact le_of_eq (by field_simp)
  · simpa using mul_nonneg (inv_nonneg.2 hc.le)
      (mul_nonneg (norm_nonneg _) (mul_nonneg (prod_pow_pos _).le hc.le))

/-- The coefficients of `Xᵢᵐ` have norm at most `cᵢ⁻ᵐ ‖f‖`. -/
private theorem norm_varCoeffSeries_le (i : σ) (m : ℕ) (f : IsRestricted.subring (R := R) c) :
    ‖(⟨_, isRestricted_varCoeffSeries i m f⟩ : IsRestricted.subring (R := R) c)‖ ≤
      (c i ^ m)⁻¹ * ‖f‖ := by
  have hc : 0 < c i ^ m := pow_pos Fact.out m
  refine norm_le_iff.2 fun t ↦ ?_
  rw [coeff_varCoeffSeries]
  split_ifs
  · have := norm_coeff_mul_prod_le f (t + single i m)
    rwa [prod_add_single_pow, ← mul_assoc, ← le_div_iff₀ hc, div_eq_inv_mul] at this
  · simpa using mul_nonneg (inv_nonneg.2 hc.le) (norm_nonneg f)

/-- The **coefficient of `Xᵢᵐ`** of a restricted series `f`: the restricted series `fₘ` not
involving `Xᵢ` with `[Xᵗ] fₘ = [X^(t + m eᵢ)] f` when `tᵢ = 0`, so that `f = ∑ₘ fₘ Xᵢᵐ`
coefficientwise. It is a continuous linear map of norm at most `cᵢ⁻ᵐ`
(`TauCeti.MvPowerSeries.norm_restrictedVarCoeff_le`). -/
noncomputable def restrictedVarCoeff (i : σ) (m : ℕ) :
    IsRestricted.subring (R := R) c →L[R] IsRestricted.subring (R := R) c :=
  LinearMap.mkContinuous
    { toFun f := ⟨_, isRestricted_varCoeffSeries i m f⟩
      map_add' f g := Subtype.ext <| MvPowerSeries.ext fun t ↦ by
        simp only [Subring.coe_add, coeff_varCoeffSeries, map_add]
        split_ifs <;> simp
      map_smul' a f := Subtype.ext <| MvPowerSeries.ext fun t ↦ by
        simp only [coe_smul_isRestrictedSubring, coeff_varCoeffSeries, map_smul,
          RingHom.id_apply]
        split_ifs <;> simp }
    (c i ^ m)⁻¹ (norm_varCoeffSeries_le i m)

/-- The coefficients of the coefficient of `Xᵢᵐ`. -/
@[simp]
theorem coeff_restrictedVarCoeff (i : σ) (m : ℕ) (f : IsRestricted.subring (R := R) c)
    (t : σ →₀ ℕ) :
    coeff t (restrictedVarCoeff i m f : MvPowerSeries σ R) =
      if t i = 0 then coeff (t + single i m) (f : MvPowerSeries σ R) else 0 :=
  coeff_varCoeffSeries i m _ t

/-- The coefficient of `Xᵢᵐ` has norm at most `cᵢ⁻ᵐ ‖f‖`. -/
theorem norm_restrictedVarCoeff_le (i : σ) (m : ℕ) (f : IsRestricted.subring (R := R) c) :
    ‖restrictedVarCoeff i m f‖ ≤ (c i ^ m)⁻¹ * ‖f‖ :=
  norm_varCoeffSeries_le i m f

/-- The coefficient of `Xᵢᵐ` does not involve `Xᵢ`. -/
@[simp]
theorem restrictedPDeriv_restrictedVarCoeff (i : σ) (m : ℕ)
    (f : IsRestricted.subring (R := R) c) :
    restrictedPDeriv i (restrictedVarCoeff i m f) = 0 :=
  Subtype.ext <| MvPowerSeries.ext fun n ↦ by
    simp [coeff_pderiv]

/-- The monomials of `fₘ Xᵢᵐ` are the monomials of `f` in which `Xᵢ` has exponent `m`. -/
theorem coeff_restrictedVarCoeff_mul_X_pow (i : σ) (m : ℕ) (f : IsRestricted.subring (R := R) c)
    (t : σ →₀ ℕ) :
    coeff t ((restrictedVarCoeff i m f *
        ⟨X i, isRestricted_monomial c (single i 1) 1⟩ ^ m : IsRestricted.subring (R := R) c) :
          MvPowerSeries σ R) =
      if t i = m then coeff t (f : MvPowerSeries σ R) else 0 := by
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

variable [IsAddTorsionFree R]

/-- **The kernel of `∂ᵢᵏ` consists of the polynomials in `Xᵢ`.** Over a ring without additive
torsion, `∂ᵢᵏ f = 0` exactly when `f` is a polynomial of degree less than `k` in `Xᵢ` whose
coefficients are restricted series not involving `Xᵢ`. -/
theorem iterate_restrictedPDeriv_eq_zero_iff_exists_sum {i : σ} {k : ℕ}
    {f : IsRestricted.subring (R := R) c} :
    (restrictedPDeriv i)^[k] f = 0 ↔
      ∃ g : ℕ → IsRestricted.subring (R := R) c, (∀ m, restrictedPDeriv i (g m) = 0) ∧
        f = ∑ m ∈ Finset.range k, g m * ⟨X i, isRestricted_monomial c (single i 1) 1⟩ ^ m := by
  refine ⟨fun h ↦ ⟨fun m ↦ restrictedVarCoeff i m f, fun m ↦ by simp, ?_⟩, ?_⟩
  · rw [← restrictedVarTrunc_eq_sum, restrictedVarTrunc_eq_self_iff.mpr h]
  · classical
    rintro ⟨g, hg, rfl⟩
    have hD (x : IsRestricted.subring (R := R) c) : (restrictedPDeriv i)^[k] x =
        ((restrictedPDeriv (R := R) (c := c) i).toLinearMap ^ k) x := by
      rw [pow_apply_eq_iterate, Derivation.coeFn_coe]
    rw [hD, map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [← hD, Derivation.iterate_apply_mul_of_apply_eq_zero _ (hg m),
      iterate_restrictedPDeriv_eq_zero_iff.mpr, mul_zero]
    intro n hn
    rw [SubmonoidClass.coe_pow, X_pow_eq, coeff_monomial]
    refine ite_eq_right_iff.mpr fun h ↦ ?_
    subst h
    simp only [single_eq_same, Finset.mem_range] at hn hm
    omega

end VarCoeff

end TauCeti.MvPowerSeries
