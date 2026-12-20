/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Derivative
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.VariableProjection
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.RingTheory.Derivation.Basic

/-!
# Kernels of iterated partial derivatives of restricted power series

Let `R` be an ultrametric normed commutative ring and `c` a positive polyradius. This file
identifies the kernel of the iterated partial derivative `∂ᵢᵏ` on the ring `R{X/c}` of restricted
series, using the truncation below degree `k` in `Xᵢ`,
`TauCeti.MvPowerSeries.restrictedVarTrunc i k`, and the coefficients of the powers of `Xᵢ`,
`TauCeti.MvPowerSeries.restrictedVarCoeff i m`.

Over a ring without additive torsion, such as a Banach algebra over a `p`-adic field,
`∂ᵢᵏ f = 0` exactly when the truncation fixes `f`, that is, exactly when `f` is a polynomial of
degree less than `k` in `Xᵢ` whose coefficients are restricted series not involving `Xᵢ`. The
kernel of `∂ᵢᵏ` is thus the image of a projection of norm at most one, and `∂ᵢᵏ` is injective on
the complementary closed subspace, the kernel of the truncation, consisting of the series
supported on monomials of degree at least `k` in `Xᵢ`.

A function analytic on a finite union of residue discs is a family `(f_D)_D` of restricted series,
`f_D` written in the coordinate `w` of the chart `z = s(D) + π w` of `D`. When the chart scale `π`
is a unit of the coefficient ring, as over a `p`-adic field, a polynomial in `wᵢ` of degree less
than `k` is a polynomial in `zᵢ` of the same degree. Applied to each `f_D`, the results here then
say that the kernel of `∂ᵢᵏ` on such functions consists of the functions that are locally
polynomial of degree less than `k` in the `i`-th coordinate. For an analytic weight of classical
shape `n` in the `i`-th coordinate, `∂ᵢⁿ⁺¹` is the partial theta operator
(`TauCeti.MvPowerSeries.AnalyticWeight.iterate_restrictedPDeriv_automorphyFactor_discSlash`), and
its kernel is the space of functions locally polynomial of degree at most `n`.

## Main results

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

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries Finsupp

variable {σ R : Type*} [NormedCommRing R] [IsUltrametricDist R] {c : σ → ℝ} [∀ i, Fact (0 < c i)]

section VarTrunc

/-- The `k`-th partial derivative in `Xᵢ` kills the truncation below degree `k` in `Xᵢ`. -/
@[simp]
theorem iterate_restrictedPDeriv_restrictedVarTrunc (i : σ) (k : ℕ)
    (f : IsRestricted.subring (R := R) c) :
    (restrictedPDeriv i)^[k] (restrictedVarTrunc i k f) = 0 :=
  Subtype.ext <| by
    rw [coe_iterate_restrictedPDeriv, ZeroMemClass.coe_zero]
    exact iterate_pderiv_eq_zero fun n hn ↦ by simp [Nat.not_lt.mpr hn]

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
than `k` in `Xᵢ`, the kernel of the truncation
(`TauCeti.MvPowerSeries.restrictedVarTrunc_eq_zero_iff`). -/
theorem injOn_iterate_restrictedPDeriv (i : σ) (k : ℕ) :
    Set.InjOn (restrictedPDeriv (R := R) (c := c) i)^[k] {f | restrictedVarTrunc i k f = 0} := by
  intro f hf g hg hfg
  have h : (restrictedPDeriv i)^[k] (f - g) = 0 := by rw [iterate_map_sub, hfg, sub_self]
  rw [Set.mem_ofPred_eq] at hf hg
  rw [← sub_eq_zero, ← restrictedVarTrunc_eq_self_iff.mpr h, map_sub, hf, hg, sub_zero]

end VarTrunc

section VarCoeff

/-- The coefficient of `Xᵢᵐ` does not involve `Xᵢ`. -/
@[simp]
theorem restrictedPDeriv_restrictedVarCoeff (i : σ) (m : ℕ)
    (f : IsRestricted.subring (R := R) c) :
    restrictedPDeriv i (restrictedVarCoeff i m f) = 0 :=
  Subtype.ext <| MvPowerSeries.ext fun n ↦ by
    simp [coeff_pderiv]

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
  · rintro ⟨g, hg, rfl⟩
    rw [TauCeti.iterate_map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Derivation.iterate_apply_mul_of_apply_eq_zero _ (hg m),
      Derivation.iterate_apply_pow_of_apply_eq_one _ (restrictedPDeriv_X_self i),
      Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hm), Nat.cast_zero, zero_mul,
      mul_zero]

end VarCoeff

end TauCeti.MvPowerSeries
