/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Finite free base change of multivariate power series

For an `R`-algebra `S`, extending the coefficients of a power series along `algebraMap R S` and
multiplying by scalars of `S` gives the canonical `S`-algebra homomorphism
`MvPowerSeries.baseChange σ R S : S ⊗[R] R⟦σ⟧ →ₐ[S] S⟦σ⟧`, `s ⊗ₜ f ↦ s • map (algebraMap R S) f`.

A power series has infinitely many coefficients, so in general this map is not surjective:
for `R = ℤ` and `S = ℚ`, the coefficients of the series `∑ₙ Xⁿ / n!` have unbounded
denominators, so it is not a finite sum of rational multiples of series with integer
coefficients. When `S` is finite and free as an `R`-module,
however, a finite `R`-basis `(b_i)` of `S` splits each coefficient of a series over `S` into
finitely many coordinates in `R`, one series over `R` for each basis vector, and reassembling these
inverts `baseChange σ R S`. So `MvPowerSeries.baseChangeEquiv σ R S : S ⊗[R] R⟦σ⟧ ≃ₐ[S] S⟦σ⟧` is an
isomorphism of `S`-algebras, for any set `σ` of variables.

This is the step that carries a power-series description of an algebra over `R`, such as the
coordinate `ℤ_p⟦X₀,X₁⟧ ≅ ℤ_p[[ℤ_p²]]` of the two-variable Iwasawa algebra, to coefficients in the
ring of integers of a finite extension of `ℚ_p`, which is finite and free over `ℤ_p`.

## Main definitions

* `MvPowerSeries.baseChange σ R S`: the canonical `S`-algebra homomorphism
  `S ⊗[R] R⟦σ⟧ →ₐ[S] S⟦σ⟧`.
* `MvPowerSeries.baseChangeEquiv σ R S`: the `S`-algebra isomorphism `S ⊗[R] R⟦σ⟧ ≃ₐ[S] S⟦σ⟧`
  when `S` is finite and free over `R`.

## Main results

* `MvPowerSeries.baseChange_bijective`: `baseChange σ R S` is bijective when `S` is finite and
  free over `R`.
* `MvPowerSeries.baseChangeEquiv_symm_map` and `MvPowerSeries.baseChangeEquiv_symm_X`: the inverse
  sends a series with coefficients from `R` to `1 ⊗ₜ` that series.
-/

public noncomputable section

open scoped TensorProduct

namespace MvPowerSeries

variable (σ : Type*) (R : Type*) [CommRing R] (S : Type*) [CommRing S] [Algebra R S]

/-- **Scalar extension of power series.** The canonical `S`-algebra homomorphism
`S ⊗[R] R⟦σ⟧ →ₐ[S] S⟦σ⟧` sending `s ⊗ₜ f` to `s • map (algebraMap R S) f`. -/
def baseChange : S ⊗[R] MvPowerSeries σ R →ₐ[S] MvPowerSeries σ S :=
  Algebra.TensorProduct.lift (Algebra.ofId S (MvPowerSeries σ S))
    (mapAlgHom (Algebra.ofId R S)) fun _ _ ↦ Commute.all _ _

variable {σ R S}

/-- `baseChange σ R S` sends a pure tensor `s ⊗ₜ f` to `s • map (algebraMap R S) f`. -/
@[simp]
theorem baseChange_tmul (s : S) (f : MvPowerSeries σ R) :
    baseChange σ R S (s ⊗ₜ[R] f) = s • map (algebraMap R S) f := by
  rw [baseChange, Algebra.TensorProduct.lift_tmul, Algebra.smul_def, Algebra.ofId_apply,
    mapAlgHom_apply]
  simp

/-- The coefficients of `baseChange σ R S (s ⊗ₜ f)` are those of `f`, mapped to `S` and multiplied
by `s`. -/
theorem coeff_baseChange_tmul (s : S) (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (baseChange σ R S (s ⊗ₜ[R] f)) = s * algebraMap R S (coeff n f) := by
  rw [baseChange_tmul, coeff_smul, coeff_map]

section FiniteFree

variable (σ R S)

/-- The series of `g`-coordinates of the coefficients of a series over `S`, for an `R`-linear form
`g` on `S`. -/
private def coordSeries (g : S →ₗ[R] R) (F : MvPowerSeries σ S) : MvPowerSeries σ R :=
  fun n ↦ g (coeff n F)

private theorem coeff_coordSeries (g : S →ₗ[R] R) (F : MvPowerSeries σ S) (n : σ →₀ ℕ) :
    coeff n (coordSeries σ R S g F) = g (coeff n F) :=
  coeff_apply _ _

/-- Coordinate decomposition `S⟦σ⟧ →+ S ⊗[R] R⟦σ⟧` along a finite `R`-basis of `S`, used to invert
`baseChange σ R S`. -/
private def baseChangeInvAux {ι : Type*} [Fintype ι] (b : Module.Basis ι R S) :
    MvPowerSeries σ S →+ S ⊗[R] MvPowerSeries σ R where
  toFun F := ∑ i : ι, b i ⊗ₜ[R] coordSeries σ R S (b.coord i) F
  map_zero' := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [show coordSeries σ R S (b.coord i) 0 = 0 from ext fun n ↦ by
      simp [coeff_coordSeries], TensorProduct.tmul_zero]
  map_add' F G := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← TensorProduct.tmul_add]
    congr 1
    ext n
    simp [coeff_coordSeries]

private theorem baseChangeInvAux_baseChange {ι : Type*} [Fintype ι] (b : Module.Basis ι R S)
    (z : S ⊗[R] MvPowerSeries σ R) : baseChangeInvAux σ R S b (baseChange σ R S z) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul s f =>
    -- The `i`-th coordinate series of `s • f` is `(b.coord i s) • f`.
    have h (i : ι) : coordSeries σ R S (b.coord i) (baseChange σ R S (s ⊗ₜ[R] f)) =
        b.coord i s • f := by
      ext n
      rw [coeff_coordSeries, coeff_baseChange_tmul, coeff_smul, mul_comm, ← Algebra.smul_def,
        map_smul, smul_eq_mul, mul_comm]
    simp only [baseChangeInvAux, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h]
    simp_rw [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, Module.Basis.coord_apply,
      b.sum_repr]
  | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

private theorem baseChange_baseChangeInvAux {ι : Type*} [Fintype ι] (b : Module.Basis ι R S)
    (F : MvPowerSeries σ S) : baseChange σ R S (baseChangeInvAux σ R S b F) = F := by
  ext n
  simp only [baseChangeInvAux, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum,
    coeff_baseChange_tmul, coeff_coordSeries, Module.Basis.coord_apply, mul_comm (b _),
    ← Algebra.smul_def]
  exact b.sum_repr (coeff n F)

variable [Module.Free R S] [Module.Finite R S]

/-- **Finite free base change of power series.** When `S` is finite and free over `R`,
`baseChange σ R S : S ⊗[R] R⟦σ⟧ →ₐ[S] S⟦σ⟧` is bijective. -/
theorem baseChange_bijective : Function.Bijective (baseChange σ R S) :=
  let b := Module.Free.chooseBasis R S
  ⟨Function.LeftInverse.injective (baseChangeInvAux_baseChange σ R S b),
    Function.RightInverse.surjective (baseChange_baseChangeInvAux σ R S b)⟩

/-- **Finite free base-change equivalence for power series.** When `S` is finite and free as an
`R`-module, `S ⊗[R] R⟦σ⟧` is canonically isomorphic as an `S`-algebra to `S⟦σ⟧`. -/
def baseChangeEquiv : S ⊗[R] MvPowerSeries σ R ≃ₐ[S] MvPowerSeries σ S :=
  AlgEquiv.ofBijective (baseChange σ R S) (baseChange_bijective σ R S)

variable {σ R S}

/-- The forward map of `baseChangeEquiv σ R S` is `baseChange σ R S`. -/
@[simp]
theorem coe_baseChangeEquiv : ⇑(baseChangeEquiv σ R S) = baseChange σ R S :=
  (rfl)

/-- `baseChangeEquiv σ R S` sends `s ⊗ₜ f` to `s • map (algebraMap R S) f`. -/
theorem baseChangeEquiv_tmul (s : S) (f : MvPowerSeries σ R) :
    baseChangeEquiv σ R S (s ⊗ₜ[R] f) = s • map (algebraMap R S) f := by
  simp

/-- `(baseChangeEquiv σ R S).symm` sends a series with coefficients mapped from `R` to `1 ⊗ₜ` that
series. -/
@[simp]
theorem baseChangeEquiv_symm_map (f : MvPowerSeries σ R) :
    (baseChangeEquiv σ R S).symm (map (algebraMap R S) f) = 1 ⊗ₜ[R] f := by
  rw [AlgEquiv.symm_apply_eq, baseChangeEquiv_tmul, one_smul]

/-- `(baseChangeEquiv σ R S).symm` sends the variable `X i` to `1 ⊗ₜ X i`. -/
@[simp]
theorem baseChangeEquiv_symm_X (i : σ) :
    (baseChangeEquiv σ R S).symm (X i) = 1 ⊗ₜ[R] X i := by
  rw [← map_X (algebraMap R S) i, baseChangeEquiv_symm_map]

end FiniteFree

end MvPowerSeries
