/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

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

As a linear map, `baseChange σ R S` is Mathlib's `TensorProduct.piScalarRightHom` at the index type
`σ →₀ ℕ` of the monomials (`MvPowerSeries.toLinearMap_baseChange`), so its bijectivity is the case
`N = S`, `ι = σ →₀ ℕ` of `TensorProduct.piScalarRightHom_bijective`.

This is the step that carries a power-series description of an algebra over `R`, such as the
coordinate `ℤ_p⟦X₀,X₁⟧ ≅ ℤ_p[[ℤ_p²]]` of the two-variable Iwasawa algebra, to coefficients in the
ring of integers of a finite extension of `ℚ_p`, which is finite and free over `ℤ_p`.

## Main definitions

* `MvPowerSeries.baseChange σ R S`: the canonical `S`-algebra homomorphism
  `S ⊗[R] R⟦σ⟧ →ₐ[S] S⟦σ⟧`.
* `MvPowerSeries.baseChangeEquiv σ R S`: the `S`-algebra isomorphism `S ⊗[R] R⟦σ⟧ ≃ₐ[S] S⟦σ⟧`
  when `S` is finite and free over `R`.
* `MvPowerSeries.mapLinearMap σ g`: an `R`-linear map `g` applied to every coefficient.

## Main results

* `MvPowerSeries.mapLinearMap_zero`, `MvPowerSeries.mapLinearMap_add`,
  `MvPowerSeries.mapLinearMap_smul`, `MvPowerSeries.mapLinearMap_comp`: `mapLinearMap σ g` is linear
  and functorial in `g`.
* `MvPowerSeries.toLinearMap_baseChange`: `baseChange σ R S` is `TensorProduct.piScalarRightHom`.
* `MvPowerSeries.baseChange_bijective`: `baseChange σ R S` is bijective when `S` is finite and
  free over `R`.
* `MvPowerSeries.baseChangeEquiv_symm_apply`: the inverse, along a finite basis of `S`.
* `MvPowerSeries.baseChangeEquiv_symm_map` and `MvPowerSeries.baseChangeEquiv_symm_X`: the inverse
  sends a series with coefficients from `R` to `1 ⊗ₜ` that series.
-/

public noncomputable section

open scoped TensorProduct

namespace MvPowerSeries

variable (σ : Type*) (R : Type*) [CommSemiring R] (S : Type*) [CommSemiring S] [Algebra R S]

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

/-- As an `S`-linear map, `baseChange σ R S` is Mathlib's `TensorProduct.piScalarRightHom` at the
index type `σ →₀ ℕ` of the monomials, `s ⊗ₜ f ↦ (f n • s)ₙ`. -/
theorem toLinearMap_baseChange :
    (baseChange σ R S).toLinearMap = TensorProduct.piScalarRightHom R S S (σ →₀ ℕ) :=
  TensorProduct.AlgebraTensorModule.ext fun s f ↦ ext fun n ↦ by
    -- `piScalarRightHom_tmul` is stated on functions `(σ →₀ ℕ) → R`; `MvPowerSeries` is a plain
    -- `def` for that type, so it is applied in term mode, at the coefficient `n`.
    rw [AlgHom.toLinearMap_apply, coeff_baseChange_tmul, mul_comm, ← Algebra.smul_def]
    exact (congrFun (TensorProduct.piScalarRightHom_tmul R S S (σ →₀ ℕ) s f) n).symm

variable (σ) in
/-- Applying an `R`-linear map `g : A →ₗ[R] B` to every coefficient, as an `R`-linear map
`A⟦σ⟧ →ₗ[R] B⟦σ⟧`. It is Mathlib's `LinearMap.compLeft g (σ →₀ ℕ)` with domain and codomain
ascribed as power series: `MvPowerSeries σ A` is a plain `def` for `(σ →₀ ℕ) → A`, so `compLeft`
itself does not apply to a series at the transparency `rw` and `simp` work at. -/
def mapLinearMap {A B : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    (g : A →ₗ[R] B) : MvPowerSeries σ A →ₗ[R] MvPowerSeries σ B :=
  LinearMap.compLeft g (σ →₀ ℕ)

/-- The coefficients of `mapLinearMap σ g F` are the images under `g` of those of `F`. -/
@[simp]
theorem coeff_mapLinearMap {A B : Type*} [Semiring A] [Module R A] [Semiring B] [Module R B]
    (g : A →ₗ[R] B) (F : MvPowerSeries σ A) (n : σ →₀ ℕ) :
    coeff n (mapLinearMap σ g F) = g (coeff n F) :=
  (rfl)

section MapLinearMap

variable {A B D : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
  [AddCommMonoid D] [Module R D]

/-- Applying the zero map to every coefficient gives the zero series. -/
@[simp]
theorem mapLinearMap_zero : mapLinearMap σ (0 : A →ₗ[R] B) = 0 :=
  (rfl)

/-- Applying a linear map to every coefficient is additive in the map. -/
@[simp]
theorem mapLinearMap_add (g h : A →ₗ[R] B) :
    mapLinearMap σ (g + h) = mapLinearMap σ g + mapLinearMap σ h :=
  (rfl)

/-- Applying a linear map to every coefficient commutes with scalar multiplication of the map. -/
@[simp]
theorem mapLinearMap_smul {T : Type*} [Semiring T] [Module T B] [SMulCommClass R T B] (c : T)
    (g : A →ₗ[R] B) (F : MvPowerSeries σ A) :
    mapLinearMap σ (c • g) F = c • mapLinearMap σ g F :=
  (rfl)

/-- Applying a composition of linear maps to every coefficient is applying one after the other. -/
theorem mapLinearMap_comp (h : B →ₗ[R] D) (g : A →ₗ[R] B) :
    mapLinearMap σ (h ∘ₗ g) = mapLinearMap σ h ∘ₗ mapLinearMap σ g :=
  (rfl)

end MapLinearMap

section FiniteFree

variable (σ R S) [Module.Free R S] [Module.Finite R S]

/-- **Finite free base change of power series.** When `S` is finite and free over `R`,
`baseChange σ R S : S ⊗[R] R⟦σ⟧ →ₐ[S] S⟦σ⟧` is bijective. -/
theorem baseChange_bijective : Function.Bijective (baseChange σ R S) := by
  rw [← AlgHom.coe_toLinearMap, toLinearMap_baseChange]
  exact TensorProduct.piScalarRightHom_bijective R S S (σ →₀ ℕ)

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

/-- **The inverse of the finite free base change.** Along a finite `R`-basis `b` of `S`,
`(baseChangeEquiv σ R S).symm` sends a series `F` over `S` to `∑ i, b i ⊗ₜ Fᵢ`, where `Fᵢ` is the
series of `i`-th coordinates of the coefficients of `F` (`MvPowerSeries.mapLinearMap`). -/
theorem baseChangeEquiv_symm_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι R S)
    (F : MvPowerSeries σ S) :
    (baseChangeEquiv σ R S).symm F =
      ∑ i, b i ⊗ₜ[R] mapLinearMap σ (b.coord i) F := by
  rw [AlgEquiv.symm_apply_eq, coe_baseChangeEquiv, ← AlgHom.coe_toLinearMap,
    toLinearMap_baseChange]
  exact (TensorProduct.piScalarRightHom_sum_tmul_compLeft_coord b F).symm

end FiniteFree

end MvPowerSeries
