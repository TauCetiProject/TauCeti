/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.RingTheory.MvPowerSeries.BaseChange
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# First-order changes of coordinate over a trivial square-zero extension

Let `R` be a commutative ring and `M` an `R`-module, and let `R ⊕ M` be the trivial square-zero
extension (`TrivSqZeroExt R M`). For a series `ψ` with coefficients in `M`, the *first-order change
of coordinate* `X (1 + ψ) = X + X ψ` is a formal coordinate over `R ⊕ M` reducing to the identity
over `R` (`TauCeti.FormalCoordinate.firstOrder`). Every formal coordinate over `R ⊕ M` reducing
to the identity is of this form, for a unique `ψ`. Since products of two series with coefficients
in `M` vanish in `R ⊕ M`, first-order changes of coordinate compose by adding corrections:
`ψ ↦ X (1 + ψ)` is an injective homomorphism from the additive group of series with coefficients in
`M` to the group of formal coordinates. The linear coefficient of `ψ` is arbitrary, so these
include the homotheties `(1 + m) X` with `m ∈ M`.

## Main definitions

* `TauCeti.FormalCoordinate.firstOrder R ψ`: the change of coordinate `X (1 + ψ)` over `R ⊕ M`.

## Main results

* `TauCeti.FormalCoordinate.map_fstHom_firstOrder`: `X (1 + ψ)` reduces to the identity over `R`.
* `TauCeti.FormalCoordinate.eq_firstOrder_of_map_fstHom_eq_one`: every change of coordinate over
  `R ⊕ M` reducing to the identity is first-order.
* `TauCeti.FormalCoordinate.firstOrder_add`, `TauCeti.FormalCoordinate.firstOrder_neg` and
  `TauCeti.FormalCoordinate.firstOrder_injective`: `ψ ↦ X (1 + ψ)` is an injective group
  homomorphism.
* `TauCeti.FormalCoordinate.map_map_firstOrder`: base change along the map `R ⊕ M → R ⊕ N`
  induced by a linear map applies it to the correction.
-/

public section

noncomputable section

open TrivSqZeroExt

namespace TauCeti

namespace FormalCoordinate

variable {O R M N : Type*} [CommRing O] [CommRing R] [Algebra O R]
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]

variable (R) in
/-- The *first-order change of coordinate* `X (1 + ψ) = X + X ψ` over the trivial square-zero
extension `R ⊕ M`, for a series `ψ` with coefficients in `M`. It reduces to the identity
coordinate over `R`, and every change of coordinate over `R ⊕ M` that does is of this form
(`TauCeti.FormalCoordinate.eq_firstOrder_of_map_fstHom_eq_one`). -/
def firstOrder (ψ : PowerSeries M) : FormalCoordinate (TrivSqZeroExt R M) where
  toPowerSeries := PowerSeries.X + PowerSeries.X * MvPowerSeries.mapLinearMap Unit (inrHom R M) ψ
  constantCoeff_toPowerSeries := by simp
  isUnit_coeff_one := by
    rw [isUnit_iff_isUnit_fst, map_add, PowerSeries.coeff_one_X,
      PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_eq_apply_single]
    simp

@[simp]
theorem toPowerSeries_firstOrder (ψ : PowerSeries M) :
    (firstOrder R ψ).toPowerSeries =
      PowerSeries.X + PowerSeries.X * MvPowerSeries.mapLinearMap Unit (inrHom R M) ψ :=
  (rfl)

/-- The coefficients of a first-order change of coordinate above the constant one. -/
theorem coeff_succ_firstOrder_toPowerSeries (ψ : PowerSeries M) (n : ℕ) :
    PowerSeries.coeff (n + 1)
        (firstOrder R ψ).toPowerSeries =
      PowerSeries.coeff (n + 1) PowerSeries.X +
        PowerSeries.coeff n (MvPowerSeries.mapLinearMap Unit (inrHom R M) ψ) := by
  rw [toPowerSeries_firstOrder, map_add, PowerSeries.coeff_succ_X_mul]

/-- A first-order change of coordinate reduces to the identity coordinate over `R`. -/
@[simp]
theorem map_fstHom_firstOrder [Module O M] [IsScalarTower O R M] (ψ : PowerSeries M) :
    map (fstHom O R M : TrivSqZeroExt R M →+* R) (firstOrder R ψ) = 1 := by
  refine FormalCoordinate.ext (PowerSeries.ext fun n ↦ ?_)
  rw [toPowerSeries_map, PowerSeries.coeff_map, toPowerSeries_one]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_firstOrder_toPowerSeries,
      PowerSeries.coeff_eq_apply_single (MvPowerSeries.mapLinearMap _ _ _),
      PowerSeries.coeff_X, PowerSeries.coeff_X]
    split_ifs <;> simp

/-- Base change along the map `R ⊕ M → R ⊕ N` induced by `f` applies `f` to the correction. -/
theorem map_map_firstOrder [Module O M] [IsScalarTower O R M] [Module O N] [IsScalarTower O R N]
    (f : M →ₗ[R] N) (ψ : PowerSeries M) :
    map ((TrivSqZeroExt.map f).restrictScalars O : TrivSqZeroExt R M →+* TrivSqZeroExt R N)
        (firstOrder R ψ) =
      firstOrder R (MvPowerSeries.mapLinearMap Unit f ψ) := by
  refine FormalCoordinate.ext (PowerSeries.ext fun n ↦ ?_)
  rw [toPowerSeries_map, PowerSeries.coeff_map]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_firstOrder_toPowerSeries, coeff_succ_firstOrder_toPowerSeries,
      PowerSeries.coeff_eq_apply_single (MvPowerSeries.mapLinearMap _ _ _),
      PowerSeries.coeff_eq_apply_single (MvPowerSeries.mapLinearMap _ _ _), PowerSeries.coeff_X,
      PowerSeries.coeff_X]
    split_ifs <;> ext <;> simp

/-- The first-order change of coordinate with correction `0` is the identity. -/
@[simp]
theorem firstOrder_zero : firstOrder R (0 : PowerSeries M) = 1 :=
  FormalCoordinate.ext (by simp)

/-- A change of coordinate over `R ⊕ M` that reduces to the identity over `R` is first-order:
it is `X (1 + ψ)`, where `ψ` collects the `M`-components of its coefficients, shifted by one. -/
theorem eq_firstOrder_of_map_fstHom_eq_one [Module O M] [IsScalarTower O R M]
    {φ : FormalCoordinate (TrivSqZeroExt R M)}
    (h : map (fstHom O R M : TrivSqZeroExt R M →+* R) φ = 1) :
    φ = firstOrder R (PowerSeries.mk fun n ↦ (PowerSeries.coeff (n + 1) φ.toPowerSeries).snd) := by
  refine FormalCoordinate.ext (PowerSeries.ext fun n ↦ ?_)
  have hn := congrArg (fun φ ↦ PowerSeries.coeff n (toPowerSeries φ)) h
  simp only [toPowerSeries_map, PowerSeries.coeff_map, toPowerSeries_one] at hn
  rcases n with _ | n
  · simp
  · rw [coeff_succ_firstOrder_toPowerSeries,
      PowerSeries.coeff_eq_apply_single (MvPowerSeries.mapLinearMap _ _ _),
      MvPowerSeries.mapLinearMap_apply, PowerSeries.mk_apply_single]
    rw [PowerSeries.coeff_X] at hn ⊢
    ext
    · split_ifs at hn ⊢ <;> simpa using hn
    · split_ifs <;> simp

/-- The products of two series over `R ⊕ M` whose coefficients have zero `R`-component vanish,
since `M * M = 0` in `R ⊕ M`. -/
private theorem mul_eq_zero_of_fst_coeff_eq_zero {p q : PowerSeries (TrivSqZeroExt R M)}
    (hp : ∀ n, (PowerSeries.coeff n p).fst = 0) (hq : ∀ n, (PowerSeries.coeff n q).fst = 0) :
    p * q = 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mul, map_zero]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  ext <;> simp [hp, hq]

/-- The correction `X ψ` of a first-order change of coordinate has coefficients in `M`. -/
private theorem fst_coeff_X_mul_mapLinearMap (ψ : PowerSeries M) (n : ℕ) :
    (PowerSeries.coeff n
      (PowerSeries.X * MvPowerSeries.mapLinearMap Unit (inrHom R M) ψ)).fst = 0 := by
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_eq_apply_single,
      MvPowerSeries.mapLinearMap_apply, inrHom_apply, fst_inr]

/-- The derivative of a series over `R ⊕ M` with coefficients in `M` has coefficients in `M`. -/
private theorem fst_coeff_derivative {p : PowerSeries (TrivSqZeroExt R M)}
    (hp : ∀ n, (PowerSeries.coeff n p).fst = 0) (n : ℕ) :
    (PowerSeries.coeff n (PowerSeries.derivative p)).fst = 0 := by
  rw [PowerSeries.coeff_derivative, fst_mul, hp, zero_mul]

/-- **First-order changes of coordinate compose by adding corrections**:
`X (1 + ψ₁) ∘ X (1 + ψ₂) = X (1 + ψ₁ + ψ₂)`, since products of corrections vanish. -/
theorem firstOrder_add (ψ₁ ψ₂ : PowerSeries M) :
    firstOrder R (ψ₁ + ψ₂) = firstOrder R ψ₁ * firstOrder R ψ₂ := by
  refine FormalCoordinate.ext ?_
  have h₁ := fst_coeff_X_mul_mapLinearMap (R := R) ψ₁
  have h₂ := fst_coeff_X_mul_mapLinearMap (R := R) ψ₂
  have hd : PowerSeries.X * MvPowerSeries.mapLinearMap Unit (inrHom R M) ψ₂ *
      PowerSeries.derivative (firstOrder R ψ₁).toPowerSeries =
        PowerSeries.X * MvPowerSeries.mapLinearMap Unit (inrHom R M) ψ₂ := by
    rw [toPowerSeries_firstOrder, map_add, PowerSeries.derivative_X, mul_add, mul_one,
      mul_eq_zero_of_fst_coeff_eq_zero h₂ (fst_coeff_derivative h₁), add_zero]
  have hsq : (PowerSeries.X * MvPowerSeries.mapLinearMap Unit (inrHom R M) ψ₂) ^ 2 = 0 := by
    rw [sq]
    exact mul_eq_zero_of_fst_coeff_eq_zero h₂ h₂
  rw [toPowerSeries_mul, toPowerSeries_firstOrder ψ₂, PowerSeries.subst_X_add_of_sq_eq_zero hsq, hd,
    toPowerSeries_firstOrder, toPowerSeries_firstOrder, map_add, mul_add, add_assoc]

/-- The inverse of a first-order change of coordinate negates the correction. -/
theorem firstOrder_neg (ψ : PowerSeries M) : firstOrder R (-ψ) = (firstOrder R ψ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← firstOrder_add, neg_add_cancel, firstOrder_zero])

/-- A first-order change of coordinate determines its correction. -/
theorem firstOrder_injective : Function.Injective (firstOrder R : PowerSeries M → _) := by
  intro ψ₁ ψ₂ h
  funext n
  have hn := congrArg (fun φ ↦ (PowerSeries.coeff (n () + 1) φ.toPowerSeries).snd) h
  simp only [coeff_succ_firstOrder_toPowerSeries] at hn
  rw [PowerSeries.coeff_eq_apply_single (MvPowerSeries.mapLinearMap _ _ _),
    PowerSeries.coeff_eq_apply_single (MvPowerSeries.mapLinearMap _ _ _)] at hn
  have hs : Finsupp.single () (n ()) = n := by
    ext
    simp
  simpa [hs] using hn

/-- Two first-order changes of coordinate agree exactly when their corrections do. -/
@[simp]
theorem firstOrder_inj {ψ₁ ψ₂ : PowerSeries M} : firstOrder R ψ₁ = firstOrder R ψ₂ ↔ ψ₁ = ψ₂ :=
  firstOrder_injective.eq_iff

/-- The lift along `R → R ⊕ M` of a formal coordinate over `R` reduces to it. -/
@[simp]
theorem map_fstHom_map_inlAlgHom [Module O M] [IsScalarTower O R M] (φ : FormalCoordinate R) :
    map (fstHom O R M : TrivSqZeroExt R M →+* R)
      (map (inlAlgHom O R M : R →+* TrivSqZeroExt R M) φ) = φ := by
  rw [← map_comp]
  exact FormalCoordinate.ext (PowerSeries.ext fun n ↦ by simp)

end FormalCoordinate

end TauCeti
