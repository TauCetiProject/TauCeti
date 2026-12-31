/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.ChangeOfVariables.Density
public import TauCeti.RingTheory.LaurentSeries.Substitution.Form

/-!
# Changes of coordinate for differential operators over Laurent series

Let `R` be a commutative ring, and let `n = m + 1` be invertible in `R`. This file describes how
the differential operators `L = ∑ lᵢ (d/dX)ⁱ` of order `n` with coefficients in `R⸨X⸩` depend on the
coordinate, if they are regarded as operators `ω^((1 - n) / 2) → ω^((1 + n) / 2)` between powers of
the line bundle `ω` of differentials. For a formal coordinate `φ` over `R` the operator `L` becomes

`L^φ = (φ')^((n + 1) / 2) L₀ (φ')^((n - 1) / 2)`,

where `L₀` is `L` in the new variable: its coefficients are composed with `φ`, and `X`, which stands
for `d/dX`, is replaced by `(φ')⁻¹ X`. For odd `n` the exponents are integers. For even `n` the
powers are formed with a square root of `φ'`. The operator `L^φ` is the same for each square root,
and it is defined, by `Derivation.OperatorRing.densityPullback`, also if there is none.

## Main definitions

* `TauCeti.LaurentSeries.operatorCoordChange m φ`: the change of coordinate `L ↦ L^φ`, an additive
  automorphism of the ring of differential operators over `R⸨X⸩`.

## Main results

* `TauCeti.LaurentSeries.operatorCoordChange_mul`: `L^(φ ∘ ψ) = (L^φ)^ψ`.
* `TauCeti.LaurentSeries.natDegree_operatorCoordChange`,
  `TauCeti.LaurentSeries.coeff_operatorCoordChange_succ`,
  `TauCeti.LaurentSeries.coeff_operatorCoordChange`: the degree and the two highest coefficients.
* `TauCeti.LaurentSeries.operatorCoordChange_normalized_iff`: changes of coordinate preserve the
  monic operators of degree `n` without a term of degree `n - 1`.
* `TauCeti.LaurentSeries.operatorCoordChange_eq_of_sq_eq`: the formula for `L^φ` with a square root
  of `φ'`.
* `TauCeti.LaurentSeries.operatorCoordChange_eq_of_eq_two_mul`,
  `TauCeti.LaurentSeries.operatorCoordChange_smul_substFormEquiv`: for `n = 2 k + 1`, the formula
  for `L^φ` with integer powers of `φ'`, and its action from `(-k)`-forms to `(k + 1)`-forms.
* `TauCeti.LaurentSeries.coeff_operatorCoordChange_mem_range_iff`: changes of coordinate preserve
  the operators without a pole.
* `TauCeti.LaurentSeries.map_operatorCoordChange`: naturality in the coefficient ring.

The scalar operators of `PGLₙ`-opers transform in this way, see
`TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Scalar.Coordinate`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §3.5.7 and §4.2.5.
-/

public section

open scoped LaurentSeries PowerSeries
open TauCeti.OreExtension Derivation.OperatorRing

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R] (m : ℕ) [Invertible ((m + 1 : ℕ) : R)]

private theorem densityPullback_coordinate_eq_self {φ : FormalCoordinate R} (hφ : φ = 1)
    (L : (laurentSeriesAlgebraDerivation R).OperatorRing) :
    densityPullback m φ.laurentSeriesAlgebraDerivation_ringHom_substAlgEquiv L = L := by
  subst hφ
  have hσ : (substAlgEquiv (1 : FormalCoordinate R) : R⸨X⸩ →+* R⸨X⸩) =
      RingHom.id R⸨X⸩ := RingHom.ext fun f ↦ by simp
  rw [densityPullback_congr m _ hσ FormalCoordinate.derivativeUnit_one (by simp),
    densityPullback_one, Derivation.OperatorRing.map_id, RingHom.id_apply]

private theorem densityPullback_mul_coordinate (φ ψ : FormalCoordinate R)
    (L : (laurentSeriesAlgebraDerivation R).OperatorRing) :
    densityPullback m (φ * ψ).laurentSeriesAlgebraDerivation_ringHom_substAlgEquiv L =
      densityPullback m ψ.laurentSeriesAlgebraDerivation_ringHom_substAlgEquiv
        (densityPullback m φ.laurentSeriesAlgebraDerivation_ringHom_substAlgEquiv L) := by
  rw [densityPullback_densityPullback]
  refine DFunLike.congr_fun (densityPullback_congr m _ (RingHom.ext fun f ↦ by simp) ?_ _) L
  rw [FormalCoordinate.derivativeUnit_mul, mul_comm]
  exact Units.ext (by simp)

/-- **The change of coordinate `L ↦ L^φ` of scalar differential operators** of order `n = m + 1`,
as operators `ω^((1 - n) / 2) → ω^((1 + n) / 2)`, for `n` invertible in `R`. The operator `L^φ`
is obtained from `L` by substituting `φ` in the coefficients and `(φ')⁻¹ (X + (m / 2) φ'' / φ')` for
`X`, and multiplying by `(φ')ⁿ`
(`TauCeti.LaurentSeries.operatorCoordChange_eq_densityPullback`). The inverse is the change of
coordinate along the compositional inverse of `φ`
(`TauCeti.LaurentSeries.operatorCoordChange_symm`). -/
noncomputable def operatorCoordChange (φ : FormalCoordinate R) :
    (laurentSeriesAlgebraDerivation R).OperatorRing ≃+
      (laurentSeriesAlgebraDerivation R).OperatorRing :=
  { densityPullback m φ.laurentSeriesAlgebraDerivation_ringHom_substAlgEquiv with
    invFun := densityPullback m (φ⁻¹).laurentSeriesAlgebraDerivation_ringHom_substAlgEquiv
    left_inv := fun L ↦ (densityPullback_mul_coordinate m φ φ⁻¹ L).symm.trans
      (densityPullback_coordinate_eq_self m (mul_inv_cancel φ) L)
    right_inv := fun L ↦ (densityPullback_mul_coordinate m φ⁻¹ φ L).symm.trans
      (densityPullback_coordinate_eq_self m (inv_mul_cancel φ) L) }

/-- The change of coordinate is the change of variables along the substitution `f ↦ f (φ)`, which
satisfies the chain rule for the unit `φ'`. -/
theorem operatorCoordChange_eq_densityPullback (φ : FormalCoordinate R)
    (L : (laurentSeriesAlgebraDerivation R).OperatorRing) :
    operatorCoordChange m φ L =
      densityPullback m (σ := (substAlgEquiv φ : R⸨X⸩ →+* R⸨X⸩))
        (v := φ.derivativeUnit)
        φ.laurentSeriesAlgebraDerivation_ringHom_substAlgEquiv L :=
  (rfl)

@[simp]
theorem operatorCoordChange_one :
    operatorCoordChange m (1 : FormalCoordinate R) = .refl _ :=
  AddEquiv.ext fun L ↦ (operatorCoordChange_eq_densityPullback m 1 L).trans
    (densityPullback_coordinate_eq_self m rfl L)

/-- **Changes of coordinate compose contravariantly**: `L^(φ ∘ ψ) = (L^φ)^ψ`. -/
@[simp]
theorem operatorCoordChange_mul (φ ψ : FormalCoordinate R) :
    operatorCoordChange m (φ * ψ) = (operatorCoordChange m φ).trans (operatorCoordChange m ψ) :=
  AddEquiv.ext fun L ↦ by
    simp only [AddEquiv.trans_apply, operatorCoordChange_eq_densityPullback,
      densityPullback_mul_coordinate]

@[simp]
theorem operatorCoordChange_symm (φ : FormalCoordinate R) :
    (operatorCoordChange m φ).symm = operatorCoordChange m φ⁻¹ :=
  AddEquiv.ext fun _ ↦ (rfl)

/-- Changes of coordinate are semilinear over the substitution: `(f L)^φ = f(φ) L^φ`. -/
theorem operatorCoordChange_C_mul (φ : FormalCoordinate R) (f : R⸨X⸩)
    (L : (laurentSeriesAlgebraDerivation R).OperatorRing) :
    operatorCoordChange m φ (C f * L) =
      C (substAlgEquiv φ f) * operatorCoordChange m φ L := by
  simp only [operatorCoordChange_eq_densityPullback, densityPullback_C_mul, RingHom.coe_coe]

/-- **The change of coordinate in terms of a square root.** If `φ' = r²`, then
`L^φ = rᵐ⁺² L₀ rᵐ`, where `L₀` is `L` in the new variable. The left side does not involve `r`, so
all square roots of `φ'` give the same operator. -/
theorem operatorCoordChange_eq_of_sq_eq {φ : FormalCoordinate R} {r : R⸨X⸩ˣ}
    (hr : r ^ 2 = φ.derivativeUnit) (L : (laurentSeriesAlgebraDerivation R).OperatorRing) :
    operatorCoordChange m φ L =
      C ((r : R⸨X⸩) ^ (m + 2)) *
        pullback (σ := (substAlgEquiv φ : R⸨X⸩ →+* R⸨X⸩)) (v := φ.derivativeUnit)
          φ.laurentSeriesAlgebraDerivation_ringHom_substAlgEquiv 0 L *
        C ((r : R⸨X⸩) ^ m) :=
  (operatorCoordChange_eq_densityPullback m φ L).trans (densityPullback_eq_of_sq_eq m _ hr L)

/-- If `φ' = r²`, the operator `L^φ` carries `r⁻ᵐ f(φ)` to `rᵐ⁺² (L f)(φ)`. In particular, if `f`
is a solution of `L f = 0`, then `r⁻ᵐ f(φ)` is a solution of the equation in the new coordinate. -/
theorem operatorCoordChange_smul_of_sq_eq {φ : FormalCoordinate R} {r : R⸨X⸩ˣ}
    (hr : r ^ 2 = φ.derivativeUnit) (L : (laurentSeriesAlgebraDerivation R).OperatorRing)
    (f : R⸨X⸩) :
    operatorCoordChange m φ L • ((↑(r ^ m)⁻¹ : R⸨X⸩) * substAlgEquiv φ f) =
      (r : R⸨X⸩) ^ (m + 2) * substAlgEquiv φ (L • f) := by
  simpa only [operatorCoordChange_eq_densityPullback, RingHom.coe_coe] using
    densityPullback_smul_of_sq_eq m φ.laurentSeriesAlgebraDerivation_ringHom_substAlgEquiv hr L f

/-- **The change of coordinate for operators of odd order.** If `m = 2 k`, then
`L^φ = (φ')ᵏ⁺¹ L₀ (φ')ᵏ`, where `L₀` is `L` in the new variable. This needs no square root of
`φ'`. -/
theorem operatorCoordChange_eq_of_eq_two_mul {k : ℕ} (hk : m = 2 * k) (φ : FormalCoordinate R)
    (L : (laurentSeriesAlgebraDerivation R).OperatorRing) :
    operatorCoordChange m φ L =
      C ((φ.derivativeUnit : R⸨X⸩) ^ (k + 1)) *
        pullback (σ := (substAlgEquiv φ : R⸨X⸩ →+* R⸨X⸩)) (v := φ.derivativeUnit)
          φ.laurentSeriesAlgebraDerivation_ringHom_substAlgEquiv 0 L *
        C ((φ.derivativeUnit : R⸨X⸩) ^ k) :=
  (operatorCoordChange_eq_densityPullback m φ L).trans (densityPullback_eq_of_eq_two_mul m _ hk L)

/-- **Operators of odd order act between forms of integer weight.** If `m = 2 k`, the pullback of
the `(k + 1)`-form `L f` along `φ` is `L^φ` applied to the pullback of the `(-k)`-form `f`. In
particular, the pullback of `(-k)`-forms carries the solutions of `L f = 0` to solutions of the
equation in the new coordinate. -/
theorem operatorCoordChange_smul_substFormEquiv {k : ℕ} (hk : m = 2 * k) (φ : FormalCoordinate R)
    (L : (laurentSeriesAlgebraDerivation R).OperatorRing) (f : R⸨X⸩) :
    operatorCoordChange m φ L • substFormEquiv (-k) φ f = substFormEquiv (k + 1) φ (L • f) := by
  have h := densityPullback_smul_of_eq_two_mul m
    φ.laurentSeriesAlgebraDerivation_ringHom_substAlgEquiv hk L f
  rw [substFormEquiv_apply, substFormEquiv_apply, zpow_neg, zpow_natCast, ← Nat.cast_add_one,
    zpow_natCast, Units.val_pow_eq_pow_val _ (k + 1), mul_comm, mul_comm (substAlgEquiv φ (L • f))]
  simpa only [operatorCoordChange_eq_densityPullback, RingHom.coe_coe] using h

private theorem natDegree_operatorCoordChange_le (φ : FormalCoordinate R)
    (L : (laurentSeriesAlgebraDerivation R).OperatorRing) :
    (operatorCoordChange m φ L).natDegree ≤ L.natDegree := by
  rw [operatorCoordChange_eq_densityPullback]
  exact natDegree_densityPullback_le m _ L

/-- Changes of coordinate preserve the degree of an operator. -/
@[simp]
theorem natDegree_operatorCoordChange (φ : FormalCoordinate R)
    (L : (laurentSeriesAlgebraDerivation R).OperatorRing) :
    (operatorCoordChange m φ L).natDegree = L.natDegree := by
  refine (natDegree_operatorCoordChange_le m φ L).antisymm ?_
  simpa [← operatorCoordChange_symm] using
    natDegree_operatorCoordChange_le m φ⁻¹ (operatorCoordChange m φ L)

variable {m} (φ : FormalCoordinate R) {L : (laurentSeriesAlgebraDerivation R).OperatorRing}

/-- The coefficient `l` of degree `n = m + 1` of an operator of degree at most `n` transforms by
`l ↦ l(φ)`. -/
theorem coeff_operatorCoordChange_succ (hdeg : L.natDegree ≤ m + 1) :
    coeff (operatorCoordChange m φ L) (m + 1) = substAlgEquiv φ (coeff L (m + 1)) := by
  rw [operatorCoordChange_eq_densityPullback, coeff_densityPullback_succ _ hdeg, RingHom.coe_coe]

/-- The coefficient `l` of degree `n - 1 = m` of an operator of degree at most `n` transforms by
`l ↦ φ' l(φ)`. -/
theorem coeff_operatorCoordChange (hdeg : L.natDegree ≤ m + 1) :
    coeff (operatorCoordChange m φ L) m = φ.derivativeUnit * substAlgEquiv φ (coeff L m) := by
  rw [operatorCoordChange_eq_densityPullback, coeff_densityPullback _ hdeg, RingHom.coe_coe]

/-- **Changes of coordinate preserve the normalized operators**: `L^φ` is monic of degree
`n = m + 1` without a term of degree `n - 1` exactly when `L` is. These are the scalar operators of
`PGLₙ`-opers. -/
theorem operatorCoordChange_normalized_iff {φ : FormalCoordinate R} :
    ((operatorCoordChange m φ L).natDegree ≤ m + 1 ∧
      coeff (operatorCoordChange m φ L) (m + 1) = 1 ∧ coeff (operatorCoordChange m φ L) m = 0) ↔
      L.natDegree ≤ m + 1 ∧ coeff L (m + 1) = 1 ∧ coeff L m = 0 := by
  rw [natDegree_operatorCoordChange]
  refine and_congr_right fun hdeg ↦ ?_
  rw [coeff_operatorCoordChange_succ φ hdeg, coeff_operatorCoordChange φ hdeg,
    Units.mul_right_eq_zero, EmbeddingLike.map_eq_one_iff, EmbeddingLike.map_eq_zero_iff]

variable (m)

/-- **The change of coordinate is natural in the coefficient ring.** A ring homomorphism
`ρ : R →+* S` acts on the operators over `R⸨X⸩` through their coefficients, since it commutes with
`d/dX`. -/
theorem map_operatorCoordChange {S : Type*} [CommRing S] [Invertible ((m + 1 : ℕ) : S)]
    (ρ : R →+* S) (φ : FormalCoordinate R)
    (L : (laurentSeriesAlgebraDerivation R).OperatorRing) :
    Derivation.OperatorRing.map (HahnSeries.mapRingHom ρ)
        (mapRingHom_laurentSeriesAlgebraDerivation ρ) (operatorCoordChange m φ L) =
      operatorCoordChange m (FormalCoordinate.map ρ φ)
        (Derivation.OperatorRing.map (HahnSeries.mapRingHom ρ)
          (mapRingHom_laurentSeriesAlgebraDerivation ρ) L) := by
  rw [operatorCoordChange_eq_densityPullback, operatorCoordChange_eq_densityPullback]
  exact map_densityPullback m _ _ _ _ (RingHom.ext fun f ↦ mapRingHom_substAlgEquiv ρ φ f)
    (by rw [← RingHom.toMonoidHom_eq_coe, FormalCoordinate.map_derivativeUnit]) L

variable {m}

private theorem coeff_operatorCoordChange_mem_range (φ : FormalCoordinate R)
    {L : (laurentSeriesAlgebraDerivation R).OperatorRing}
    (hL : ∀ k, coeff L k ∈ (HahnSeries.ofPowerSeries ℤ R).range) (k : ℕ) :
    coeff (operatorCoordChange m φ L) k ∈ (HahnSeries.ofPowerSeries ℤ R).range := by
  let : Invertible ((m + 1 : ℕ) : R⟦X⟧) := IsScalarTower.invertibleAlgebraCoeNat R R⟦X⟧ (m + 1)
  have hd (f : R⟦X⟧) : HahnSeries.ofPowerSeries ℤ R (d⁄dX f) =
      laurentSeriesAlgebraDerivation R (HahnSeries.ofPowerSeries ℤ R f) :=
    (laurentSeriesAlgebraDerivation_ofPowerSeries f).symm
  simp only [RingHom.mem_range'] at hL ⊢
  obtain ⟨P, rfl⟩ := (mem_range_map _ hd).2 hL
  have hσ (f : R⟦X⟧) : d⁄dX ((φ.substAlgEquiv : R⟦X⟧ →+* R⟦X⟧) f) =
      φ.isUnit_derivative_toPowerSeries.unit * (φ.substAlgEquiv : R⟦X⟧ →+* R⟦X⟧) (d⁄dX f) := by
    simp [PowerSeries.derivative_subst φ.hasSubst, mul_comm]
  rw [operatorCoordChange_eq_densityPullback]
  have h := map_densityPullback m hσ φ.laurentSeriesAlgebraDerivation_ringHom_substAlgEquiv hd hd
    (RingHom.ext fun f ↦ (substAlgEquiv_coe φ f).symm)
    (φ.derivativeUnit_eq_map φ.isUnit_derivative_toPowerSeries.unit_spec).symm P
  exact (mem_range_map _ hd).1 ⟨_, h⟩ k

/-- **Changes of coordinate preserve regular operators**: the coefficients of `L^φ` are power series
exactly when those of `L` are. -/
theorem coeff_operatorCoordChange_mem_range_iff {φ : FormalCoordinate R}
    {L : (laurentSeriesAlgebraDerivation R).OperatorRing} :
    (∀ k, coeff (operatorCoordChange m φ L) k ∈ (HahnSeries.ofPowerSeries ℤ R).range) ↔
      ∀ k, coeff L k ∈ (HahnSeries.ofPowerSeries ℤ R).range := by
  refine ⟨fun h ↦ ?_, coeff_operatorCoordChange_mem_range φ⟩
  simpa [← operatorCoordChange_symm] using coeff_operatorCoordChange_mem_range (m := m) φ⁻¹ h

end TauCeti.LaurentSeries
