/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Substitution.Basic

/-!
# Substituting a unit of `R⸨X⸩` into Laurent series

Let `R` be a commutative ring and `f ∈ R⟦X⟧` a power series that is a unit of `R⸨X⸩` and can be
substituted into power series (its constant coefficient is nilpotent, typically `0`). Every
Laurent series factors as `H = X ^ (ord H) P` with `P = H.powerSeriesPart` a power series, and
`TauCeti.LaurentSeries.substOfIsUnit` substitutes `f` into `H` by `H(f) = f ^ (ord H) P(f)`, the
integer power being taken in the unit group of `R⸨X⸩`.

Since `R⸨X⸩` is the localization of `R⟦X⟧` at the powers of `X`, and `X` goes to the unit `f`,
the substitution `P ↦ P(f)` of power series extends uniquely to a ring endomorphism of `R⸨X⸩`,
`TauCeti.LaurentSeries.substOfIsUnitRingHom`, and the formula above is this extension, whatever
the leading coefficients of `H` are. So the substitution extends `PowerSeries.subst`, sends
`c Xᵏ` to `c fᵏ` for every integer `k`, is additive and multiplicative, and commutes with every
ring homomorphism of coefficients.

Two substitutions into Laurent series were available before: over a field,
`TauCeti.LaurentSeries.substAlgHom` substitutes a nonzero series without constant coefficient,
and over a commutative ring, `TauCeti.LaurentSeries.substAlgEquiv` substitutes a formal
coordinate `u X + ⋯` with `u` a unit. Both agree with `substOfIsUnit`, which needs neither a field
nor a unit linear coefficient: over any commutative ring it substitutes `X ^ 2`, for instance.
This is the substitution in which the Lagrange inversion formula for Laurent series `H` and
integer exponents over a commutative ring, `n [Xⁿ] H(f) = [Xⁿ⁻¹] H′ φⁿ` for the solution of
`f = X φ(f)` with `φ` a unit, is formulated.

## Main definitions

* `TauCeti.LaurentSeries.substOfIsUnit hf H`: the substitution `H(f) = f ^ (ord H) P(f)` of a
  power series `f` that is a unit of `R⸨X⸩` into a Laurent series `H = X ^ (ord H) P`.
* `TauCeti.LaurentSeries.substOfIsUnitRingHom hf hs`: the same map as a ring endomorphism of
  `R⸨X⸩`, for `f` with nilpotent constant coefficient.

## Main results

* `TauCeti.LaurentSeries.isUnit_coe_of_isUnit_coeff_one`: a power series without constant
  coefficient whose linear coefficient is a unit is a unit of `R⸨X⸩`.
* `TauCeti.LaurentSeries.substOfIsUnit_coe`: on power series, `substOfIsUnit` is
  `PowerSeries.subst`.
* `TauCeti.LaurentSeries.substOfIsUnit_single`: it sends `c Xᵏ` to `c fᵏ` for every integer `k`.
* `TauCeti.LaurentSeries.substOfIsUnit_add`, `TauCeti.LaurentSeries.substOfIsUnit_mul`: it is
  additive and multiplicative.
* `TauCeti.LaurentSeries.substOfIsUnit_eq_substAlgEquiv`,
  `TauCeti.LaurentSeries.substOfIsUnit_eq_substAlgHom`: it agrees with the substitution of a
  formal coordinate, and over a field with the substitution of a nonzero series.
* `TauCeti.LaurentSeries.map_substOfIsUnit`: it commutes with ring homomorphisms of coefficients,
  applied to Laurent series by `HahnSeries.map`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999, §5.4,
  where Lagrange inversion is stated for Laurent series `H` and integer exponents.
-/

public section

open scoped LaurentSeries PowerSeries
open HahnSeries PowerSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R] {f : R⟦X⟧}

/-- A power series without constant coefficient whose linear coefficient is a unit is a unit of
`R⸨X⸩`: it is `X` times a unit power series. -/
theorem isUnit_coe_of_isUnit_coeff_one (h₀ : constantCoeff f = 0) (h₁ : IsUnit (coeff 1 f)) :
    IsUnit (f : R⸨X⸩) :=
  isUnit_coe_toPowerSeries ⟨f, h₀, h₁⟩

/-- Substitution of a power series `f` that is a unit of `R⸨X⸩` into a Laurent series `H`:
writing `H = X ^ (ord H) P` with `P = H.powerSeriesPart`, it is `H(f) = f ^ (ord H) P(f)`, the
integer power being taken in the unit group of `R⸨X⸩`. It is meant for `f` with nilpotent
(typically zero) constant coefficient, where it is a ring endomorphism of `R⸨X⸩` extending
`PowerSeries.subst` (`TauCeti.LaurentSeries.substOfIsUnitRingHom`). -/
noncomputable def substOfIsUnit (hf : IsUnit (f : R⸨X⸩)) (H : R⸨X⸩) : R⸨X⸩ :=
  ((hf.unit ^ H.order : R⸨X⸩ˣ) : R⸨X⸩) * ((H.powerSeriesPart.subst f : R⟦X⟧) : R⸨X⸩)

/-- The defining formula `H(f) = f ^ (ord H) P(f)` of `TauCeti.LaurentSeries.substOfIsUnit`. -/
theorem substOfIsUnit_def (hf : IsUnit (f : R⸨X⸩)) (H : R⸨X⸩) :
    substOfIsUnit hf H =
      ((hf.unit ^ H.order : R⸨X⸩ˣ) : R⸨X⸩) * ((H.powerSeriesPart.subst f : R⟦X⟧) : R⸨X⸩) :=
  (rfl)

/-- Substitution sends `0` to `0`, whatever `f` is. -/
@[simp]
theorem substOfIsUnit_zero (hf : IsUnit (f : R⸨X⸩)) : substOfIsUnit hf 0 = 0 := by
  simp [substOfIsUnit_def]

/-- Substitution of a power series `f` with nilpotent constant coefficient that is a unit of
`R⸨X⸩`, as a ring endomorphism of `R⸨X⸩`: the extension of `P ↦ P(f)` from `R⟦X⟧` to its
localization `R⸨X⸩` at the powers of `X`. Its values are those of
`TauCeti.LaurentSeries.substOfIsUnit` (`TauCeti.LaurentSeries.substOfIsUnitRingHom_apply`). -/
noncomputable def substOfIsUnitRingHom (hf : IsUnit (f : R⸨X⸩)) (hs : HasSubst f) :
    R⸨X⸩ →+* R⸨X⸩ :=
  IsLocalization.lift (M := Submonoid.powers (X : R⟦X⟧))
    (g := (ofPowerSeries ℤ R).comp (PowerSeries.substAlgHom (R := R) hs).toRingHom) (by
      rintro ⟨_, n, rfl⟩
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow,
        PowerSeries.substAlgHom_X hs] using hf.pow n)

private theorem substOfIsUnitRingHom_coe (hf : IsUnit (f : R⸨X⸩)) (hs : HasSubst f)
    (P : R⟦X⟧) : substOfIsUnitRingHom hf hs P = ((P.subst f : R⟦X⟧) : R⸨X⸩) := by
  rw [substOfIsUnitRingHom, ← _root_.LaurentSeries.coe_algebraMap, IsLocalization.lift_eq]
  simp [coe_substAlgHom]

/-- The ring endomorphism `substOfIsUnitRingHom` sends `Xᵏ` to `fᵏ`, for every integer `k`. -/
private theorem substOfIsUnitRingHom_single_one (hf : IsUnit (f : R⸨X⸩)) (hs : HasSubst f)
    (k : ℤ) : substOfIsUnitRingHom hf hs (single k 1) = ((hf.unit ^ k : R⸨X⸩ˣ) : R⸨X⸩) := by
  have hx : Units.map (substOfIsUnitRingHom hf hs : R⸨X⸩ →* R⸨X⸩) unitX = hf.unit :=
    Units.ext <| by
      rw [Units.coe_map, MonoidHom.coe_ofClass, val_unitX, ← PowerSeries.coe_X,
        substOfIsUnitRingHom_coe, subst_X hs, IsUnit.unit_spec]
  rw [← val_unitX_zpow, ← hx, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]

/-- The ring endomorphism `substOfIsUnitRingHom` is the substitution
`H(f) = f ^ (ord H) P(f)` of `TauCeti.LaurentSeries.substOfIsUnit`. -/
@[simp]
theorem substOfIsUnitRingHom_apply (hf : IsUnit (f : R⸨X⸩)) (hs : HasSubst f) (H : R⸨X⸩) :
    substOfIsUnitRingHom hf hs H = substOfIsUnit hf H := by
  conv_lhs => rw [← _root_.LaurentSeries.single_order_mul_powerSeriesPart H]
  rw [map_mul, substOfIsUnitRingHom_coe, substOfIsUnitRingHom_single_one, substOfIsUnit_def]

/-- On power series, substitution into Laurent series is `PowerSeries.subst`. -/
@[simp]
theorem substOfIsUnit_coe (hf : IsUnit (f : R⸨X⸩)) (hs : HasSubst f) (P : R⟦X⟧) :
    substOfIsUnit hf (P : R⸨X⸩) = ((P.subst f : R⟦X⟧) : R⸨X⸩) := by
  rw [← substOfIsUnitRingHom_apply hf hs, substOfIsUnitRingHom_coe]

/-- Substitution sends the monomial `c Xᵏ` to `c fᵏ`, for every integer `k`. -/
@[simp]
theorem substOfIsUnit_single (hf : IsUnit (f : R⸨X⸩)) (hs : HasSubst f) (k : ℤ) (c : R) :
    substOfIsUnit hf (single k c) = c • ((hf.unit ^ k : R⸨X⸩ˣ) : R⸨X⸩) := by
  have hC : substOfIsUnitRingHom hf hs (HahnSeries.C c) = HahnSeries.C c := by
    rw [← ofPowerSeries_C, substOfIsUnitRingHom_coe, subst_C, ← PowerSeries.C_apply]
  have hsingle : (single k c : R⸨X⸩) = HahnSeries.C c * single k 1 := by
    rw [HahnSeries.C_apply, single_mul_single, zero_add, mul_one]
  rw [← substOfIsUnitRingHom_apply hf hs, hsingle, map_mul, hC,
    substOfIsUnitRingHom_single_one, C_mul_eq_smul]

/-- Substitution into Laurent series is additive. -/
theorem substOfIsUnit_add (hf : IsUnit (f : R⸨X⸩)) (hs : HasSubst f) (H₁ H₂ : R⸨X⸩) :
    substOfIsUnit hf (H₁ + H₂) = substOfIsUnit hf H₁ + substOfIsUnit hf H₂ := by
  simp only [← substOfIsUnitRingHom_apply hf hs, map_add]

/-- Substitution into Laurent series is multiplicative. -/
theorem substOfIsUnit_mul (hf : IsUnit (f : R⸨X⸩)) (hs : HasSubst f) (H₁ H₂ : R⸨X⸩) :
    substOfIsUnit hf (H₁ * H₂) = substOfIsUnit hf H₁ * substOfIsUnit hf H₂ := by
  simp only [← substOfIsUnitRingHom_apply hf hs, map_mul]

/-- For a formal coordinate `φ = u X + ⋯`, `u` a unit, substitution into Laurent series is the
substitution automorphism `TauCeti.LaurentSeries.substAlgEquiv φ`. -/
theorem substOfIsUnit_eq_substAlgEquiv (φ : FormalCoordinate R)
    (hf : IsUnit (φ.toPowerSeries : R⸨X⸩)) (H : R⸨X⸩) :
    substOfIsUnit hf H = substAlgEquiv φ H := by
  rw [← substOfIsUnitRingHom_apply hf φ.hasSubst]
  exact congr($(ringHom_ext (f := substOfIsUnitRingHom hf φ.hasSubst)
    (g := (substAlgEquiv φ : R⸨X⸩ →+* R⸨X⸩)) fun P ↦ by
      rw [substOfIsUnitRingHom_coe]
      simp) H)

/-- Over a field, substitution into Laurent series is the substitution
`TauCeti.LaurentSeries.substAlgHom` of a nonzero series without constant coefficient. -/
theorem substOfIsUnit_eq_substAlgHom {K : Type*} [Field K] {f : K⟦X⟧} (hf : IsUnit (f : K⸨X⸩))
    (h₀ : constantCoeff f = 0) (hf₀ : f ≠ 0) (H : K⸨X⸩) :
    substOfIsUnit hf H = substAlgHom h₀ hf₀ H := by
  rw [← substOfIsUnitRingHom_apply hf (HasSubst.of_constantCoeff_zero' h₀)]
  exact congr($(ringHom_ext (f := substOfIsUnitRingHom hf (HasSubst.of_constantCoeff_zero' h₀))
    (g := (substAlgHom h₀ hf₀ : K⸨X⸩ →+* K⸨X⸩)) fun P ↦ by
      rw [substOfIsUnitRingHom_coe]
      simp) H)

/-- Substitution into Laurent series commutes with every ring homomorphism `φ : R →+* S` of
coefficients, applied to Laurent series by `HahnSeries.map` and to `f` by `PowerSeries.map`. -/
theorem map_substOfIsUnit {S : Type*} [CommRing S] (φ : R →+* S) (hf : IsUnit (f : R⸨X⸩))
    (hs : HasSubst f) (hf' : IsUnit ((f.map φ : S⟦X⟧) : S⸨X⸩)) (H : R⸨X⸩) :
    (substOfIsUnit hf H).map φ = substOfIsUnit hf' (H.map φ) := by
  -- `PowerSeries.map` is by definition `MvPowerSeries.map` over `Unit`, so the substitutability
  -- of `f.map φ` is that of the one-variable family `fun _ ↦ f` mapped by `φ`
  have hs' : HasSubst (f.map φ) := (MvPowerSeries.HasSubst.map hs.const φ).const_coeff ()
  rw [← substOfIsUnitRingHom_apply hf hs, ← substOfIsUnitRingHom_apply hf' hs',
    ← mapRingHom_apply, ← mapRingHom_apply]
  refine congr($(ringHom_ext (f := (mapRingHom φ).comp (substOfIsUnitRingHom hf hs))
    (g := (substOfIsUnitRingHom hf' hs').comp (mapRingHom φ)) fun P ↦ ?_) H)
  simp only [RingHom.comp_apply, substOfIsUnitRingHom_coe, mapRingHom_apply, map_ofPowerSeries]
  -- `PowerSeries.map` is by definition `MvPowerSeries.map` over `Unit`, the form in which
  -- Mathlib states `PowerSeries.map_subst`
  exact congrArg _ (map_subst hs P)

end TauCeti.LaurentSeries
