/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The composition monoid of power series

Over a commutative ring `R`, the power series with zero constant coefficient form a monoid
`TauCeti.FormalSubstitution R` under composition: the product is `(φ * ψ) (X) = φ (ψ (X))` and the
identity is `X`. No condition is put on the linear coefficient, so a series such as `X²` is an
element. The invertible elements are exactly the formal coordinates: `φ` is a unit if and only if
its linear coefficient is a unit of `R`, and the group `TauCeti.FormalCoordinate R` is isomorphic to
the group of units of the monoid, inverses being Mathlib's compositional inverses
`PowerSeries.substInvOfIsUnit`.

By Stanley's Theorem 5.1.11, over a field of characteristic zero this monoid is anti-isomorphic to
the monoid of multiplicative functions on the lattices of set partitions under convolution.

## Main definitions

* `TauCeti.FormalSubstitution R`: the monoid of power series with zero constant coefficient under
  composition.
* `TauCeti.FormalSubstitution.linearCoeff`: the linear coefficient, as a homomorphism to `R`.
* `TauCeti.FormalSubstitution.map f`: base change along `f : R →+* S`.
* `TauCeti.FormalCoordinate.toFormalSubstitution`: the inclusion of the formal coordinates.
* `TauCeti.FormalCoordinate.equivUnitsFormalSubstitution`: the isomorphism from the formal
  coordinates onto the units of the composition monoid.

## Main results

* `TauCeti.FormalSubstitution.isUnit_iff`: an element is a unit exactly when its linear coefficient
  is a unit.
* `TauCeti.FormalSubstitution.toPowerSeries_val_inv`: the inverse of a unit is its compositional
  inverse `PowerSeries.substInvOfIsUnit`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press, 1999,
  §5.1, Theorem 5.1.11, and §5.4, Proposition 5.4.1.
* The monoid structure follows `EnumerativeCombinatorics.CompSeries` in the Lean formalization of
  that book by Colin Defant (Axiom Math),
  https://github.com/AxiomMath/EnumerativeCombinatorics, file
  `EnumerativeCombinatorics/PowerSeries/CompositionalInverse.lean`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0. The interface follows
  `TauCeti.FormalCoordinate`.
-/

public section

open PowerSeries

namespace TauCeti

/-- A formal substitution over `R`: a power series `φ` with zero constant coefficient, so that
`X ↦ φ` can be substituted into every power series. The linear coefficient is arbitrary. -/
@[ext]
structure FormalSubstitution (R : Type*) [CommRing R] where
  /-- The power series `φ` of the substitution `X ↦ φ`. -/
  toPowerSeries : R⟦X⟧
  constantCoeff_toPowerSeries : constantCoeff toPowerSeries = 0

namespace FormalSubstitution

variable {R : Type*} [CommRing R]

attribute [simp] constantCoeff_toPowerSeries

/-- A power series with zero constant coefficient can be substituted into any power series. -/
theorem hasSubst (φ : FormalSubstitution R) : HasSubst φ.toPowerSeries :=
  .of_constantCoeff_zero' φ.constantCoeff_toPowerSeries

@[simp]
theorem X_subst_toPowerSeries (φ : FormalSubstitution R) :
    (X : R⟦X⟧).subst φ.toPowerSeries = φ.toPowerSeries :=
  subst_X φ.hasSubst

/-- The product `φ * ψ` of formal substitutions is the composite `φ ∘ ψ`, the series `φ (ψ)`. -/
noncomputable instance : Mul (FormalSubstitution R) where
  mul φ ψ :=
    { toPowerSeries := φ.toPowerSeries.subst ψ.toPowerSeries
      constantCoeff_toPowerSeries :=
        constantCoeff_subst_eq_zero ψ.constantCoeff_toPowerSeries _ φ.constantCoeff_toPowerSeries }

/-- The identity substitution `X`. -/
noncomputable instance : One (FormalSubstitution R) where
  one := ⟨X, constantCoeff_X⟩

@[simp]
theorem toPowerSeries_mul (φ ψ : FormalSubstitution R) :
    (φ * ψ).toPowerSeries = φ.toPowerSeries.subst ψ.toPowerSeries := (rfl)

@[simp]
theorem toPowerSeries_one : (1 : FormalSubstitution R).toPowerSeries = X := (rfl)

/-- Substituting `φ` and then `ψ` is substituting the composite `φ ∘ ψ = φ * ψ`. -/
theorem subst_subst (φ ψ : FormalSubstitution R) (f : R⟦X⟧) :
    PowerSeries.subst ψ.toPowerSeries (f.subst φ.toPowerSeries) = f.subst (φ * ψ).toPowerSeries :=
  subst_comp_subst_apply φ.hasSubst ψ.hasSubst f

/-- The power series with zero constant coefficient form a monoid under composition. -/
noncomputable instance : Monoid (FormalSubstitution R) where
  mul_assoc φ ψ χ := FormalSubstitution.ext (subst_subst ψ χ _)
  one_mul φ := by
    ext1
    simp
  mul_one φ := by
    ext1
    simp

/-- The linear coefficient of a formal substitution, as a homomorphism to the multiplicative
monoid of `R`. -/
noncomputable def linearCoeff : FormalSubstitution R →* R where
  toFun φ := coeff 1 φ.toPowerSeries
  map_one' := by simp
  map_mul' φ ψ := by simp [coeff_one_subst ψ.constantCoeff_toPowerSeries]

@[simp]
theorem linearCoeff_apply (φ : FormalSubstitution R) :
    linearCoeff φ = coeff 1 φ.toPowerSeries := (rfl)

section map

variable {S : Type*} [CommRing S]

/-- Base change of formal substitutions along a ring homomorphism `f : R →+* S`, applying `f` to
every coefficient. It is a monoid homomorphism since base change commutes with composition. -/
noncomputable def map (f : R →+* S) : FormalSubstitution R →* FormalSubstitution S where
  toFun φ :=
    { toPowerSeries := PowerSeries.map f φ.toPowerSeries
      constantCoeff_toPowerSeries := by simp }
  map_one' := FormalSubstitution.ext (map_X f)
  map_mul' φ ψ := FormalSubstitution.ext <| by
    -- `PowerSeries.map` is by definition `MvPowerSeries.map` over `Unit`, the form in which
    -- Mathlib states `PowerSeries.map_subst`
    exact map_subst ψ.hasSubst _

@[simp]
theorem toPowerSeries_map (f : R →+* S) (φ : FormalSubstitution R) :
    (map f φ).toPowerSeries = PowerSeries.map f φ.toPowerSeries := (rfl)

/-- Base change of formal substitutions along the identity changes nothing. -/
@[simp]
theorem map_id : map (RingHom.id R) = MonoidHom.id (FormalSubstitution R) :=
  MonoidHom.ext fun φ ↦ FormalSubstitution.ext <| by simp

/-- Successive base changes of a formal substitution agree with base change along the
composite. -/
theorem map_comp {T : Type*} [CommRing T] (f : R →+* S) (g : S →+* T)
    (φ : FormalSubstitution R) : map (g.comp f) φ = map g (map f φ) :=
  FormalSubstitution.ext <| by ext; simp

end map

end FormalSubstitution

variable {R : Type*} [CommRing R]

/-- The inclusion of the group of formal coordinates in the composition monoid, forgetting that
the linear coefficient is a unit. -/
def FormalCoordinate.toFormalSubstitution : FormalCoordinate R →* FormalSubstitution R where
  toFun φ := ⟨φ.toPowerSeries, φ.constantCoeff_toPowerSeries⟩
  map_one' := FormalSubstitution.ext <| by simp
  map_mul' φ ψ := FormalSubstitution.ext <| by simp

@[simp]
theorem FormalCoordinate.toPowerSeries_toFormalSubstitution (φ : FormalCoordinate R) :
    (toFormalSubstitution φ).toPowerSeries = φ.toPowerSeries := (rfl)

/-- A formal coordinate is determined by its image in the composition monoid. -/
theorem FormalCoordinate.toFormalSubstitution_injective :
    Function.Injective (toFormalSubstitution : FormalCoordinate R →* FormalSubstitution R) :=
  fun φ ψ h ↦ FormalCoordinate.ext <| by
    simpa using congrArg FormalSubstitution.toPowerSeries h

/-- The inclusion of the formal coordinates commutes with base change. -/
@[simp]
theorem FormalSubstitution.map_toFormalSubstitution {S : Type*} [CommRing S] (f : R →+* S)
    (φ : FormalCoordinate R) :
    map f φ.toFormalSubstitution = (FormalCoordinate.map f φ).toFormalSubstitution :=
  FormalSubstitution.ext <| by simp

/-- A power series with zero constant coefficient is invertible under composition exactly when its
linear coefficient is a unit. -/
theorem FormalSubstitution.isUnit_iff (φ : FormalSubstitution R) :
    IsUnit φ ↔ IsUnit (coeff 1 φ.toPowerSeries) :=
  ⟨fun h ↦ h.map linearCoeff, fun h ↦
    (Group.isUnit (⟨φ.toPowerSeries, φ.constantCoeff_toPowerSeries, h⟩ : FormalCoordinate R)).map
      FormalCoordinate.toFormalSubstitution⟩

/-- The group of formal coordinates is the group of units of the composition monoid. -/
noncomputable def FormalCoordinate.equivUnitsFormalSubstitution :
    FormalCoordinate R ≃* (FormalSubstitution R)ˣ where
  __ := toFormalSubstitution.toHomUnits
  invFun u :=
    { toPowerSeries := u.val.toPowerSeries
      constantCoeff_toPowerSeries := u.val.constantCoeff_toPowerSeries
      isUnit_coeff_one := u.val.isUnit_iff.mp u.isUnit }
  left_inv φ := FormalCoordinate.ext <| by simp
  right_inv u := Units.ext <| FormalSubstitution.ext <| by simp

@[simp]
theorem FormalCoordinate.val_equivUnitsFormalSubstitution (φ : FormalCoordinate R) :
    (equivUnitsFormalSubstitution φ : FormalSubstitution R) = φ.toFormalSubstitution := (rfl)

@[simp]
theorem FormalCoordinate.toPowerSeries_equivUnitsFormalSubstitution_symm
    (u : (FormalSubstitution R)ˣ) :
    (equivUnitsFormalSubstitution.symm u).toPowerSeries = u.val.toPowerSeries := (rfl)

/-- The identification of the formal coordinates with the units of the composition monoid commutes
with base change. -/
@[simp]
theorem FormalCoordinate.map_equivUnitsFormalSubstitution {S : Type*} [CommRing S] (f : R →+* S)
    (φ : FormalCoordinate R) :
    Units.map (FormalSubstitution.map f) (equivUnitsFormalSubstitution φ) =
      equivUnitsFormalSubstitution (map f φ) :=
  Units.ext <| by simp

/-- The formal coordinate underlying a unit of the composition monoid commutes with base
change. -/
@[simp]
theorem FormalCoordinate.map_equivUnitsFormalSubstitution_symm {S : Type*} [CommRing S]
    (f : R →+* S) (u : (FormalSubstitution R)ˣ) :
    map f (equivUnitsFormalSubstitution.symm u) =
      equivUnitsFormalSubstitution.symm (Units.map (FormalSubstitution.map f) u) :=
  FormalCoordinate.ext <| by simp

/-- The inverse of a unit of the composition monoid is its compositional inverse. -/
@[simp]
theorem FormalSubstitution.toPowerSeries_val_inv (u : (FormalSubstitution R)ˣ) :
    u⁻¹.val.toPowerSeries =
      u.val.toPowerSeries.substInvOfIsUnit (u.val.isUnit_iff.mp u.isUnit) := by
  refine eq_substInvOfIsUnit_of_subst_eq_X _ u.val.constantCoeff_toPowerSeries
    (u.val.isUnit_iff.mp u.isUnit) u⁻¹.val.hasSubst ?_
  rw [← toPowerSeries_mul, Units.mul_inv, toPowerSeries_one]

end TauCeti
