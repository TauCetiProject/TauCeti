/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Aut
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
import TauCeti.Algebra.Ring.Aut

/-!
# Ring automorphisms acting on formal coordinates

The automorphism group `RingAut R` of a commutative ring `R` acts on the group
`TauCeti.FormalCoordinate R` of formal coordinates over `R` by applying an automorphism to every
coefficient. The semidirect product `FormalCoordinate R ⋊ RingAut R` is the group of semilinear
coordinate changes over `R`, with product `(φ, σ) (ψ, τ) = (φ ∘ σ(ψ), σ τ)`.

## Main definitions

* `TauCeti.FormalCoordinate.mapRingAut`: the action of `RingAut R` on formal coordinates by base
  change of coefficients.
* `TauCeti.SemilinearFormalCoordinate R`: the group `FormalCoordinate R ⋊ RingAut R` of semilinear
  coordinate changes.

## References

* P. G. Goerss, *Realizing families of Landweber exact homology theories*, §1.
-/

public section

noncomputable section

namespace TauCeti

variable {R : Type*} [CommRing R]

namespace FormalCoordinate

variable (R) in
/-- Ring automorphisms of `R` act on formal coordinates over `R` by applying the automorphism to
every coefficient. -/
def mapRingAut : RingAut R →* MulAut (FormalCoordinate R) where
  toFun σ := (map (σ : R →+* R)).toMulEquiv (map (σ.symm : R →+* R))
    (MonoidHom.ext fun φ ↦ by simp [← map_comp])
    (MonoidHom.ext fun φ ↦ by simp [← map_comp])
  map_one' := MulEquiv.ext fun φ ↦ by
    rw [MonoidHom.toMulEquiv_apply, RingAut.toRingHom_one, map_id, MulAut.one_apply,
      MonoidHom.id_apply]
  map_mul' σ τ := MulEquiv.ext fun φ ↦ by
    rw [MulAut.mul_apply, MonoidHom.toMulEquiv_apply, MonoidHom.toMulEquiv_apply,
      MonoidHom.toMulEquiv_apply, RingAut.toRingHom_mul, map_comp]

/-- The automorphism of formal coordinates given by `σ` is base change along `σ`. -/
@[simp]
theorem mapRingAut_apply (σ : RingAut R) (φ : FormalCoordinate R) :
    mapRingAut R σ φ = map (σ : R →+* R) φ :=
  (rfl)

/-- The inverse of the automorphism of formal coordinates given by `σ` is base change along the
inverse of `σ`. -/
@[simp]
theorem mapRingAut_symm_apply (σ : RingAut R) (φ : FormalCoordinate R) :
    (mapRingAut R σ).symm φ = map (σ.symm : R →+* R) φ :=
  (rfl)

end FormalCoordinate

variable (R) in
/-- The group of semilinear formal coordinate changes over `R`: the semidirect product
`FormalCoordinate R ⋊ RingAut R`, with product `(φ, σ) (ψ, τ) = (φ ∘ σ(ψ), σ τ)`, where `σ(ψ)`
applies `σ` to the coefficients of `ψ`. It acts on formal group laws over `R` by
`(φ, σ) • F = φ • F.map σ`. -/
abbrev SemilinearFormalCoordinate : Type _ :=
  FormalCoordinate R ⋊[FormalCoordinate.mapRingAut R] RingAut R

end TauCeti
