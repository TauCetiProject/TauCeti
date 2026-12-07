/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic

/-!
# Formal coordinates as a semidirect product `𝔾_m ⋉ Aut⁺(O)`

Over a commutative ring `R`, the linear coefficient `φ ↦ φ'(0)` is a surjective homomorphism
from the group `Aut(O)(R)` of formal coordinates onto `Rˣ`. Its kernel is the group
`Aut⁺(O)(R)` of strict coordinates `X + ∑ bᵢ X^(i + 1)`, and the homotheties `X ↦ u X` split it.
Hence `Aut(O)(R)` is the semidirect product `Aut⁺(O)(R) ⋊ Rˣ`, in which `u` acts on strict
coordinates by conjugation by its homothety, `φ ↦ u φ(u⁻¹ X)`, multiplying `bᵢ` by `u⁻ⁱ`. The
decomposition is natural in `R`: base change of coefficients preserves strict coordinates and
homotheties.

This file packages the linear coefficient as a group extension
`1 → Aut⁺(O)(R) → Aut(O)(R) → Rˣ → 1` with the homothety splitting, and obtains the semidirect
product decomposition from Mathlib's `GroupExtension.Splitting.semidirectProductMulEquiv`.

## Main definitions

* `TauCeti.FormalCoordinate.linearCoeffGroupExtension R`: the extension of `Rˣ` by the strict
  coordinates given by the linear coefficient.
* `TauCeti.FormalCoordinate.homothetySplitting R`: its splitting by the homotheties.
* `TauCeti.FormalCoordinate.homothetyConj R`: the action of `Rˣ` on strict coordinates by
  conjugation by homotheties.
* `TauCeti.FormalCoordinate.semidirectProductMulEquiv R`: the isomorphism
  `Aut⁺(O)(R) ⋊ Rˣ ≃* Aut(O)(R)`, sending `(φ, u)` to `φ ∘ (u X)`.

## Main results

* `TauCeti.FormalCoordinate.homothetyConj_strictCoeffsEquiv`: `u` acts on the strict coordinate
  `X + ∑ bᵢ X^(i + 1)` by `bᵢ ↦ u⁻ⁱ bᵢ`.
* `TauCeti.FormalCoordinate.map_semidirectProductMulEquiv`: the decomposition is natural in the
  coefficients.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge University Press (2007),
  §3.5.3.
-/

public section

open PowerSeries

namespace TauCeti.FormalCoordinate

variable (R : Type*) [CommRing R]

/-- The linear coefficient presents the formal coordinates over `R` as an extension of `Rˣ` by
the strict coordinates `X + ∑ bᵢ X^(i + 1)`. -/
noncomputable def linearCoeffGroupExtension :
    GroupExtension (linearCoeff (R := R)).ker (FormalCoordinate R) Rˣ where
  inl := (linearCoeff (R := R)).ker.subtype
  rightHom := linearCoeff
  inl_injective := Subtype.val_injective
  range_inl_eq_ker_rightHom := Subgroup.range_subtype _
  rightHom_surjective u := ⟨homothety u, linearCoeff_homothety u⟩

@[simp]
theorem linearCoeffGroupExtension_inl_apply (φ : (linearCoeff (R := R)).ker) :
    (linearCoeffGroupExtension R).inl φ = φ :=
  (rfl)

@[simp]
theorem linearCoeffGroupExtension_rightHom :
    (linearCoeffGroupExtension R).rightHom = linearCoeff :=
  (rfl)

/-- The homotheties `X ↦ u X` split the linear coefficient. -/
noncomputable def homothetySplitting : (linearCoeffGroupExtension R).Splitting where
  __ := homothety
  rightInverse_rightHom := linearCoeff_homothety

@[simp]
theorem homothetySplitting_apply (u : Rˣ) : homothetySplitting R u = homothety u :=
  (rfl)

/-- The action of `Rˣ` on the strict coordinates by conjugation by homotheties,
`φ ↦ homothety u * φ * homothety u⁻¹`. -/
noncomputable def homothetyConj : Rˣ →* MulAut (linearCoeff (R := R)).ker :=
  (homothetySplitting R).conjAct

variable {R}

/-- The action of `u` on a strict coordinate `φ` is the coordinate `u φ(u⁻¹ X)`. -/
@[simp]
theorem coe_homothetyConj_apply (u : Rˣ) (φ : (linearCoeff (R := R)).ker) :
    (homothetyConj R u φ : FormalCoordinate R) = homothety u * φ * homothety u⁻¹ := by
  rw [map_inv]
  exact (linearCoeffGroupExtension R).inl_conjAct_comm (e := homothety u)

/-- The unit `u` acts on the strict coordinate `X + ∑ bᵢ X^(i + 1)` by multiplying `bᵢ` by
`u⁻ⁱ`. -/
theorem homothetyConj_strictCoeffsEquiv (u : Rˣ) (b : ℕ+ → R) :
    homothetyConj R u (strictCoeffsEquiv b) =
      strictCoeffsEquiv fun i ↦ ((u⁻¹ : Rˣ) : R) ^ (i : ℕ) * b i := by
  refine Subtype.ext ?_
  rw [coe_homothetyConj_apply, coe_strictCoeffsEquiv_apply, coe_strictCoeffsEquiv_apply,
    ← homothety_inv_mul_ofStrictCoeffs_mul_homothety, inv_inv]

variable (R) in
/-- **Formal coordinates form a semidirect product `𝔾_m ⋉ Aut⁺(O)`**: the pair of a strict
coordinate `φ` and a unit `u` corresponds to the coordinate `φ ∘ (u X)`, and every formal
coordinate decomposes uniquely in this way. -/
noncomputable def semidirectProductMulEquiv :
    (linearCoeff (R := R)).ker ⋊[homothetyConj R] Rˣ ≃* FormalCoordinate R :=
  (homothetySplitting R).semidirectProductMulEquiv

@[simp]
theorem semidirectProductMulEquiv_apply (x : (linearCoeff (R := R)).ker ⋊[homothetyConj R] Rˣ) :
    semidirectProductMulEquiv R x = x.left * homothety x.right :=
  (rfl)

/-- The unit component of a formal coordinate is its linear coefficient. -/
@[simp]
theorem semidirectProductMulEquiv_symm_apply_right (φ : FormalCoordinate R) :
    ((semidirectProductMulEquiv R).symm φ).right = linearCoeff φ :=
  (rfl)

/-- The strict component of a formal coordinate `φ` is `φ ∘ (u⁻¹ X)`, where `u` is the linear
coefficient of `φ`. -/
@[simp]
theorem coe_semidirectProductMulEquiv_symm_apply_left (φ : FormalCoordinate R) :
    (((semidirectProductMulEquiv R).symm φ).left : FormalCoordinate R) =
      φ * homothety (linearCoeff φ)⁻¹ := by
  have h := semidirectProductMulEquiv_apply ((semidirectProductMulEquiv R).symm φ)
  rw [MulEquiv.apply_symm_apply, semidirectProductMulEquiv_symm_apply_right] at h
  rw [map_inv, eq_mul_inv_iff_mul_eq, ← h]

/-- Base change of coefficients along `f` maps strict coordinates to strict coordinates. -/
theorem map_mem_ker_linearCoeff {S : Type*} [CommRing S] (f : R →+* S) {φ : FormalCoordinate R}
    (hφ : φ ∈ (linearCoeff (R := R)).ker) : map f φ ∈ (linearCoeff (R := S)).ker := by
  rw [MonoidHom.mem_ker] at hφ ⊢
  rw [linearCoeff_map, hφ, map_one]

/-- **The decomposition `Aut(O) = 𝔾_m ⋉ Aut⁺(O)` is natural in the coefficients**: base change
along `f` sends the coordinate of a pair `(φ, u)` to the coordinate of `(map f φ, f u)`. -/
theorem map_semidirectProductMulEquiv {S : Type*} [CommRing S] (f : R →+* S)
    (x : (linearCoeff (R := R)).ker ⋊[homothetyConj R] Rˣ) :
    map f (semidirectProductMulEquiv R x) =
      semidirectProductMulEquiv S
        ⟨⟨map f x.left, map_mem_ker_linearCoeff f x.left.property⟩, Units.map f x.right⟩ := by
  rw [semidirectProductMulEquiv_apply, semidirectProductMulEquiv_apply, map_mul, map_homothety]

end TauCeti.FormalCoordinate
