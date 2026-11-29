/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
import TauCeti.Algebra.Module.LinearMap.UnitSMul

/-!
# Translated images under equivariant maps

A linear map into a representation can be translated before applying an equivariant operator.
The resulting family is obtained by translating a single map in the target representation.
A unit normalization changes the vectors in the family, but not their image submodules.
In particular, one can compare normalized Poincaré maps with the unnormalized projections
when selecting translates whose images span a large subspace.

For the normalized Poincaré maps, take `P` to be the Poincaré map, `f` to be
`IntertwiningMap.centralAlgebraMul` for the central element `|G| • e₀`, and `c = c_B · c_ss⁻¹`.
Then `(c • f).translateComp P g` is the normalized translate;
`IntertwiningMap.range_translateComp_of_isUnit` identifies its image.
This application is motivated by `New.Data.coe_normalizedPoincare` and
`New.Data.range_normalizedPoincare` in `grh/src/New/Reduction/ShortAndEnough.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
-/

public section

namespace Representation.IntertwiningMap

section Semiring

variable {A G U V W : Type*} [Semiring A] [Monoid G]
  [AddCommMonoid U] [Module A U] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W] {ρ : Representation A G V} {σ : Representation A G W}

/-- Translate the values of `P` by `g`, then apply the equivariant map `f`.
The source of `P` need not carry a monoid action. -/
def translateComp (f : IntertwiningMap ρ σ) (P : U →ₗ[A] V) (g : G) : U →ₗ[A] W :=
  f.toLinearMap.comp ((ρ g).comp P)

/-- The translated composite as a composition of bundled linear maps on the source side. -/
theorem translateComp_def (f : IntertwiningMap ρ σ) (P : U →ₗ[A] V) (g : G) :
    f.translateComp P g = f.toLinearMap.comp ((ρ g).comp P) := (rfl)

/-- Evaluation of the translated composite. -/
@[simp] theorem translateComp_apply (f : IntertwiningMap ρ σ) (P : U →ₗ[A] V)
    (g : G) (u : U) : f.translateComp P g u = f (ρ g (P u)) := (rfl)

/-- Translating the zero source map gives the zero linear map. -/
@[simp] theorem translateComp_zero (f : IntertwiningMap ρ σ) (g : G) :
    f.translateComp (0 : U →ₗ[A] V) g = 0 := by
  simp only [translateComp_def, LinearMap.comp_zero]

/-- Applying the zero intertwiner after translating gives the zero linear map. -/
@[simp] theorem zero_translateComp (P : U →ₗ[A] V) (g : G) :
    (0 : IntertwiningMap ρ σ).translateComp P g = 0 := by
  simp only [translateComp_def, zero_toLinearMap, LinearMap.zero_comp]

/-- Translating after precomposing `P` is the same as precomposing its translated composite. -/
theorem translateComp_comp {U' : Type*} [AddCommMonoid U'] [Module A U']
    (f : IntertwiningMap ρ σ) (P : U →ₗ[A] V) (g : G) (i : U' →ₗ[A] U) :
    f.translateComp (P.comp i) g = (f.translateComp P g).comp i := by
  simp only [translateComp_def, LinearMap.comp_assoc]

/-- A translate indexed by `g * h` is obtained by acting by `g` on the `h`-translate. -/
theorem translateComp_mul (f : IntertwiningMap ρ σ) (P : U →ₗ[A] V) (g h : G) :
    f.translateComp P (g * h) = (σ g).comp (f.translateComp P h) := by
  simp only [translateComp_def, map_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc,
    f.isIntertwining_assoc]

/-- The identity translate is just the composite of `f` and `P`. -/
@[simp] theorem translateComp_one (f : IntertwiningMap ρ σ) (P : U →ₗ[A] V) :
    f.translateComp P 1 = f.toLinearMap.comp P := by
  ext u
  simp

/-- Each translate is obtained by acting on the identity translate in the target. -/
theorem translateComp_eq_comp_translateComp_one (f : IntertwiningMap ρ σ) (P : U →ₗ[A] V)
    (g : G) : f.translateComp P g = (σ g).comp (f.translateComp P 1) := by
  simpa only [mul_one] using f.translateComp_mul P g 1

/-- The image of a translated composite is the translate of the image of the composite. -/
theorem range_translateComp (f : IntertwiningMap ρ σ) (P : U →ₗ[A] V) (g : G) :
    (f.translateComp P g).range = (f.toLinearMap.comp P).range.map (σ g) := by
  rw [f.translateComp_eq_comp_translateComp_one, LinearMap.range_comp, translateComp_one]

end Semiring

section CommSemiring

variable {A G U V W : Type*} [CommSemiring A] [Monoid G]
  [AddCommMonoid U] [Module A U] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W] {ρ : Representation A G V} {σ : Representation A G W}

/-- Scaling the intertwiner scales the translated composite by the same scalar. -/
@[simp] theorem translateComp_smul (f : IntertwiningMap ρ σ) (c : A) (P : U →ₗ[A] V) (g : G) :
    (c • f).translateComp P g = c • f.translateComp P g := by
  rw [translateComp_def, toLinearMap_smul, LinearMap.smul_comp, translateComp_def]

/-- The image of the translated composite after scaling the intertwiner by a unit is the
translate of the unscaled composite's image. -/
theorem range_translateComp_of_isUnit (f : IntertwiningMap ρ σ) {c : A} (hc : IsUnit c)
    (P : U →ₗ[A] V) (g : G) :
    ((c • f).translateComp P g).range = (f.toLinearMap.comp P).range.map (σ g) := by
  rw [translateComp_smul, LinearMap.range_smul_of_isUnit _ hc, range_translateComp]

end CommSemiring

end Representation.IntertwiningMap
