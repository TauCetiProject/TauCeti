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
Scaling a map by a unit leaves its image submodule unchanged.
This is useful when selecting translates whose images span a large subspace.

For a representation `ρ` of `G` over a commutative semiring `A`, a central element `z` of the
monoid algebra `A[G]` gives the endointertwiner `f := IntertwiningMap.centralAlgebraMul ρ hz`,
where `hz` witnesses centrality. For a linear map `P` into the space of `ρ`, a unit scalar `c`,
and `g : G`, `IntertwiningMap.range_smul_translateComp_of_isUnit` identifies the image of
`(c • f).translateComp P g` with `(f.toLinearMap.comp P).range.map (ρ g)`.
The motivating application to normalized Poincaré maps comes from
`New.Data.coe_normalizedPoincare` and `New.Data.range_normalizedPoincare` in
`grh/src/New/Reduction/ShortAndEnough.lean` of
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

/-- Applying a sum of intertwiners after translating adds their translated composites. -/
theorem add_translateComp (f h : IntertwiningMap ρ σ) (P : U →ₗ[A] V) (g : G) :
    (f + h).translateComp P g = f.translateComp P g + h.translateComp P g := by
  simp only [translateComp_def, add_toLinearMap, LinearMap.add_comp]

/-- Translating a sum of source maps adds their translated composites. -/
theorem translateComp_add (f : IntertwiningMap ρ σ) (P Q : U →ₗ[A] V) (g : G) :
    f.translateComp (P + Q) g = f.translateComp P g + f.translateComp Q g := by
  simp only [translateComp_def, LinearMap.comp_add]

/-- Scaling the source map by a compatible scalar scales the translated composite. -/
theorem translateComp_smul {S : Type*} [DistribSMul S V] [SMulCommClass A S V]
    [DistribSMul S W] [SMulCommClass A S W] [LinearMap.CompatibleSMul V W S A]
    (f : IntertwiningMap ρ σ) (c : S) (P : U →ₗ[A] V) (g : G) :
    f.translateComp (c • P) g = c • f.translateComp P g := by
  ext u
  simpa only [translateComp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    toLinearMap_apply] using (f.toLinearMap.comp (ρ g)).map_smul_of_tower c (P u)

/-- With the identity intertwiner, the translated composite is just the translated source map. -/
@[simp] theorem id_translateComp (P : U →ₗ[A] V) (g : G) :
    (IntertwiningMap.id ρ).translateComp P g = (ρ g).comp P := by
  simp only [translateComp_def, toLinearMap_id, LinearMap.id_comp]

/-- With the identity source map, apply the intertwiner directly to the translate. -/
@[simp] theorem translateComp_id (f : IntertwiningMap ρ σ) (g : G) :
    f.translateComp LinearMap.id g = f.toLinearMap.comp (ρ g) := by
  simp only [translateComp_def, LinearMap.comp_id]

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
theorem smul_translateComp (f : IntertwiningMap ρ σ) (c : A) (P : U →ₗ[A] V) (g : G) :
    (c • f).translateComp P g = c • f.translateComp P g := by
  rw [translateComp_def, toLinearMap_smul, LinearMap.smul_comp, translateComp_def]

/-- The image of the translated composite after scaling the intertwiner by a unit is the
translate of the unscaled composite's image. -/
@[simp↓] -- Remove the normalization before simplifying `translateComp` at `1` or `LinearMap.id`.
theorem range_smul_translateComp_of_isUnit (f : IntertwiningMap ρ σ) {c : A} (hc : IsUnit c)
    (P : U →ₗ[A] V) (g : G) :
    ((c • f).translateComp P g).range = (f.toLinearMap.comp P).range.map (σ g) := by
  rw [smul_translateComp, LinearMap.range_smul_of_isUnit _ hc, range_translateComp]

end CommSemiring

end Representation.IntertwiningMap
