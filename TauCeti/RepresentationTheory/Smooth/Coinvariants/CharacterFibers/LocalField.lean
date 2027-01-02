/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.CharacterReflexive
public import TauCeti.RepresentationTheory.Smooth.Coinvariants.CharacterFibers.Basic
import TauCeti.LinearAlgebra.Matrix.Dual.Basic

/-!
# Averaging against characters of a vector space over a local field

Let `B` be a nondegenerate bilinear form on a finite-dimensional vector space `V` over a
nonarchimedean local field `F`, and let `ψ` be a nontrivial locally constant character of `F` with
values in the units of a commutative ring `A`. If the values of `ψ` other than `1` differ from `1`
by units, as they do when `A` is a field, then vectors of smooth representations of `V` over `A` can
be averaged against the characters `x ↦ ψ (B x y)`
(`LinearMap.IsAveragingPairing`). Hence the results of
`TauCeti.RepresentationTheory.Smooth.Coinvariants.CharacterFibers.Basic` apply to these
representations.

## Main results

* `LinearMap.BilinForm.Nondegenerate.isAveragingPairing`: the pairing `(x, y) ↦ ψ (B x y)` is
  adapted to averaging.
* `TauCeti.isAveragingPairing_dotProductBilin`: the case of the dot product on `ι → F`.
-/

public section

open Topology

/-- A nondegenerate form on a finite-dimensional vector space over a nonarchimedean local field and
a nontrivial locally constant character, whose values other than `1` differ from `1` by units, are
adapted to averaging. -/
theorem LinearMap.BilinForm.Nondegenerate.isAveragingPairing {F V A : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] [TopologicalSpace V] [IsModuleTopology F V] [CommRing A]
    {ψ : AddChar F Aˣ} {B : LinearMap.BilinForm F V} (hB : B.Nondegenerate)
    (h0 : {x | ψ x = 1} ∈ 𝓝 (0 : F)) (h1 : ψ ≠ 1) (hψ : ∀ r, ψ r ≠ 1 → IsUnit ((ψ r : A) - 1)) :
    B.IsAveragingPairing ψ where
  hasCharacterReflexiveSubgroups := hB.hasCharacterReflexiveSubgroups h0 h1
  setOf_apply_eq_one_mem_nhds x :=
    ((IsModuleTopology.continuous_of_linearMap (B x)).tendsto' 0 0 (map_zero _)) h0
  isUnit_sub_one := hψ

/-- The dot product on a finite-dimensional coordinate space over a nonarchimedean local field is
adapted to averaging, for a nontrivial locally constant character whose values other than `1` differ
from `1` by units. -/
theorem TauCeti.isAveragingPairing_dotProductBilin {F ι A : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Fintype ι] [CommRing A]
    {ψ : AddChar F Aˣ} (h0 : {x | ψ x = 1} ∈ 𝓝 (0 : F)) (h1 : ψ ≠ 1)
    (hψ : ∀ r, ψ r ≠ 1 → IsUnit ((ψ r : A) - 1)) :
    (dotProductBilin F F : (ι → F) →ₗ[F] (ι → F) →ₗ[F] F).IsAveragingPairing ψ := by
  classical
  exact LinearMap.BilinForm.Nondegenerate.isAveragingPairing
    (TauCeti.dotProductBilin_isPerfPair F ι).nondegenerate h0 h1 hψ
