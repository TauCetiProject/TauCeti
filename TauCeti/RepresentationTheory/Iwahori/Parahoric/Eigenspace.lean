/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation

/-!
# Parahoric eigenspaces

For `GL_m(K)` over a valued field `K` with valuation subring `𝒪` and finite linearly ordered index
type `m`, let `I₁` be the image in `GL_m(K)` of the pro-unipotent (pro-`p` for a nonarchimedean
local field) Iwahori subgroup `TauCeti.iwahoriOne m 𝒪`, and for a block labelling `τ : m → α` let
`P` be the image of `TauCeti.parahoricSubgroup τ (IsLocalRing.maximalIdeal 𝒪)`.
`Representation.parahoricEigenspace ρ τ c` is the submodule of `I₁`-fixed vectors on which every
`k ∈ P` acts by the scalar `c k`.

## Main definitions

* `Representation.parahoricEigenspace`: the submodule of `I₁`-fixed vectors on which a parahoric
  subgroup acts by a given scalar function.

## Main results

* `Representation.parahoricEigenspace_def`: equality of `parahoricEigenspace` with its defining
  submodule infimum.
* `Representation.mem_parahoricEigenspace_iff`: membership in `parahoricEigenspace`.

## References

* Adapted from `New.Patching.parahoricEigenspace` in
  `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), generalized from
  `GL_N` over a local field with `ℂ`-coefficients to an arbitrary valued field `K`, coefficient
  ring `A`, and finite linearly ordered index type `m`.
-/

public section

open Matrix

namespace Representation

variable {A K Γ₀ V m α : Type*} [CommRing A] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module A V] [Fintype m] [LinearOrder m] [LinearOrder α]

/-- The submodule of vectors fixed by the pro-`p` Iwahori subgroup `I₁` on which each `k` in the
parahoric subgroup for the block labelling `τ` acts by the scalar `c k`. -/
noncomputable def parahoricEigenspace (ρ : Representation A (GL m K) V) (τ : m → α)
    (c : GL m K → A) : Submodule A V :=
  invariants (ρ.comp ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K))).subtype) ⊓
    ⨅ k ∈ (TauCeti.parahoricSubgroup τ
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K)),
      (ρ k).eqLocus (c k • LinearMap.id)

/-- Submodule-level characterization of `parahoricEigenspace` as the intersection of the
`I₁`-invariants with the eigenspaces of elements of the parahoric subgroup. -/
theorem parahoricEigenspace_def (ρ : Representation A (GL m K) V) (τ : m → α)
    (c : GL m K → A) :
    ρ.parahoricEigenspace τ c =
      invariants (ρ.comp ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype) ⊓
        ⨅ k ∈ (TauCeti.parahoricSubgroup τ
          (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
          (GeneralLinearGroup.map (algebraMap _ K)),
          (ρ k).eqLocus (c k • LinearMap.id) := (rfl)

/-- A vector lies in `ρ.parahoricEigenspace τ c` if and only if it is fixed by the pro-`p` Iwahori
subgroup `I₁` and every element `k` of the parahoric subgroup for `τ` acts on it by `c k`. -/
@[simp, grind =]
theorem mem_parahoricEigenspace_iff {ρ : Representation A (GL m K) V} {τ : m → α}
    {c : GL m K → A} {v : V} :
    v ∈ ρ.parahoricEigenspace τ c ↔
      v ∈ invariants (ρ.comp ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype) ∧
      ∀ k ∈ (TauCeti.parahoricSubgroup τ
        (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
        (GeneralLinearGroup.map (algebraMap _ K)),
        ρ k v = c k • v := by
  simp [parahoricEigenspace]

end Representation
