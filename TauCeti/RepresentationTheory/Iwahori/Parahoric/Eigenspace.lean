/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic

/-!
# Parahoric eigenspaces of representations of `GL_m(K)`

Let `K` be a valued field with valuation subring `𝒪` and maximal ideal `𝔪`, and let `ρ` be a
representation of `GL_m(K)`. For a block labelling `τ : m → α` and a scalar function `c` on
`GL_m(K)`, the parahoric eigenspace consists of the vectors fixed by the image of the pro-unipotent
(pro-`p` for a nonarchimedean local field) Iwahori subgroup `TauCeti.iwahoriOne m 𝒪` on which every
element `k` of the image of the parahoric subgroup `TauCeti.parahoricSubgroup τ 𝔪` acts by `c k`.
No smoothness of `ρ` is assumed.

## Main definitions

* `Representation.parahoricEigenspace`: the parahoric eigenspace, as a submodule.

## Main results

* `Representation.mem_parahoricEigenspace_iff`: its membership characterization.

## References

* Adapted from `New.Patching.parahoricEigenspace` in
  `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` of
  [grh-lean](https://github.com/lsernau/grh-lean) (commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  generalized from `GL_N` over a local field with `ℂ`-coefficients to an arbitrary valued field `K`,
  coefficient ring `A`, and finite linearly ordered index type `m`.
-/

public section

open Matrix

namespace Representation

variable {A K Γ₀ V m α : Type*} [CommRing A] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module A V] [Fintype m] [LinearOrder m] [LinearOrder α]

/-- The **parahoric eigenspace** of a representation `ρ` of `GL_m(K)` for block labelling `τ` and
scalar function `c`: the submodule of pro-`p` Iwahori invariants on which every element `k` of
the parahoric subgroup `parahoricSubgroup τ 𝔪` acts by `c k`. -/
noncomputable def parahoricEigenspace (ρ : Representation A (GL m K) V)
    (τ : m → α) (c : GL m K → A) :
    Submodule A V :=
  invariants (ρ.comp ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype) ⊓
    ⨅ k ∈ (TauCeti.parahoricSubgroup τ
        (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
        (GeneralLinearGroup.map (algebraMap _ K)),
      Module.End.eigenspace (ρ k) (c k)

/-- Membership in `Representation.parahoricEigenspace`. -/
@[simp, grind =]
theorem mem_parahoricEigenspace_iff {ρ : Representation A (GL m K) V} {τ : m → α}
    {c : GL m K → A} {z : V} :
    z ∈ ρ.parahoricEigenspace τ c ↔
      z ∈ invariants (ρ.comp ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype) ∧
      ∀ k ∈ (TauCeti.parahoricSubgroup τ
        (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
        (GeneralLinearGroup.map (algebraMap _ K)), ρ k z = c k • z := by
  simp only [parahoricEigenspace, Submodule.mem_inf, Submodule.mem_iInf,
    Module.End.mem_eigenspace_iff]

end Representation
