/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
public import TauCeti.Topology.VectorBundle.LinearAction

/-!
# Restriction of scalars for linear actions on vector bundles

A group acting on a vector bundle by fibrewise `𝕜'`-linear isomorphisms also acts by fibrewise
`𝕜`-linear isomorphisms, for every field `𝕜` of scalars on the fibres for which `𝕜'`-linear maps are
`𝕜`-linear (`LinearMap.CompatibleSMul`), such as a subfield of `𝕜'`. So constructions for real
vector bundles, such as averages of metrics and connections over a compact group, apply to
complex-linear actions on complex vector bundles.

## Main definitions

* `TauCeti.LinearBundleAction.restrictScalars`: the `𝕜`-linear action underlying a `𝕜'`-linear one.
-/

public section

noncomputable section

open Bundle

namespace TauCeti.LinearBundleAction

variable (𝕜 : Type*) {𝕜' M F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module 𝕜 (E x)] [∀ x, Module 𝕜' (E x)] [∀ x, TopologicalSpace (E x)]
  [∀ x y, LinearMap.CompatibleSMul (E x) (E y) 𝕜 𝕜']
  {G : Type*} [Group G] [TopologicalSpace G] [MulAction G M]

/-- The `𝕜`-linear action underlying a `𝕜'`-linear action on a vector bundle, with the same fibre
maps. -/
def restrictScalars (Φ : LinearBundleAction 𝕜' F E G) : LinearBundleAction 𝕜 F E G where
  toFun g y := (Φ g y).restrictScalars' 𝕜
  map_one' s y := by simpa using Φ.map_one s y
  map_mul' g h s y := by simpa using Φ.map_mul g h s y
  continuous_symm' := by simpa using Φ.continuous_symm

@[simp]
theorem restrictScalars_apply (Φ : LinearBundleAction 𝕜' F E G) (g : G) (y : M) :
    Φ.restrictScalars 𝕜 g y = (Φ g y).restrictScalars' 𝕜 :=
  (rfl)

end TauCeti.LinearBundleAction
