/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.IsometricAction
public import TauCeti.Topology.VectorBundle.LinearAction

/-!
# Isometric actions as continuous linear actions

An action `Φ` of a group `G` on a vector bundle `E → M` by fibrewise linear isometries
(`TauCeti.IsometricBundleAction`) is an action by linear isomorphisms of the fibres. The definition
of an isometric action only asks each `Φ g` to be continuous in charts, for fixed `g`. When
`(g, v) ↦ g⁻¹ • v` is continuous on `G × E`, jointly in `g` and `v`, forgetting the metric gives a
continuous linear action (`TauCeti.LinearBundleAction`) with the same fibre maps
(`TauCeti.IsometricBundleAction.toLinearBundleAction`).

## Main definitions

* `TauCeti.IsometricBundleAction.toLinearBundleAction`: a jointly continuous isometric action as a
  continuous linear action.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1 (`G`-vector bundles).
-/

public section

noncomputable section

open Bundle

namespace TauCeti.IsometricBundleAction

variable {𝕜 M F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {G : Type*} [Group G] [TopologicalSpace G] [MulAction G M]

/-- An action by fibrewise linear isometries for which `(g, v) ↦ g⁻¹ • v` is continuous on `G × E`,
as a continuous action by linear isomorphisms of the fibres. -/
def toLinearBundleAction (Φ : IsometricBundleAction 𝕜 F E G)
    (hΦ : Continuous fun q : G × TotalSpace F E ↦
      TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ.linearIsometryEquiv q.1 q.2.proj).symm q.2.snd)) :
    LinearBundleAction 𝕜 F E G where
  toFun g y := (Φ.linearIsometryEquiv g y).toContinuousLinearEquiv
  map_one' s y := by simpa using Φ.map_one s y
  map_mul' g h s y := by simpa using Φ.map_mul g h s y
  continuous_symm' := hΦ

variable (Φ : IsometricBundleAction 𝕜 F E G)
  (hΦ : Continuous fun q : G × TotalSpace F E ↦
    TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ.linearIsometryEquiv q.1 q.2.proj).symm q.2.snd))

@[simp]
theorem toLinearBundleAction_apply (g : G) (y : M) (v : E (g⁻¹ • y)) :
    Φ.toLinearBundleAction hΦ g y v = Φ g y v :=
  Φ.linearIsometryEquiv_apply g y v

@[simp]
theorem toLinearBundleAction_symm_apply (g : G) (y : M) (v : E y) :
    (Φ.toLinearBundleAction hΦ g y).symm v = (Φ.linearIsometryEquiv g y).symm v :=
  (rfl)

end TauCeti.IsometricBundleAction
