/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.VectorBundle.FiniteRank.HomotopyInvariance
public import TauCeti.Topology.VectorBundle.FiniteRank.Pullback
public import TauCeti.Topology.VectorBundle.HomotopyInvariance.Basic
import TauCeti.Topology.FiberBundle.Pullback
import TauCeti.Topology.Homotopy.Contractible
import TauCeti.Topology.UnitInterval.Contractible

/-!
# Homotopy invariance for finite-rank bundle cores

This module lifts total-space homotopy invariance from
`TauCeti.Topology.VectorBundle.HomotopyInvariance.Basic` to the category
`TauCeti.FiniteRankBundleCore 𝕜 B` of point-indexed finite-rank coordinate cores.

Relative extensions from closed subsets and CW subcomplexes live in the sibling modules
`TauCeti.Topology.VectorBundle.FiniteRank.HomotopyInvariance.Relative` and
`TauCeti.Topology.VectorBundle.FiniteRank.HomotopyInvariance.CW`; consequences for the split
Grothendieck group `SplitK0 (FiniteRankBundleCore 𝕜 ·)` live in
`TauCeti.Topology.VectorBundle.FiniteRank.HomotopyInvariance.SplitK0`.

## Main results

* `TauCeti.FiniteRankBundleCore.exists_iso_cylinder` and
  `TauCeti.FiniteRankBundleCore.nonempty_iso_pullback_cylinderSlice`: cylinder transport as a
  categorical isomorphism `(A.pullback (cylinderSlice X 0)).pullback ContinuousMap.fst ≅ A` equal to
  the identity over `X × {0}`, and isomorphism of slice pullbacks at arbitrary times `s, t : I`.
* `TauCeti.FiniteRankBundleCore.nonempty_iso_trivial_of_contractibleSpace`: triviality of
  finite-rank cores over contractible paracompact R₁ bases.

## Implementation notes

Total-space continuity constructors (`FiniteRankBundleCore.isoOfContinuousEquiv` in
`TauCeti.Topology.VectorBundle.FiniteRank.Basic` and `pullbackIsoOfTotalSpaceContinuous` in
`TauCeti.Topology.VectorBundle.FiniteRank.Pullback`) convert total-space bundle equivalences
obtained from `TauCeti.Topology.VectorBundle.HomotopyInvariance.Basic` directly into categorical
isomorphisms in `FiniteRankBundleCore 𝕜 B`.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, §1.2, Theorem 1.6, Proposition 1.7, and Corollary 1.8.
* M. F. Atiyah, *K-Theory*, §1.4, Lemma 1.4.3 and Theorem 1.4.3.
-/

public section

open Bundle CategoryTheory Set VectorBundleCore
open scoped ContinuousMap Topology unitInterval

namespace TauCeti.FiniteRankBundleCore

section Cylinder

universe u v

/-- Pulling back `A.pullback ContinuousMap.fst` along any time-`t` cylinder slice recovers `A`. -/
theorem pullback_cylinderSlice_pullback_fst {𝕜 : Type v} [NontriviallyNormedField 𝕜]
    {X : Type u} [TopologicalSpace X] (A : FiniteRankBundleCore 𝕜 X) (t : I) :
    (A.pullback ContinuousMap.fst).pullback (cylinderSlice X t) = A := by
  rw [pullback_comp, fst_comp_cylinderSlice, pullback_id]

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜]
  {X : Type u} [TopologicalSpace X] [R1Space X] [ParacompactSpace X]

/-- **Categorical cylinder theorem for finite-rank bundle cores.** Over a paracompact R₁ base `X`,
every finite-rank core `A` over `X × I` is isomorphic to the cylinder pullback of its time-zero
slice `A.pullback (cylinderSlice X 0)` by an isomorphism equal to the identity on every fibre over
`X × {0}`. -/
theorem exists_iso_cylinder (A : FiniteRankBundleCore 𝕜 (X × I)) :
    ∃ e : (A.pullback (cylinderSlice X 0)).pullback ContinuousMap.fst ≅ A,
      ∀ x : X, e.hom.fiberMap (x, 0) = ContinuousLinearMap.id 𝕜 (Fin A.rank → 𝕜) := by
  obtain ⟨Φ, hΦ₁, -, hΦ0⟩ := exists_continuousLinearEquiv_cylinder
    (𝕜 := 𝕜) (F := Fin A.rank → 𝕜) (E := A.core.Fiber)
  let Ψ : X × I → (Fin A.rank → 𝕜) ≃L[𝕜] (Fin A.rank → 𝕜) := Φ
  let e := (eqToIso (by rw [pullback_comp, cylinderSlice_zero_comp_fst] :
      (A.pullback (cylinderSlice X 0)).pullback ContinuousMap.fst =
        A.pullback (cylinderZero X))).trans
    ((pullbackIsoOfTotalSpaceContinuous A A (cylinderZero X) (.id _) Ψ
      (Bundle.Pullback.continuous_iff.2 ⟨Pullback.continuous_proj _ _ _, hΦ₁⟩)).trans
      (eqToIso (pullback_id A)))
  refine ⟨e, fun x ↦ ContinuousLinearMap.ext fun (v : Fin A.rank → 𝕜) ↦ ?_⟩
  have hmem : e.hom.fiberMap (x, 0) v = Ψ (x, 0) v := by
    dsimp only [e]
    rw [Iso.trans_hom, Iso.trans_hom, fiberMap_comp, fiberMap_comp,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, eqToIso.hom, eqToIso.hom,
      fiberMap_pullbackIsoOfTotalSpaceContinuous_hom, ContinuousLinearEquiv.coe_coe,
      fiberMap_eqToHom_pullback (f := (cylinderSlice X 0).comp ContinuousMap.fst)
        (g := cylinderZero X)]
    ext i
    simp only [fiberMap_eqToHom_apply, Fin.cast_eq_self]
    rfl
  rw [hmem]
  exact congrArg (fun f : A.core.Fiber (x, 0) ≃L[𝕜] A.core.Fiber (x, 0) ↦ f v) (hΦ0 x)

/-- Over a paracompact R₁ base `X`, the slice pullbacks of a finite-rank core over `X × I` at any
two times `s, t : I` are isomorphic. -/
theorem nonempty_iso_pullback_cylinderSlice (A : FiniteRankBundleCore 𝕜 (X × I)) (s t : I) :
    Nonempty (A.pullback (cylinderSlice X s) ≅ A.pullback (cylinderSlice X t)) := by
  obtain ⟨H⟩ := ContinuousMap.homotopic_of_contractibleSpace
    (ContinuousMap.const X s) (ContinuousMap.const X t)
  exact A.nonempty_pullback_iso_pullback_of_homotopic
    ⟨by simpa only [← cylinderSlice_eq] using (ContinuousMap.Homotopy.refl (.id X)).prodMk H⟩

end Cylinder

section Homotopy

universe u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜]
  {X : Type u} [TopologicalSpace X] [R1Space X] [ParacompactSpace X]

/-- **Finite-rank bundle cores over contractible paracompact R₁ bases are trivial.** -/
theorem nonempty_iso_trivial_of_contractibleSpace [ContractibleSpace X]
    (A : FiniteRankBundleCore 𝕜 X) :
    Nonempty (A ≅ trivial 𝕜 X A.rank) := by
  obtain ⟨y, hy⟩ := id_nullhomotopic X
  obtain ⟨e⟩ := A.nonempty_pullback_iso_pullback_of_homotopic hy
  rw [pullback_id, pullback_const] at e
  exact ⟨e⟩

end Homotopy

end TauCeti.FiniteRankBundleCore
