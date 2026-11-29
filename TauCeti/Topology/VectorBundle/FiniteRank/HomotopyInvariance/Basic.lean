/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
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

## Main definitions and results

* `TauCeti.FiniteRankBundleCore.cylinderIso`: lifts a continuous family of fibrewise equivalences
  `A.core.Fiber (q.1, 0) ≃L[𝕜] A.core.Fiber q` to a categorical cylinder isomorphism
  `(A.pullback (cylinderSlice X 0)).pullback ContinuousMap.fst ≅ A`.
* `TauCeti.FiniteRankBundleCore.exists_iso_cylinder` and
  `TauCeti.FiniteRankBundleCore.nonempty_iso_pullback_cylinderSlice`: cylinder transport as a
  categorical isomorphism `(A.pullback (cylinderSlice X 0)).pullback ContinuousMap.fst ≅ A` equal to
  the identity over `X × {0}`, and isomorphism of slice pullbacks at arbitrary times `s, t : I`.
* `TauCeti.FiniteRankBundleCore.nonempty_pullback_iso_pullback_of_homotopic` and
  `TauCeti.FiniteRankBundleCore.pullbackRankClass_eq_of_homotopic`: over a paracompact R₁ base,
  pullbacks of a finite-rank core along homotopic maps are isomorphic, so `pullbackRankClass`
  depends only on the homotopy class of the map.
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

section CylinderIso

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {X : Type u} [TopologicalSpace X]

/-- Identify a fibrewise equivalence `A.core.Fiber (q.1, 0) ≃L[𝕜] A.core.Fiber q` with an
automorphism of `Fin A.rank → 𝕜`, using that `A.core.Fiber` is definitionally `Fin A.rank → 𝕜`. -/
private def cylinderModelEquiv (A : FiniteRankBundleCore 𝕜 (X × I))
    (Φ : ∀ q : X × I, A.core.Fiber (q.1, 0) ≃L[𝕜] A.core.Fiber q)
    (q : X × I) : (Fin A.rank → 𝕜) ≃L[𝕜] (Fin A.rank → 𝕜) :=
  Φ q

/-- Lift a continuous family of fibrewise equivalences
`Φ q : A.core.Fiber (q.1, 0) ≃L[𝕜] A.core.Fiber q` to a categorical cylinder isomorphism
`(A.pullback (cylinderSlice X 0)).pullback ContinuousMap.fst ≅ A`. -/
noncomputable def cylinderIso (A : FiniteRankBundleCore 𝕜 (X × I))
    (Φ : ∀ q : X × I, A.core.Fiber (q.1, 0) ≃L[𝕜] A.core.Fiber q)
    (hΦ : Continuous fun p : TotalSpace (Fin A.rank → 𝕜)
        ((cylinderZero X : X × I → X × I) *ᵖ A.core.Fiber) ↦
      TotalSpace.mk' (Fin A.rank → 𝕜) (E := A.core.Fiber) p.proj (Φ p.proj p.snd)) :
    (A.pullback (cylinderSlice X 0)).pullback ContinuousMap.fst ≅ A :=
  (eqToIso (by rw [pullback_comp, cylinderSlice_zero_comp_fst] :
      (A.pullback (cylinderSlice X 0)).pullback ContinuousMap.fst =
        A.pullback (cylinderZero X))).trans
    ((pullbackIsoOfTotalSpaceContinuous A A (cylinderZero X) (.id _)
      (cylinderModelEquiv A Φ)
      (Bundle.Pullback.continuous_iff.2 ⟨Pullback.continuous_proj _ _ _, hΦ⟩)).trans
      (eqToIso (pullback_id A)))

/-- The forward fibre map of `cylinderIso A Φ hΦ` at `q` acts as `Φ q`. -/
@[simp]
theorem fiberMap_cylinderIso_hom (A : FiniteRankBundleCore 𝕜 (X × I))
    (Φ : ∀ q : X × I, A.core.Fiber (q.1, 0) ≃L[𝕜] A.core.Fiber q)
    (hΦ : Continuous fun p : TotalSpace (Fin A.rank → 𝕜)
        ((cylinderZero X : X × I → X × I) *ᵖ A.core.Fiber) ↦
      TotalSpace.mk' (Fin A.rank → 𝕜) (E := A.core.Fiber) p.proj (Φ p.proj p.snd))
    (q : X × I) (v : Fin A.rank → 𝕜) :
    (cylinderIso A Φ hΦ).hom.fiberMap q v = Φ q v := by
  dsimp only [cylinderIso]
  rw [Iso.trans_hom, Iso.trans_hom, fiberMap_comp, fiberMap_comp,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, eqToIso.hom, eqToIso.hom,
    fiberMap_pullbackIsoOfTotalSpaceContinuous_hom, ContinuousLinearEquiv.coe_coe,
    fiberMap_eqToHom_pullback (f := (cylinderSlice X 0).comp ContinuousMap.fst)
      (g := cylinderZero X)]
  ext i
  simp only [fiberMap_eqToHom_apply, Fin.cast_eq_self]
  -- `((A.pullback (cylinderSlice X 0)).pullback ContinuousMap.fst).rank` reduces definitionally
  -- to `A.rank`, and `A.core.Fiber` is definitionally `Fin A.rank → 𝕜`.
  rfl

/-- The inverse fibre map of `cylinderIso A Φ hΦ` at `q` acts as `(Φ q).symm`. -/
@[simp]
theorem fiberMap_cylinderIso_inv (A : FiniteRankBundleCore 𝕜 (X × I))
    (Φ : ∀ q : X × I, A.core.Fiber (q.1, 0) ≃L[𝕜] A.core.Fiber q)
    (hΦ : Continuous fun p : TotalSpace (Fin A.rank → 𝕜)
        ((cylinderZero X : X × I → X × I) *ᵖ A.core.Fiber) ↦
      TotalSpace.mk' (Fin A.rank → 𝕜) (E := A.core.Fiber) p.proj (Φ p.proj p.snd))
    (q : X × I) (v : Fin A.rank → 𝕜) :
    (cylinderIso A Φ hΦ).inv.fiberMap q v = (Φ q).symm v := by
  dsimp only [cylinderIso]
  rw [Iso.trans_inv, Iso.trans_inv, fiberMap_comp, fiberMap_comp,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, eqToIso.inv, eqToIso.inv,
    fiberMap_pullbackIsoOfTotalSpaceContinuous_inv, ContinuousLinearEquiv.coe_coe,
    fiberMap_eqToHom_pullback (f := cylinderZero X)
      (g := (cylinderSlice X 0).comp ContinuousMap.fst)]
  have heq : (eqToHom (pullback_id A).symm).fiberMap q v = v := by
    ext i
    simp only [fiberMap_eqToHom_apply, Fin.cast_eq_self]
  -- `A.core.Fiber` is definitionally `Fin A.rank → 𝕜`.
  exact (ContinuousLinearMap.id_apply _).trans (congrArg (cylinderModelEquiv A Φ q).symm heq)

end CylinderIso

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
  refine ⟨cylinderIso A Φ hΦ₁, fun x ↦ ContinuousLinearMap.ext fun (v : Fin A.rank → 𝕜) ↦ ?_⟩
  rw [fiberMap_cylinderIso_hom]
  exact congrArg (fun f : A.core.Fiber (x, 0) ≃L[𝕜] A.core.Fiber (x, 0) ↦ f v) (hΦ0 x)

end Cylinder

section Homotopy

universe u v w

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜]
  {X : Type u} [TopologicalSpace X] [R1Space X] [ParacompactSpace X]

/-- **Homotopy invariance of finite-rank cores.** Over a paracompact R₁ base, the pullbacks of a
finite-rank core along homotopic maps are isomorphic. -/
theorem nonempty_pullback_iso_pullback_of_homotopic {Y : Type w} [TopologicalSpace Y]
    (A : FiniteRankBundleCore 𝕜 Y) {f₀ f₁ : C(X, Y)} (h : f₀.Homotopic f₁) :
    Nonempty (A.pullback f₀ ≅ A.pullback f₁) := by
  obtain ⟨Φ, hΦ, -⟩ := h.exists_continuousLinearEquiv_pullback (𝕜 := 𝕜)
    (F := Fin A.rank → 𝕜) (E := A.core.Fiber)
  exact ⟨pullbackIsoOfTotalSpaceContinuous A A f₀ f₁ Φ hΦ⟩

/-- Pullback of rank-`n` isomorphism classes of finite-rank cores along a map out of a paracompact
R₁ base depends only on the homotopy class of the map. -/
theorem pullbackRankClass_eq_of_homotopic {Y : Type w} [TopologicalSpace Y]
    {f₀ f₁ : C(X, Y)} (h : f₀.Homotopic f₁) (n : ℕ) :
    pullbackRankClass (𝕜 := 𝕜) f₀ n = pullbackRankClass f₁ n := by
  funext c
  induction c using Quotient.inductionOn with
  | h A =>
    obtain ⟨e⟩ := A.val.nonempty_pullback_iso_pullback_of_homotopic (𝕜 := 𝕜) h
    rw [pullbackRankClass_mk, pullbackRankClass_mk]
    exact Quotient.sound ⟨e⟩

/-- Over a paracompact R₁ base `X`, the slice pullbacks of a finite-rank core over `X × I` at any
two times `s, t : I` are isomorphic. -/
theorem nonempty_iso_pullback_cylinderSlice (A : FiniteRankBundleCore 𝕜 (X × I)) (s t : I) :
    Nonempty (A.pullback (cylinderSlice X s) ≅ A.pullback (cylinderSlice X t)) := by
  obtain ⟨H⟩ := ContinuousMap.homotopic_of_contractibleSpace
    (ContinuousMap.const X s) (ContinuousMap.const X t)
  exact A.nonempty_pullback_iso_pullback_of_homotopic
    ⟨by simpa only [← cylinderSlice_eq] using (ContinuousMap.Homotopy.refl (.id X)).prodMk H⟩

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
