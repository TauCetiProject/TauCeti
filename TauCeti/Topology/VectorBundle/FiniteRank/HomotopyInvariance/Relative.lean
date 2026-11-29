/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Pullback
public import TauCeti.Topology.VectorBundle.HomotopyInvariance.Relative
import TauCeti.Topology.FiberBundle.Pullback
import TauCeti.Topology.VectorBundle.FiniteRank.HomotopyInvariance.Basic

/-!
# Relative homotopy invariance and cylinder extension for finite-rank bundle cores

This module lifts relative cylinder trivialization extension and relative homotopy invariance from
`TauCeti.Topology.VectorBundle.HomotopyInvariance.Relative` to the category
`TauCeti.FiniteRankBundleCore 𝕜 B` of point-indexed finite-rank coordinate cores.

Relative extensions from CW subcomplexes live in
`TauCeti.Topology.VectorBundle.FiniteRank.HomotopyInvariance.CW`.

## Main results

* `TauCeti.FiniteRankBundleCore.exists_iso_cylinder_of_isClosed`: relative extension of a partial
  cylinder isomorphism from `s × I` (`s ⊆ X` closed) to all of `X × I` for real or complex cores.
* `ContinuousMap.HomotopicRel.exists_iso_pullback`: relative homotopy invariance of core pullbacks
  over paracompact R₁ bases.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, §1.2, Theorem 1.6 and Proposition 1.7, for the
  absolute cylinder trivialization over paracompact bases used in the underlying bundle proof.
* M. F. Atiyah, *K-Theory*, §1.4, Lemma 1.4.1 and Lemma 1.4.2, for extending sections and bundle
  isomorphisms from a closed subspace to an open neighbourhood (combined with cylinder compression
  in `TauCeti.Topology.VectorBundle.HomotopyInvariance.Relative` to yield relative cylinder
  extension and relative homotopy invariance).
-/

public section

open Bundle CategoryTheory Set VectorBundleCore
open scoped ContinuousMap Topology unitInterval

namespace TauCeti.FiniteRankBundleCore

section RelativeCylinder

universe u v

variable {𝕜 : Type v} [RCLike 𝕜]
  {X : Type u} [TopologicalSpace X]

private noncomputable def partialCylinderEquiv {s : Set X} (A : FiniteRankBundleCore 𝕜 (X × I))
    (e₀ : ((A.pullback (cylinderSlice X 0)).pullback ContinuousMap.fst).pullback
        (cylinderSetIncl s) ≅ A.pullback (cylinderSetIncl s))
    (q : s × I) : A.core.Fiber (q.1.val, 0) ≃L[𝕜] A.core.Fiber (q.1.val, q.2) :=
  let eZ : (A.pullback (cylinderSlice X 0)).pullback ContinuousMap.fst ≅
      A.pullback (cylinderZero X) :=
    eqToIso (by rw [pullback_comp, cylinderSlice_zero_comp_fst])
  let e₀' : (A.pullback (cylinderZero X)).pullback (cylinderSetIncl s) ≅
      A.pullback (cylinderSetIncl s) :=
    ((pullbackFunctor (cylinderSetIncl s)).mapIso eZ).symm ≪≫ e₀
  let Φ₀ := isoFiberEquiv e₀'
  Φ₀ q

private theorem partialCylinderEquiv_apply {s : Set X} (A : FiniteRankBundleCore 𝕜 (X × I))
    (e₀ : ((A.pullback (cylinderSlice X 0)).pullback ContinuousMap.fst).pullback
        (cylinderSetIncl s) ≅ A.pullback (cylinderSetIncl s))
    (q : s × I) (v : Fin A.rank → 𝕜) :
    (partialCylinderEquiv A e₀ q : A.core.Fiber (q.1.val, 0) ≃L[𝕜] A.core.Fiber (q.1.val, q.2)) v =
      e₀.hom.fiberMap q v := by
  let eZ : (A.pullback (cylinderSlice X 0)).pullback ContinuousMap.fst ≅
      A.pullback (cylinderZero X) :=
    eqToIso (by rw [pullback_comp, cylinderSlice_zero_comp_fst])
  let e₀' : (A.pullback (cylinderZero X)).pullback (cylinderSetIncl s) ≅
      A.pullback (cylinderSetIncl s) :=
    ((pullbackFunctor (cylinderSetIncl s)).mapIso eZ).symm ≪≫ e₀
  have h : (partialCylinderEquiv A e₀ q :
      A.core.Fiber (q.1.val, 0) ≃L[𝕜] A.core.Fiber (q.1.val, q.2)) v =
      e₀'.hom.fiberMap q v := isoFiberEquiv_apply e₀' q v
  dsimp only [e₀'] at h
  rw [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, fiberMap_comp,
    ContinuousLinearMap.comp_apply, fiberMap_pullbackMap, cylinderSetIncl_apply] at h
  have heZ : eZ.inv.fiberMap (q.1.val, q.2) v = v :=
    (DFunLike.congr_fun (fiberMap_eqToHom_pullback
      (f := cylinderZero X) (g := (cylinderSlice X 0).comp ContinuousMap.fst)
      (by rw [pullback_comp, cylinderSlice_zero_comp_fst] :
        A.pullback (cylinderZero X) =
          (A.pullback (cylinderSlice X 0)).pullback ContinuousMap.fst) (q.1.val, q.2)) v).trans
      (ContinuousLinearMap.id_apply v)
  exact h.trans (congrArg (e₀.hom.fiberMap q) heZ)

private theorem continuous_partialCylinderEquiv {s : Set X} (A : FiniteRankBundleCore 𝕜 (X × I))
    (e₀ : ((A.pullback (cylinderSlice X 0)).pullback ContinuousMap.fst).pullback
        (cylinderSetIncl s) ≅ A.pullback (cylinderSetIncl s)) :
    Continuous fun v : TotalSpace (Fin A.rank → 𝕜)
        ((((cylinderZero X).comp (cylinderSetIncl s) : s × I → X × I)) *ᵖ A.core.Fiber) ↦
      TotalSpace.mk' (Fin A.rank → 𝕜) (E := (cylinderSetIncl s : s × I → X × I) *ᵖ A.core.Fiber)
        v.proj (partialCylinderEquiv A e₀ v.proj v.snd) := by
  let eZ : (A.pullback (cylinderSlice X 0)).pullback ContinuousMap.fst ≅
      A.pullback (cylinderZero X) :=
    eqToIso (by rw [pullback_comp, cylinderSlice_zero_comp_fst])
  let e₀' : (A.pullback (cylinderZero X)).pullback (cylinderSetIncl s) ≅
      A.pullback (cylinderSetIncl s) :=
    ((pullbackFunctor (cylinderSetIncl s)).mapIso eZ).symm ≪≫ e₀
  let eS₀ := pullbackHomeomorph A ((cylinderZero X).comp (cylinderSetIncl s))
  let eS₁ := pullbackHomeomorph A (cylinderSetIncl s)
  refine (eS₁.continuous.comp (e₀'.hom.continuous_totalSpaceMap.comp eS₀.symm.continuous)).congr
    fun ⟨x, w⟩ ↦ ?_
  dsimp only [Function.comp_apply, eS₀, eS₁, partialCylinderEquiv]
  rw [pullbackHomeomorph_symm_apply]
  dsimp only
  refine (congrArg _ (CoordinateHom.totalSpaceMap_mk e₀'.hom x w)).trans ?_
  rw [pullbackHomeomorph_apply]
  exact congrArg (TotalSpace.mk' _ _) (isoFiberEquiv_apply e₀' x w).symm

private theorem partialCylinderEquiv_zero {s : Set X} (A : FiniteRankBundleCore 𝕜 (X × I))
    (e₀ : ((A.pullback (cylinderSlice X 0)).pullback ContinuousMap.fst).pullback
        (cylinderSetIncl s) ≅ A.pullback (cylinderSetIncl s))
    (he₀ : ∀ x : s, e₀.hom.fiberMap (x, 0) = ContinuousLinearMap.id 𝕜 (Fin A.rank → 𝕜))
    (x : s) :
    partialCylinderEquiv A e₀ (x, 0) = ContinuousLinearEquiv.refl 𝕜 (A.core.Fiber (x.val, 0)) :=
  -- `A.core.Fiber (x.val, 0)` is definitionally `Fin A.rank → 𝕜`.
  ContinuousLinearEquiv.ext (funext fun v ↦
    (partialCylinderEquiv_apply A e₀ (x, 0) v).trans (by rw [he₀ x]; rfl))

/-- **Relative categorical cylinder theorem for finite-rank bundle cores.** Let `X` be paracompact
and R₁, let `s ⊆ X` be closed, and let `A` be a real or complex finite-rank core over `X × I`.
Every partial cylinder isomorphism `e₀` over `s × I` equal to the identity on `s × {0}` extends to
a global cylinder isomorphism `e` over `X × I` equal to the identity on `X × {0}` whose restriction
along `cylinderSetIncl s` is `e₀`. -/
theorem exists_iso_cylinder_of_isClosed [R1Space X] [ParacompactSpace X] {s : Set X}
    (hs : IsClosed s) (A : FiniteRankBundleCore 𝕜 (X × I))
    (e₀ : ((A.pullback (cylinderSlice X 0)).pullback ContinuousMap.fst).pullback
        (cylinderSetIncl s) ≅ A.pullback (cylinderSetIncl s))
    (he₀ : ∀ x : s, e₀.hom.fiberMap (x, 0) = ContinuousLinearMap.id 𝕜 (Fin A.rank → 𝕜)) :
    ∃ e : (A.pullback (cylinderSlice X 0)).pullback ContinuousMap.fst ≅ A,
      (∀ x : X, e.hom.fiberMap (x, 0) = ContinuousLinearMap.id 𝕜 (Fin A.rank → 𝕜)) ∧
      (pullbackFunctor (cylinderSetIncl s)).mapIso e = e₀ := by
  -- Extend the partial cylinder family from `s × I` to `X × I`, then lift via `cylinderIso`.
  obtain ⟨Φ, hfwd, -, h0, hs'⟩ := exists_continuousLinearEquiv_cylinder_of_isClosed_of_continuous
    (𝕜 := 𝕜) (F := Fin A.rank → 𝕜) (E := A.core.Fiber) hs
    (partialCylinderEquiv A e₀) (continuous_partialCylinderEquiv A e₀)
    (partialCylinderEquiv_zero A e₀ he₀)
  refine ⟨cylinderIso A Φ hfwd,
    fun x ↦ ContinuousLinearMap.ext fun (v : Fin A.rank → 𝕜) ↦ ?_,
    Iso.ext (hom_ext fun ⟨x, t⟩ ↦ ContinuousLinearMap.ext fun (v : Fin A.rank → 𝕜) ↦ ?_)⟩
  · rw [fiberMap_cylinderIso_hom]
    exact congrArg (fun f : A.core.Fiber (x, 0) ≃L[𝕜] A.core.Fiber (x, 0) ↦ f v) (h0 x)
  · rw [Functor.mapIso_hom, fiberMap_pullbackMap, cylinderSetIncl_apply, fiberMap_cylinderIso_hom]
    exact (congrArg (fun f : A.core.Fiber (x.val, 0) ≃L[𝕜] A.core.Fiber (x.val, t) ↦ f v)
      (hs' x t)).trans (partialCylinderEquiv_apply A e₀ (x, t) v)

end RelativeCylinder

section RelativeHomotopy

universe u v w

variable {𝕜 : Type v} [RCLike 𝕜]
  {X : Type u} [TopologicalSpace X] [R1Space X] [ParacompactSpace X]
  {Y : Type w} [TopologicalSpace Y]

/-- Identify a family of fibrewise equivalences `A.core.Fiber (f₀ x) ≃L[𝕜] A.core.Fiber (f₁ x)`
with automorphisms of `Fin A.rank → 𝕜`, using that `A.core.Fiber` is definitionally
`Fin A.rank → 𝕜`. -/
private def pullbackModelEquiv (A : FiniteRankBundleCore 𝕜 Y) (f₀ f₁ : C(X, Y))
    (Φ : ∀ x : X, A.core.Fiber (f₀ x) ≃L[𝕜] A.core.Fiber (f₁ x))
    (x : X) : (Fin A.rank → 𝕜) ≃L[𝕜] (Fin A.rank → 𝕜) :=
  Φ x

/-- **Relative homotopy invariance of finite-rank bundle cores.** Over a paracompact R₁ base `X`,
if `s ⊆ X` is closed and `f₀ f₁ : C(X, Y)` are homotopic relative to `s`, then for every real or
complex finite-rank core `A` over `Y` there is an isomorphism `A.pullback f₀ ≅ A.pullback f₁`
whose fibre map over every point of `s` is the identity on `Fin A.rank → 𝕜`. -/
theorem _root_.ContinuousMap.HomotopicRel.exists_iso_pullback {s : Set X}
    {f₀ f₁ : C(X, Y)} (h : f₀.HomotopicRel f₁ s) (hs : IsClosed s)
    (A : FiniteRankBundleCore 𝕜 Y) :
    ∃ e : A.pullback f₀ ≅ A.pullback f₁,
      ∀ x ∈ s, e.hom.fiberMap x = ContinuousLinearMap.id 𝕜 (Fin A.rank → 𝕜) := by
  obtain ⟨Φ, hΦ₁, -, hΦs⟩ := h.exists_continuousLinearEquiv_pullback
    (𝕜 := 𝕜) (F := Fin A.rank → 𝕜) (E := A.core.Fiber) hs
  refine ⟨pullbackIsoOfTotalSpaceContinuous A A f₀ f₁ (pullbackModelEquiv A f₀ f₁ Φ)
      (hΦ₁.congr fun _ ↦ rfl),
    fun x hx ↦ ContinuousLinearMap.ext fun (v : Fin A.rank → 𝕜) ↦ ?_⟩
  rw [fiberMap_pullbackIsoOfTotalSpaceContinuous_hom]
  let sndCoord (p : TotalSpace (Fin A.rank → 𝕜) A.core.Fiber) : Fin A.rank → 𝕜 := p.snd
  -- `pullbackModelEquiv A f₀ f₁ Φ x v` is definitionally `Φ x v`.
  exact congrArg sndCoord (hΦs x hx v)

end RelativeHomotopy

end TauCeti.FiniteRankBundleCore
