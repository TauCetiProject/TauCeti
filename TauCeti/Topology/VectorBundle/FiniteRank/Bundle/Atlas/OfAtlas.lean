/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.TransferInstance
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Preadditive
public import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.Basic

import TauCeti.Topology.Algebra.Module.Equiv.Basic
import TauCeti.Topology.FiberBundle.TotalSpace

/-!
# Reconstructing variable-rank vector bundles in a target universe

Whenever every coordinate fibre `A.Fiber x` satisfies `Small.{w} (A.Fiber x)` (for example under
`[Small.{w} 𝕜]`, or when `A.rank` is identically zero), `FiniteRankAtlas.toBundle` reconstructs a
`Type w`-fibred variable-rank vector bundle `FiniteRankBundle.{w} 𝕜 X` from a small coordinate
atlas `A : FiniteRankAtlas 𝕜 X` via `Shrink.{w}`, together with its stratum fibre equivalences
`FiniteRankAtlas.toBundleStratumEquiv`, total-space homeomorphism
`FiniteRankAtlas.toBundleHomeomorph`, and preferred-chart identification
`FiniteRankBundle.fiberContinuousLinearEquiv_toBundle`. When `Small.{w} (A.Fiber x)` holds for all
`A` and `x`, this assembles into `FiniteRankAtlas.toBundleFunctor` (with chart identification
`FiniteRankBundle.fiberContinuousLinearEquiv_toBundleFunctor_obj`).

## References

* A. Hatcher, *Vector Bundles and K-Theory*, §1.1.
* D. Husemoller, *Fibre Bundles*, Chapter 3.
-/

public section

open Bundle CategoryTheory Topology

namespace TauCeti

universe w u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]

namespace FiniteRankAtlas

section ToBundle

variable (A : FiniteRankAtlas 𝕜 X)

/-- Continuous linear equivalence between the shrunk coordinate fibre over `y.val` and the native
`n`-stratum coordinate fibre over `y`. -/
noncomputable def toBundleStratumEquiv (n : ℕ) (y : {x : X // A.rank x = n})
    [Small.{w} (A.Fiber y.val)] :
    Shrink.{w} (A.Fiber y.val) ≃L[𝕜] (A.charts n).Fiber y :=
  (Shrink.continuousLinearEquiv 𝕜 (A.Fiber y.val)).trans
    (ContinuousLinearEquiv.piCongrLeft 𝕜 (fun _ : Fin n ↦ 𝕜) (finCongr y.property))

@[simp] theorem toBundleStratumEquiv_rfl_apply (x : X) [Small.{w} (A.Fiber x)]
    (u : Shrink.{w} (A.Fiber x)) :
    A.toBundleStratumEquiv (A.rank x) ⟨x, rfl⟩ u =
      Shrink.continuousLinearEquiv 𝕜 (A.Fiber x) u := (rfl)

@[simp] theorem toBundleStratumEquiv_rfl_symm_apply (x : X) [Small.{w} (A.Fiber x)]
    (v : (A.charts (A.rank x)).Fiber ⟨x, rfl⟩) :
    (A.toBundleStratumEquiv (A.rank x) ⟨x, rfl⟩).symm v =
      (Shrink.continuousLinearEquiv 𝕜 (A.Fiber x)).symm v := (rfl)

variable [∀ x, Small.{w} (A.Fiber x)]

/-- Realize a small coordinate atlas `A : FiniteRankAtlas 𝕜 X` as a variable-rank vector bundle
with fibres in `Type w` whenever every fibre `A.Fiber x` satisfies `Small.{w} (A.Fiber x)`. -/
-- Expose the object definition so `(A.toBundle).Fiber` and `rank` reduce directly.
@[expose, implicit_reducible] noncomputable def toBundle : FiniteRankBundle.{w} 𝕜 X :=
  FiniteRankBundle.ofBundles 𝕜 A.rank (fun x ↦ Shrink.{w} (A.Fiber x))
    (fun n ↦ (A.charts n).Fiber) (fun n y ↦ A.toBundleStratumEquiv n y)

@[simp] theorem rank_toBundle :
    (A.toBundle : FiniteRankBundle.{w} 𝕜 X).rank = A.rank := (rfl)

@[simp] theorem fiber_toBundle (x : X) :
    (A.toBundle : FiniteRankBundle.{w} 𝕜 X).Fiber x = Shrink.{w} (A.Fiber x) := (rfl)

/-- The glued total space of `A.toBundle` is homeomorphic over `X` to
`TotalSpace Unit A.Fiber` via `Shrink.continuousLinearEquiv` on each fibre. -/
noncomputable def toBundleHomeomorph :
    TotalSpace Unit (A.toBundle : FiniteRankBundle.{w} 𝕜 X).Fiber ≃ₜ
      TotalSpace Unit A.Fiber :=
  (FiniteRankBundle.ofBundlesHomeomorph 𝕜 A.rank (fun x ↦ Shrink.{w} (A.Fiber x))
    (fun n ↦ (A.charts n).Fiber) (fun n y ↦ A.toBundleStratumEquiv n y)).trans
    A.totalSpaceHomeomorph

@[simp] theorem toBundleHomeomorph_apply
    (p : TotalSpace Unit (A.toBundle : FiniteRankBundle.{w} 𝕜 X).Fiber) :
    A.toBundleHomeomorph p =
      ⟨p.proj, Shrink.continuousLinearEquiv 𝕜 (A.Fiber p.proj) p.snd⟩ := by
  rw [toBundleHomeomorph, Homeomorph.trans_apply,
    FiniteRankBundle.ofBundlesHomeomorph_apply, A.totalSpaceHomeomorph_apply]
  refine congrArg (TotalSpace.mk p.proj) (funext fun i ↦ ?_)
  dsimp only
  rw [Fin.cast_refl, id_eq]
  exact congrFun (A.toBundleStratumEquiv_rfl_apply p.proj p.snd) i

@[simp] theorem toBundleHomeomorph_symm_apply (q : TotalSpace Unit A.Fiber) :
    (A.toBundleHomeomorph :
      TotalSpace Unit (A.toBundle : FiniteRankBundle.{w} 𝕜 X).Fiber ≃ₜ _).symm q =
      ⟨q.proj, (Shrink.continuousLinearEquiv 𝕜 (A.Fiber q.proj)).symm q.snd⟩ := by
  simp only [toBundleHomeomorph, Homeomorph.symm_trans_apply,
    A.totalSpaceHomeomorph_symm_apply]
  exact (FiniteRankBundle.ofBundlesHomeomorph_symm_apply 𝕜 A.rank _ _ _ (A.rank q.proj) _).trans
    (congrArg (TotalSpace.mk q.proj) (toBundleStratumEquiv_rfl_symm_apply A q.proj q.snd))

end ToBundle

section ToBundleFunctor

variable [∀ (A : FiniteRankAtlas 𝕜 X) (x : X), Small.{w} (A.Fiber x)]

/-- Continuity on total spaces of an atlas morphism transported to `toBundle` via `Shrink`. -/
theorem continuous_toBundleMap {A D : FiniteRankAtlas 𝕜 X} (f : A ⟶ D) :
    Continuous fun p : TotalSpace Unit (A.toBundle : FiniteRankBundle.{w} 𝕜 X).Fiber ↦
      (⟨p.proj, (LinearEquiv.arrowCongr
        (Shrink.continuousLinearEquiv 𝕜 (A.Fiber p.proj)).symm.toLinearEquiv
        (Shrink.continuousLinearEquiv 𝕜 (D.Fiber p.proj)).symm.toLinearEquiv
        (f.fiberMap p.proj)) p.snd⟩ :
        TotalSpace Unit (D.toBundle : FiniteRankBundle.{w} 𝕜 X).Fiber) :=
  continuous_totalSpace_conj A.toBundleHomeomorph.continuous
    D.toBundleHomeomorph.symm.continuous
    A.toBundleHomeomorph_apply D.toBundleHomeomorph_symm_apply
    (fun p ↦ by
      rw [ContinuousLinearEquiv.arrowCongr_toLinearEquiv_apply, ContinuousLinearEquiv.symm_symm])
    f.continuous_totalSpaceMap

variable (𝕜 X) in
/-- Reconstruct variable-rank vector bundles in fibre universe `w` from small coordinate atlases
whenever every coordinate fibre is `Small.{w}`. On morphisms, each coordinate fibre map
`f.fiberMap x` is transported through `Shrink.continuousLinearEquiv` on the source and target fibres
(see `fiberMap_toBundleFunctor_map_apply`). -/
-- Expose the object assignment so evaluated morphisms act on `Shrink (A.Fiber ·)`.
@[expose, implicit_reducible] noncomputable def toBundleFunctor :
    FiniteRankAtlas 𝕜 X ⥤ FiniteRankBundle.{w} 𝕜 X where
  obj A := A.toBundle
  map {A D} f :=
    { fiberMap x := LinearEquiv.arrowCongr
        (Shrink.continuousLinearEquiv 𝕜 (A.Fiber x)).symm.toLinearEquiv
        (Shrink.continuousLinearEquiv 𝕜 (D.Fiber x)).symm.toLinearEquiv
        (f.fiberMap x)
      continuous_totalSpaceMap := continuous_toBundleMap f }
  map_id A := FiniteRankBundle.hom_ext fun x ↦ LinearMap.ext fun v ↦ by simp
  map_comp {A B D} f g := FiniteRankBundle.hom_ext fun x ↦
    LinearEquiv.arrowCongr_comp
      (Shrink.continuousLinearEquiv 𝕜 (A.Fiber x)).symm.toLinearEquiv
      (Shrink.continuousLinearEquiv 𝕜 (B.Fiber x)).symm.toLinearEquiv
      (Shrink.continuousLinearEquiv 𝕜 (D.Fiber x)).symm.toLinearEquiv
      (f.fiberMap x) (g.fiberMap x)

@[simp] theorem toBundleFunctor_obj (A : FiniteRankAtlas 𝕜 X) :
    (toBundleFunctor.{w} 𝕜 X).obj A = A.toBundle := (rfl)

/-- Evaluating the reconstructed bundle morphism `(toBundleFunctor 𝕜 X).map f` on a fibre
element conjugates `f.fiberMap x` by `Shrink.continuousLinearEquiv` and its inverse. -/
@[simp] theorem fiberMap_toBundleFunctor_map_apply {A D : FiniteRankAtlas 𝕜 X}
    (f : A ⟶ D) (x : X) (u : (A.toBundle : FiniteRankBundle.{w} 𝕜 X).Fiber x) :
    ((toBundleFunctor.{w} 𝕜 X).map f).fiberMap x u =
      (Shrink.continuousLinearEquiv 𝕜 (D.Fiber x)).symm
        (f.fiberMap x (Shrink.continuousLinearEquiv 𝕜 (A.Fiber x) u)) := by
  dsimp only [toBundleFunctor]
  rw [ContinuousLinearEquiv.arrowCongr_toLinearEquiv_apply, ContinuousLinearEquiv.symm_symm]

instance : (toBundleFunctor.{w} 𝕜 X).Additive where
  map_add {_ _ f g} := FiniteRankBundle.hom_ext fun x ↦
    map_add (LinearEquiv.arrowCongr _ _) (f.fiberMap x) (g.fiberMap x)

end ToBundleFunctor

end FiniteRankAtlas

namespace FiniteRankBundle

/-- On `A.toBundle`, the preferred fibre equivalence at `x` is
`Shrink.continuousLinearEquiv 𝕜 (A.Fiber x)`. -/
@[simp] theorem fiberContinuousLinearEquiv_toBundle (A : FiniteRankAtlas 𝕜 X)
    [∀ x, Small.{w} (A.Fiber x)] (x : X) :
    (A.toBundle : FiniteRankBundle.{w} 𝕜 X).fiberContinuousLinearEquiv x =
      Shrink.continuousLinearEquiv 𝕜 (A.Fiber x) := by
  let C := A.charts (A.rank x)
  refine DFunLike.ext _ _ fun v ↦ ?_
  dsimp only [FiniteRankAtlas.toBundle]
  rw [fiberContinuousLinearEquiv_ofBundles, ContinuousLinearEquiv.trans_apply,
    VectorBundle.continuousLinearEquivAt_apply, C.trivializationAt]
  exact (congrArg Prod.snd (C.localTrivAt_apply _)).trans (A.toBundleStratumEquiv_rfl_apply x v)

/-- On `(FiniteRankAtlas.toBundleFunctor 𝕜 X).obj A`, the preferred fibre equivalence at `x` is
`Shrink.continuousLinearEquiv 𝕜 (A.Fiber x)`. -/
@[simp] theorem fiberContinuousLinearEquiv_toBundleFunctor_obj (A : FiniteRankAtlas 𝕜 X)
    [∀ (A : FiniteRankAtlas 𝕜 X) (x : X), Small.{w} (A.Fiber x)] (x : X) :
    ((FiniteRankAtlas.toBundleFunctor.{w} 𝕜 X).obj A).fiberContinuousLinearEquiv x =
      Shrink.continuousLinearEquiv 𝕜 (A.Fiber x) :=
  fiberContinuousLinearEquiv_toBundle A x

end FiniteRankBundle

end TauCeti
