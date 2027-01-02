/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.VectorBundle.FiberCast
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Equivariant.Basic

import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Chart
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Equivariant.LinearBundleAction
import TauCeti.Topology.VectorBundle.LinearAction.HomAverage

/-!
# Haar averages of bundle maps between equivariant variable-rank vector bundles

Let a compact group `G` act on a space `X`, and let `A` and `D` be real or complex `G`-vector
bundles over `X`, of finite, possibly varying rank. A morphism `A ⟶ D` is an equivariant
bundle map, and a morphism `φ : A.toFiniteRankAtlas ⟶ D.toFiniteRankAtlas` is a bundle map that need
not be equivariant. Averaging such a `φ` over the normalized Haar measure of `G` gives an
equivariant bundle map `TauCeti.EquivariantFiniteRankAtlas.averageHom φ : A ⟶ D`, with

`(averageHom φ)_x v = ∫ g • φ_{g⁻¹ • x} (g⁻¹ • v) dg`.

At a point `x` where `φ` already commutes with the action, the average agrees with `φ`
(`TauCeti.EquivariantFiniteRankAtlas.fiberMap_averageHom_of_forall`); in particular averaging fixes
equivariant bundle maps. This is how a bundle map that is equivariant over an
invariant subspace is extended equivariantly from there.

## Main definitions

* `TauCeti.EquivariantFiniteRankAtlas.averageHom`: the Haar average of a bundle map.

## Main results

* `TauCeti.EquivariantFiniteRankAtlas.fiberMap_averageHom_apply`: the integral formula.
* `TauCeti.EquivariantFiniteRankAtlas.fiberMap_averageHom_of_forall` and
  `TauCeti.EquivariantFiniteRankAtlas.averageHom_hom`: averaging does not change a bundle map over
  the points where it is equivariant.
* `TauCeti.EquivariantFiniteRankAtlas.averageHom_add`: averaging is additive.
* `TauCeti.EquivariantFiniteRankAtlas.averageHom_hom_comp` and
  `TauCeti.EquivariantFiniteRankAtlas.averageHom_comp_hom`: averaging commutes with composition by
  equivariant bundle maps.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1, for averaging over a compact
  group acting on `G`-vector bundles.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.6.
-/

public section

open Bundle CategoryTheory MeasureTheory

namespace TauCeti

universe u v w

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] {G : Type w} [Group G]
  [TopologicalSpace G] [MulAction G X] [CompactSpace G]

/-- The average of a bundle map over a finite measure on a compact group is continuous. -/
private theorem continuous_averageHom [ContinuousInv G] [MeasurableSpace G]
    [OpensMeasurableSpace G] {A D : FiniteRankAtlas 𝕜 X} (α : A.LinearAction G)
    (β : D.LinearAction G) (μ : Measure G) [IsFiniteMeasure μ] (φ : A ⟶ D) :
    Continuous fun p : TotalSpace Unit A.Fiber ↦
      (⟨p.proj, α.toLinearBundleAction.averageHom β.toLinearBundleAction μ φ.fiberCLM p.proj
        p.snd⟩ : TotalSpace Unit D.Fiber) := by
  refine continuous_iff_continuousAt.2 fun p ↦
    FiniteRankAtlas.continuousAt_mk_iff.2 ⟨A.continuous_proj.continuousAt, ?_⟩
  have h := α.toLinearBundleAction.continuousOn_apply_averageHom β.toLinearBundleAction μ
    φ.continuous_totalSpaceMk_fiberCLM (fun _ _ ↦ inferInstance)
    (fun y _ ↦ LinearBundleAction.integrable_comp_symm _ _ μ φ.continuous_totalSpaceMk_fiberCLM
      (D.isInducing_mk y)) (D.continuousOn_chartCLM_apply p.proj)
  exact h.continuousAt <|
    ((D.isOpen_chartBaseSet _).preimage A.continuous_proj).mem_nhds (D.mem_chartBaseSet_self _)

namespace EquivariantFiniteRankAtlas

variable [IsTopologicalGroup G] {A D C : EquivariantFiniteRankAtlas 𝕜 G X}

/-- **The Haar average of a bundle map.** For `G`-vector bundles `A` and `D` over `X` with `G` a
compact group and a bundle map `φ : A.toFiniteRankAtlas ⟶ D.toFiniteRankAtlas`, not necessarily
equivariant, the equivariant bundle map `A ⟶ D` given by `v ↦ ∫ g • φ (g⁻¹ • v) dg`, the integral
being over the normalized Haar measure
(`TauCeti.EquivariantFiniteRankAtlas.fiberMap_averageHom_apply`). -/
noncomputable def averageHom (φ : A.toFiniteRankAtlas ⟶ D.toFiniteRankAtlas) : A ⟶ D :=
  letI := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  { hom :=
      { fiberMap x := A.action.toLinearBundleAction.averageHom D.action.toLinearBundleAction
          (haarProb G) φ.fiberCLM x
        continuous_totalSpaceMap := continuous_averageHom A.action D.action (haarProb G) φ }
    comm g x v := by
      obtain ⟨g, rfl⟩ := inv_surjective g
      exact (FiniteRankAtlas.LinearAction.forall_apply_toLinearBundleAction_iff A.action D.action
        (s := fun y ↦ A.action.toLinearBundleAction.averageHom D.action.toLinearBundleAction
          (haarProb G) φ.fiberCLM y)).1
        (LinearBundleAction.averageHom_equivariant _ _ _ φ.fiberCLM g x) v }

/-- The fibre maps of the average are the averages of the linear bundle actions. -/
private theorem fiberCLM_averageHom [MeasurableSpace G] [BorelSpace G]
    (φ : A.toFiniteRankAtlas ⟶ D.toFiniteRankAtlas) (x : X) :
    (averageHom φ).hom.fiberCLM x = A.action.toLinearBundleAction.averageHom
      D.action.toLinearBundleAction (haarProb G) φ.fiberCLM x := by
  borelize G
  exact ContinuousLinearMap.ext fun v ↦ (averageHom φ).hom.fiberCLM_apply x v

/-- **The integral formula for the average.** The average of `φ` sends a vector `v` over `x` to the
integral over `g` of `g • φ (g⁻¹ • v)`, a vector over `g • g⁻¹ • x = x`. -/
theorem fiberMap_averageHom_apply [MeasurableSpace G] [BorelSpace G]
    (φ : A.toFiniteRankAtlas ⟶ D.toFiniteRankAtlas) (x : X) (v : A.Fiber x) :
    (averageHom φ).hom.fiberMap x v =
      ∫ g, fiberCast (R := 𝕜) (E := D.Fiber) (smul_inv_smul g x)
        (D.action.act g (g⁻¹ • x) (φ.fiberMap (g⁻¹ • x) (A.action.act g⁻¹ x v))) ∂haarProb G := by
  rw [← FiniteRankAtlas.Hom.fiberCLM_apply, fiberCLM_averageHom,
    LinearBundleAction.averageHom_apply _ _ _ (LinearBundleAction.integrable_comp_symm _ _ _
      φ.continuous_totalSpaceMk_fiberCLM (D.isInducing_mk _))]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  beta_reduce
  rw [FiniteRankAtlas.LinearAction.toLinearBundleAction_symm_apply,
    FiniteRankAtlas.Hom.fiberCLM_apply, FiniteRankAtlas.LinearAction.toLinearBundleAction_apply]

/-- **Averaging does not change a bundle map over the points where it is equivariant.** -/
theorem fiberMap_averageHom_of_forall {φ : A.toFiniteRankAtlas ⟶ D.toFiniteRankAtlas} {x : X}
    (h : ∀ (g : G) (v : A.Fiber x),
      φ.fiberMap (g • x) (A.action.act g x v) = D.action.act g x (φ.fiberMap x v)) :
    (averageHom φ).hom.fiberMap x = φ.fiberMap x := by
  borelize G
  rw [← FiniteRankAtlas.Hom.coe_fiberCLM, fiberCLM_averageHom,
    LinearBundleAction.averageHom_of_forall _ _ _ fun g ↦
      (FiniteRankAtlas.LinearAction.forall_apply_toLinearBundleAction_iff A.action D.action
        (s := fun y ↦ φ.fiberCLM y)).2 fun v ↦ by simpa using h g⁻¹ v,
    FiniteRankAtlas.Hom.coe_fiberCLM]

/-- Averaging fixes equivariant bundle maps. -/
@[simp]
theorem averageHom_hom (f : A ⟶ D) : averageHom f.hom = f :=
  hom_ext <| FiniteRankAtlas.hom_ext fun x ↦ fiberMap_averageHom_of_forall fun g v ↦ f.comm g x v

/-- The average of the identity is the identity. This is `averageHom_hom` for the identity, with
`(𝟙 A).hom` in simp normal form. -/
@[simp]
theorem averageHom_id : averageHom (𝟙 A.toFiniteRankAtlas) = 𝟙 A := by
  rw [← id_hom, averageHom_hom]

/-- The average of a sum of bundle maps is the sum of their averages. -/
@[simp]
theorem averageHom_add (φ ψ : A.toFiniteRankAtlas ⟶ D.toFiniteRankAtlas) :
    averageHom (φ + ψ) = averageHom φ + averageHom ψ := by
  borelize G
  refine hom_ext <| FiniteRankAtlas.hom_ext_fiberCLM fun x ↦ ?_
  have hint (χ : A.toFiniteRankAtlas ⟶ D.toFiniteRankAtlas) :=
    LinearBundleAction.integrable_comp_symm A.action.toLinearBundleAction
      D.action.toLinearBundleAction (haarProb G) χ.continuous_totalSpaceMk_fiberCLM
      (D.isInducing_mk x)
  rw [add_hom, FiniteRankAtlas.fiberCLM_add, fiberCLM_averageHom, fiberCLM_averageHom,
    fiberCLM_averageHom, ← LinearBundleAction.averageHom_add _ _ _ (hint φ) (hint ψ)]
  exact congrArg (fun s ↦ LinearBundleAction.averageHom _ _ _ s x)
    (funext fun y ↦ FiniteRankAtlas.fiberCLM_add φ ψ y)

/-- The average of the zero map is zero. -/
@[simp]
theorem averageHom_zero : averageHom (0 : A.toFiniteRankAtlas ⟶ D.toFiniteRankAtlas) = 0 :=
  map_zero (AddMonoidHom.mk' averageHom averageHom_add)

/-- The average of the negative of a bundle map is the negative of its average. -/
@[simp]
theorem averageHom_neg (φ : A.toFiniteRankAtlas ⟶ D.toFiniteRankAtlas) :
    averageHom (-φ) = -averageHom φ :=
  map_neg (AddMonoidHom.mk' averageHom averageHom_add) φ

/-- The average of a difference of bundle maps is the difference of their averages. -/
@[simp]
theorem averageHom_sub (φ ψ : A.toFiniteRankAtlas ⟶ D.toFiniteRankAtlas) :
    averageHom (φ - ψ) = averageHom φ - averageHom ψ :=
  map_sub (AddMonoidHom.mk' averageHom averageHom_add) φ ψ

/-- The average of a natural multiple of a bundle map is the multiple of its average. -/
@[simp]
theorem averageHom_nsmul (n : ℕ) (φ : A.toFiniteRankAtlas ⟶ D.toFiniteRankAtlas) :
    averageHom (n • φ) = n • averageHom φ :=
  map_nsmul (AddMonoidHom.mk' averageHom averageHom_add) n φ

/-- The average of an integer multiple of a bundle map is the multiple of its average. -/
@[simp]
theorem averageHom_zsmul (n : ℤ) (φ : A.toFiniteRankAtlas ⟶ D.toFiniteRankAtlas) :
    averageHom (n • φ) = n • averageHom φ :=
  map_zsmul (AddMonoidHom.mk' averageHom averageHom_add) n φ

/-- The average of a bundle map precomposed with an equivariant bundle map is the average
precomposed with it. -/
@[simp]
theorem averageHom_hom_comp (i : C ⟶ A) (φ : A.toFiniteRankAtlas ⟶ D.toFiniteRankAtlas) :
    averageHom (i.hom ≫ φ) = i ≫ averageHom φ := by
  borelize G
  refine hom_ext <| FiniteRankAtlas.hom_ext_fiberCLM fun x ↦ ?_
  rw [comp_hom, FiniteRankAtlas.fiberCLM_comp, fiberCLM_averageHom, fiberCLM_averageHom,
    LinearBundleAction.averageHom_comp C.action.toLinearBundleAction _ _ _
      (LinearBundleAction.integrable_comp_symm _ _ _ φ.continuous_totalSpaceMk_fiberCLM
        (D.isInducing_mk x)) (fun g ↦
        (FiniteRankAtlas.LinearAction.forall_apply_toLinearBundleAction_iff C.action A.action
          (s := fun y ↦ i.hom.fiberCLM y)).2 fun v ↦ by simp)]
  exact congrArg (fun s ↦ LinearBundleAction.averageHom _ _ _ s x)
    (funext fun y ↦ FiniteRankAtlas.fiberCLM_comp i.hom φ y)

/-- The average of a bundle map followed by an equivariant bundle map is the average followed by
it. -/
@[simp]
theorem averageHom_comp_hom (φ : A.toFiniteRankAtlas ⟶ D.toFiniteRankAtlas) (p : D ⟶ C) :
    averageHom (φ ≫ p.hom) = averageHom φ ≫ p := by
  borelize G
  refine hom_ext <| FiniteRankAtlas.hom_ext_fiberCLM fun x ↦ ?_
  rw [comp_hom, FiniteRankAtlas.fiberCLM_comp, fiberCLM_averageHom, fiberCLM_averageHom,
    LinearBundleAction.comp_averageHom _ _ C.action.toLinearBundleAction _
      (LinearBundleAction.integrable_comp_symm _ _ _ φ.continuous_totalSpaceMk_fiberCLM
        (D.isInducing_mk x)) (fun g ↦
        (FiniteRankAtlas.LinearAction.forall_apply_toLinearBundleAction_iff D.action C.action
          (s := fun y ↦ p.hom.fiberCLM y)).2 fun v ↦ by simp)]
  exact congrArg (fun s ↦ LinearBundleAction.averageHom _ _ _ s x)
    (funext fun y ↦ FiniteRankAtlas.fiberCLM_comp φ p.hom y)

end EquivariantFiniteRankAtlas

end TauCeti
