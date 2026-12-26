/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TauCeti.Topology.Algebra.Group.Connected
public import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Analysis.Complex.Convex
import Mathlib.Data.Fintype.Card

/-!
# Rigid centralizers for general linear parameters with scalar centralizer

For a parameter whose centralizer in GLₙ is the centre, the rigid centralizer for
the full central subgroup μₙ is the inverse image of the centre under scalar
multiplication from SLₙ × ℂˣ. Its identity component is the second factor.
In particular the rigid component group in rank two has order two.
-/

public section

noncomputable section

namespace TauCeti.Langlands

open Matrix
open scoped MatrixGroups

variable (n : ℕ)

/-- The dual covering map for the quotient of GLₙ by μₙ. -/
def scalarCover : SL(n, ℂ) × ℂˣ →* GL (Fin n) ℂ :=
  SpecialLinearGroup.toGL.noncommCoprod (GeneralLinearGroup.scalar _) fun _ z ↦
    (GeneralLinearGroup.scalar_commute z _).symm

/-- The lifted scalar centralizer is the product of the special linear centre
and the full group of complex units. -/
theorem comap_center_scalarCover :
    (Subgroup.center _).comap (scalarCover n) =
      (Subgroup.center SL(n, ℂ)).prod (⊤ : Subgroup ℂˣ) := by
  ext ⟨g, z⟩
  change SpecialLinearGroup.toGL g * GeneralLinearGroup.scalar _ z ∈ Subgroup.center _ ↔
    g ∈ Subgroup.center _ ∧ z ∈ (⊤ : Subgroup ℂˣ)
  have hz : GeneralLinearGroup.scalar (Fin n) z ∈ Subgroup.center _ := by
    rw [GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨z, rfl⟩
  rw [Subgroup.mul_mem_cancel_right _ hz, SpecialLinearGroup.toGL_mem_center_iff]
  simp

/-- The rigid centralizer when the original centralizer consists of all scalars. -/
abbrev rigidScalarCentralizer := (Subgroup.center _).comap (scalarCover n)

/-- Projection onto the finite special linear centre. -/
def rigidScalarProjection :
    rigidScalarCentralizer n →* Subgroup.center SL(n, ℂ) :=
  ((MonoidHom.fst _ _).comp (rigidScalarCentralizer n).subtype).codRestrict _ fun x ↦ by
    have hx : x.val ∈ (Subgroup.center SL(n, ℂ)).prod (⊤ : Subgroup ℂˣ) := by
      rw [← comap_center_scalarCover]
      exact x.property
    exact hx.1

/-- The connected scalar factor is exactly the kernel of projection. -/
theorem ker_rigidScalarProjection :
    (rigidScalarProjection n).ker =
      Subgroup.connectedComponentOfOne (rigidScalarCentralizer n) := by
  apply le_antisymm
  · rintro ⟨⟨g, z⟩, hx⟩ h
    have hg : g = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp h)
    subst g
    let i : ℂˣ →ₜ* SL(n, ℂ) × ℂˣ :=
      ⟨MonoidHom.inr _ _, continuous_const.prodMk continuous_id⟩
    exact i.mk_mem_connectedComponentOfOne (H := rigidScalarCentralizer n) (fun t ↦ by
      rw [rigidScalarCentralizer, comap_center_scalarCover]
      exact ⟨Subgroup.one_mem _, trivial⟩) z
  · have : NeZero (max (Fintype.card (Fin n)) 1) := ⟨by omega⟩
    have : Finite (Subgroup.center SL(n, ℂ)) :=
      Finite.of_equiv _ SpecialLinearGroup.center_equiv_rootsOfUnity.symm.toEquiv
    have hc : Continuous (rigidScalarProjection n) :=
      (continuous_subtypeVal.fst).subtype_mk _
    intro x hx
    have h := Subgroup.map_connectedComponentOfOne_le hc (Subgroup.mem_map_of_mem _ hx)
    rwa [Subgroup.connectedComponentOfOne_eq_bot, Subgroup.mem_bot] at h

/-- The rigid component group for a scalar centralizer is μₙ. -/
def rigidScalarComponentEquiv [NeZero n] :
    (rigidScalarCentralizer n ⧸ Subgroup.connectedComponentOfOne (rigidScalarCentralizer n)) ≃*
      rootsOfUnity n ℂ := by
  have hs : Function.Surjective (rigidScalarProjection n) := by
    intro g
    refine ⟨⟨(g.val, 1), ?_⟩, rfl⟩
    rw [rigidScalarCentralizer, comap_center_scalarCover]
    exact ⟨g.property, trivial⟩
  refine (QuotientGroup.quotientMulEquivOfEq (ker_rigidScalarProjection n).symm).trans
    ((QuotientGroup.quotientKerEquivOfSurjective _ hs).trans ?_)
  exact (SpecialLinearGroup.center_equiv_rootsOfUnity' (0 : Fin n)).trans
    (MulEquiv.subgroupCongr (congrArg (fun k ↦ rootsOfUnity k ℂ) (Fintype.card_fin n)))

end TauCeti.Langlands
