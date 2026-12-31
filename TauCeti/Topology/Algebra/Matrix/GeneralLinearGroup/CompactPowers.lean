/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Compact containment in the general linear group

Over a Hausdorff topological commutative ring, the inverse of a matrix is its adjugate divided by
its determinant, so the invertible matrices which lie in a compact set of matrices and have
determinant in a compact set of units form a compact set
(`Matrix.GeneralLinearGroup.isCompact_setOf_val_mem_and_det_mem`).

Uniform bounds on the entries of a set of real invertible matrices and
their inverses put the set inside a compact subset of the unit group. Bounds on the
entries and a positive lower bound on the absolute value of the determinant do so too.
For integer powers, bounds on the powers also bound their inverses.
-/

public section

open Set Topology
open scoped MatrixGroups

namespace Matrix.GeneralLinearGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A set of invertible real matrices with bounded entries and bounded inverse
entries is contained in a compact subset of the general linear group. -/
theorem exists_isCompact_superset_of_bounded_entries {S : Set (GeneralLinearGroup ι ℝ)}
    (h : ∀ i j, ∃ C : ℝ, ∀ x ∈ S, ‖x.val i j‖ ≤ C ∧ ‖(x⁻¹).val i j‖ ≤ C) :
    ∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧ S ⊆ K := by
  choose C hc using h
  let K := {A : Matrix ι ι ℝ | ∀ i j, A i j ∈ Icc (-(C i j)) (C i j)}
  have hk : IsCompact K := isCompact_pi_infinite fun i ↦
    isCompact_pi_infinite fun j ↦ isCompact_Icc
  have he := Units.isClosedEmbedding_embedProduct (α := Matrix ι ι ℝ)
  refine ⟨_, he.isCompact_preimage (hk.prod (hk.image MulOpposite.continuous_op)), ?_⟩
  intro x hx
  have h₁ : x.val ∈ K := fun i j ↦ abs_le.mp (hc i j x hx).1
  have h₂ : (x⁻¹).val ∈ K := fun i j ↦ abs_le.mp (hc i j x hx).2
  exact ⟨h₁, mem_image_of_mem MulOpposite.op h₂⟩

/-- **Compact sets in `GL ι R`.** Over a Hausdorff topological commutative ring, the invertible
matrices which lie in a compact set of matrices and whose determinant lies in a compact set of units
form a compact set. -/
theorem isCompact_setOf_val_mem_and_det_mem {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] {M : Set (Matrix ι ι R)}
    (hM : IsCompact M) {D : Set Rˣ} (hD : IsCompact D) :
    IsCompact {A : GL ι R | A.val ∈ M ∧ det A ∈ D} := by
  -- `A⁻¹` is `(det A)⁻¹ • adjugate A`
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage
    ((hM.prod hD).image (f := fun p : Matrix ι ι R × Rˣ ↦
      (p.1, MulOpposite.op (((p.2⁻¹ : Rˣ) : R) • p.1.adjugate))) (by fun_prop))).of_isClosed_subset
    ((hM.isClosed.preimage Units.continuous_val).inter
      (hD.isClosed.preimage GeneralLinearGroup.continuous_det)) ?_
  rintro A ⟨hA, hdet⟩
  have hinv : ((A⁻¹ : GL ι R) : Matrix ι ι R) =
      (((det A)⁻¹ : Rˣ) : R) • (A : Matrix ι ι R).adjugate := by
    rw [coe_units_inv, inv_def, ← val_det_apply, Ring.inverse_unit]
  rw [mem_preimage, Units.embedProduct_apply, hinv]
  exact mem_image_of_mem _ (mk_mem_prod hA hdet)

/-- The invertible real matrices with bounded entries and with determinant bounded away from zero
form a compact subset of the general linear group. -/
theorem isCompact_setOf_abs_apply_le_and_le_abs_det (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsCompact {x : GeneralLinearGroup ι ℝ |
      (∀ i j, |x.val i j| ≤ C) ∧ δ ≤ |(x : Matrix ι ι ℝ).det|} := by
  have hM : IsCompact {A : Matrix ι ι ℝ | ∀ i j, A i j ∈ Icc (-C) C} :=
    isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc
  obtain ⟨B, hB⟩ := hM.exists_bound_of_continuousOn (f := Matrix.det) (by fun_prop)
  convert isCompact_setOf_val_mem_and_det_mem hM
    (TauCeti.isCompact_setOf_le_norm_val_le (K := ℝ) hδ B) using 1
  ext x
  simp only [mem_ofPred_eq, mem_Icc, ← abs_le, val_det_apply, Real.norm_eq_abs]
  exact and_congr_right fun hx ↦ (and_iff_left (hB _ fun i j ↦ abs_le.1 (hx i j))).symm

/-- An entrywise bound on integer powers gives compact containment in the unit group. -/
theorem exists_isCompact_forall_zpow_mem_of_bounded_entries {x : GeneralLinearGroup ι ℝ}
    (h : ∀ i j, ∃ C : ℝ, ∀ n : ℤ, ‖(x ^ n).val i j‖ ≤ C) :
    ∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧ ∀ n : ℤ, x ^ n ∈ K := by
  simp_rw [← range_subset_iff]
  apply exists_isCompact_superset_of_bounded_entries
  intro i j
  obtain ⟨C, hc⟩ := h i j
  refine ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨hc n, by simpa only [_root_.zpow_neg] using hc (-n)⟩

end Matrix.GeneralLinearGroup
