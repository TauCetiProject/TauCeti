/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.GroupTheory.Coset.Defs
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Compact subsets of the orbit of a split frame

Right multiplication of a split rectangular matrix by an invertible matrix can be undone by
multiplying on the left by a fixed left inverse. On the locus of split frames, the image of this
orbit map is relatively closed. Thus a compact set of split frames meets the orbit in a compact
set of changes of basis. In a discrete quotient by an open subgroup, this gives finitely
many cosets contributing to a character-weighted section.
-/

public section

namespace Matrix

open GeneralLinearGroup Set Topology

/-- A compact set of matrices admitting left inverses pulls back to a compact set of changes of
basis of a fixed frame. The compactness is in the topology on the general linear group,
not just the topology on square matrices. -/
theorem isCompact_preimage_mul_generalLinearGroup
    {R m n : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    [IsOpenUnits R] [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n R) {K : Set (Matrix m n R)} (hK : IsCompact K)
    (hsplit : ∀ Y ∈ K, ∃ D : Matrix n m R, D * Y = 1) :
    IsCompact ((fun g : GL n R ↦ X * (g : Matrix n n R)) ⁻¹' K) := by
  let S := (fun g : GL n R ↦ X * (g : Matrix n n R)) ⁻¹' K
  rcases S.eq_empty_or_nonempty with hS | ⟨g₀, hg₀⟩
  · exact (hS.symm ▸ isCompact_empty : IsCompact S)
  obtain ⟨D₀, hD₀⟩ := hsplit _ hg₀
  let L : Matrix n m R := g₀.val * D₀
  have hL : L * X = 1 := by
    apply g₀.isUnit.mul_left_injective
    simp only [L, Matrix.mul_assoc, hD₀, Matrix.mul_one, Matrix.one_mul]
  let Z : Set (Matrix m n R) := {Y | X * (L * Y) = Y}
  have hZ : IsClosed Z := isClosed_eq
    (continuous_const.matrix_mul (continuous_const.matrix_mul continuous_id)) continuous_id
  have himage : (Units.val : GL n R → Matrix n n R) ''
      ((fun g : GL n R ↦ X * (g : Matrix n n R)) ⁻¹' K) =
      (fun Y ↦ L * Y) '' (K ∩ Z) := by
    ext B
    constructor
    · rintro ⟨g, hg, rfl⟩
      have hrec : L * (X * (g : Matrix n n R)) = g := by rw [← Matrix.mul_assoc, hL, one_mul]
      exact ⟨X * (g : Matrix n n R), ⟨hg, by simp only [Z, mem_ofPred_eq, hrec]⟩, hrec⟩
    · rintro ⟨Y, ⟨hY, heq⟩, rfl⟩
      have heq' : X * (L * Y) = Y := heq
      obtain ⟨D, hD⟩ := hsplit Y hY
      have hinv : (D * X) * (L * Y) = 1 := by rw [Matrix.mul_assoc, heq', hD]
      have hu : IsUnit ((D * X) * (L * Y)) := hinv.symm ▸ isUnit_one
      obtain ⟨g, hg⟩ := isUnit_of_mul_isUnit_right hu
      exact ⟨g, by simpa only [mem_preimage, hg, heq'], hg⟩
  apply (IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.isCompact_iff).mpr
  rw [himage]
  exact (hK.inter_right hZ).image (continuous_const.matrix_mul continuous_id)

/-- For an open subgroup, compact support in the split-frame locus ensures that only finitely
many cosets contribute. No covariance or choice of a particular set of representatives is
needed for this finiteness. -/
theorem finite_support_frameSection_summand
    {A C m n : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    [IsOpenUnits A] [Fintype m] [Fintype n] [DecidableEq n] [MulZeroOneClass C]
    (X : Matrix m n A) {H : Subgroup (GL n A)}
    (hH : IsOpen (H : Set (GL n A))) (χ : GL n A →* C) {Ψ : Matrix m n A → C}
    (hΨ : IsCompact (Function.support Ψ))
    (hsplit : ∀ Y ∈ Function.support Ψ, ∃ D : Matrix n m A, D * Y = 1)
    (r : GL n A ⧸ H → GL n A) (hr : ∀ q, (r q : GL n A ⧸ H) = q) :
    (Function.support fun q ↦ χ (r q) * Ψ (X * (r q : Matrix n n A))).Finite := by
  let K := (fun g : GL n A ↦ X * (g : Matrix n n A)) ⁻¹' Function.support Ψ
  have hK : IsCompact K := isCompact_preimage_mul_generalLinearGroup X hΨ hsplit
  have := QuotientGroup.discreteTopology hH
  refine (isCompact_iff_finite.mp (hK.image QuotientGroup.continuous_mk)).subset ?_
  intro q hq
  refine ⟨r q, ?_, hr q⟩
  simp only [K, mem_preimage, Function.mem_support]
  exact fun h ↦ Function.mem_support.mp hq (by rw [h, mul_zero])

end Matrix
