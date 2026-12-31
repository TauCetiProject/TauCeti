/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.Complex.Basic

/-!
# Positive orthonormal frames of a Hermitian line

Let `W` be a complex line with a real inner product for which multiplication by `i` is an isometry,
that is, a Hermitian line with the real part of its Hermitian metric. For a unit vector `e` the pair
`(e, i e)` is an orthonormal basis of the real plane `W`, and it is positive for the orientation
underlying the complex structure
(`TauCeti.exists_orthonormalBasis_orientation_eq_complexOrientation`). For a complex line bundle
with such a metric this describes its complex orientation, whose Euler class is the first Chern
class, by orthonormal frames
(`TauCeti.VectorBundleOrientation.exists_orthonormalBasis_orientation_eq_complex`).

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (the canonical orientation of a complex vector space).
-/

public section

open Bundle Module
open scoped RealInnerProductSpace

namespace TauCeti

/-- **A Hermitian line has a positive orthonormal basis `(e, i e)`**, for the orientation underlying
its complex structure. -/
theorem exists_orthonormalBasis_orientation_eq_complexOrientation {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Module ℂ W] [IsScalarTower ℝ ℂ W]
    [FiniteDimensional ℂ W] (hI : ∀ v w : W, ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (h : 2 * finrank ℂ W = 2) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ W,
      b.toBasis.orientation = Orientation.reindex ℝ W (finCongr h) (complexOrientation W) ∧
        b 1 = Complex.I • b 0 := by
  have : FiniteDimensional ℝ W := Module.Finite.trans ℂ W
  have hW : finrank ℂ W = 1 := by omega
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨e, he⟩ := exists_norm_eq W zero_le_one
  have he₀ : e ≠ 0 := norm_ne_zero_iff.1 (he ▸ one_ne_zero)
  have heI : ⟪e, Complex.I • e⟫ = 0 := by
    have := real_inner_I_smul_left hI e e
    rw [real_inner_comm] at this
    linarith
  have hnI : ‖Complex.I • e‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, hI,
      real_inner_self_eq_norm_sq, he]
  have hon : Orthonormal ℝ ![e, Complex.I • e] := by
    simp [Orthonormal, Fin.forall_fin_two, Pairwise, he, hnI, heI, real_inner_comm]
  have hc : finrank ℝ W = Fintype.card (Fin 2) := by
    rw [finrank_real_eq_two_mul_finrank_complex, h, Fintype.card_fin]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hc
    (v := ![e, Complex.I • e]) (s := Set.univ) (hon.comp _ Subtype.val_injective)
  have hb₀ : b 0 = e := by simpa using hb 0 (Set.mem_univ _)
  have hb₁ : b 1 = Complex.I • e := by simpa using hb 1 (Set.mem_univ _)
  refine ⟨b, ?_, by rw [hb₀, hb₁]⟩
  -- `(e, i e)` is the image of `(1, i)` under the complex linear isomorphism `z ↦ z e`.
  let f : ℂ ≃ₗ[ℂ] W := LinearEquiv.toSpanNonzeroSingleton ℂ W e he₀ ≪≫ₗ
    LinearEquiv.ofTop _ ((finrank_eq_one_iff_of_ne_zero e he₀).1 hW)
  have hf (z : ℂ) : f z = z • e := by simp [f]
  have hbf : b.toBasis = Complex.basisOneI.map (f.restrictScalars ℝ) :=
    Basis.eq_of_apply_eq fun i ↦ by fin_cases i <;> simp [hf, hb₀, hb₁]
  rw [hbf, Basis.orientation_map, ← Complex.orientation, ← reindex_complexOrientation_complex,
    Orientation.map_reindex, f.map_complexOrientation,
    Orientation.reindex_finCongr_reindex_finCongr]

/-- **The complex orientation of a Hermitian line bundle has the orthonormal frames `(e, i e)`.**
Let `E` be a complex line bundle whose fibres have real inner products for which multiplication by
`i` is an isometry. Then every fibre has an orthonormal basis `(e, i e)`, positive for the
orientation underlying the complex structure of `E`. -/
theorem VectorBundleOrientation.exists_orthonormalBasis_orientation_eq_complex
    {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] {E : B → Type*}
    [TopologicalSpace (TotalSpace F E)]
    [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, IsScalarTower ℝ ℂ (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
    (hI : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫) (h : 2 * finrank ℂ F = 2)
    (x : B) :
    haveI := VectorBundle.restrictScalars ℝ ℂ F E
    ∃ b : OrthonormalBasis (Fin 2) ℝ (E x),
      b.toBasis.orientation = reindex (finCongr h) (complex F E) x ∧ b 1 = Complex.I • b 0 := by
  have := VectorBundle.finiteDimensional ℂ F E x
  have := VectorBundle.restrictScalars ℝ ℂ F E
  obtain ⟨b, hb, hb₁⟩ := exists_orthonormalBasis_orientation_eq_complexOrientation (hI x)
    (by rwa [VectorBundle.finrank_eq ℂ F E x])
  exact ⟨b, by rw [hb, reindex_apply, complex_apply, Orientation.reindex_finCongr_reindex_finCongr],
    hb₁⟩

end TauCeti
