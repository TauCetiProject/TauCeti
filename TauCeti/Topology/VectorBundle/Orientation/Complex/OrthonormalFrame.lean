/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.Complex.Orientation

/-!
# Positive orthonormal frames of a Hermitian line bundle

Let `E` be a complex line bundle whose fibres have real inner products for which multiplication by
`i` is an isometry. The complex orientation of `E`, whose Euler class is the first Chern class, has
the orthonormal frames `(e, i e)`, for the unit vectors `e` of the fibres
(`TauCeti.VectorBundleOrientation.exists_orthonormalBasis_orientation_eq_complex`). This is
`TauCeti.exists_orthonormalBasis_orientation_eq_complexOrientation` in each fibre.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (the canonical orientation of a complex vector bundle).
-/

public section

open Bundle Module
open scoped RealInnerProductSpace

namespace TauCeti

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
