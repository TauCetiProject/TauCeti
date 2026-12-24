/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Complex.Whitney.Pi
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Transverse

/-!
# A product of first Chern classes with one transverse common zero

Let `L₀, …, L_r` be complex line bundles over a compact manifold `M` of dimension `2r + 2` with a
homological orientation, and `σ₀, …, σ_r` continuous sections whose only common zero is a point
`z`. Together they form a section of the direct sum `L₀ ⊕ ⋯ ⊕ L_r`, whose Euler class is the
product `c₁(L₀) ⌣ ⋯ ⌣ c₁(L_r)` of the first Chern classes
(`TauCeti.complexEulerClass_pi_of_finrank_eq_one`). If this section is transverse at `z` in some
chart, its Euler number is `±1`
(`TauCeti.VectorBundleOrientation.isUnit_evalFundamentalClass_eulerClass_of_hasFDerivAt`), so the
product of the first Chern classes takes the value `±1` on the fundamental class of `M`.

## Main results

* `TauCeti.isUnit_evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass`: the product of
  the first Chern classes of complex lines with sections having a single common zero, transverse
  in some chart, takes the value `±1` on the fundamental class.
-/

public section

noncomputable section

open Bundle Module

namespace TauCeti

section LineSum

variable {M E' : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' M] {r : ℕ}
  {F : Fin (r + 1) → Type} [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace ℝ (F k)]
  [∀ k, NormedSpace ℂ (F k)] [∀ k, IsScalarTower ℝ ℂ (F k)] [∀ k, FiniteDimensional ℂ (F k)]
  {L : Fin (r + 1) → M → Type} [∀ k, TopologicalSpace (TotalSpace (F k) (L k))]
  [∀ k x, AddCommGroup (L k x)] [∀ k x, Module ℝ (L k x)] [∀ k x, Module ℂ (L k x)]
  [∀ k x, IsScalarTower ℝ ℂ (L k x)] [∀ k x, TopologicalSpace (L k x)]
  [∀ k, FiberBundle (F k) (L k)] [∀ k, VectorBundle ℂ (F k) (L k)]

/-- The underlying real vector bundle of the direct sum of the lines. -/
local instance : VectorBundle ℝ (∀ k, F k) (fun x ↦ ∀ k, L k x) :=
  VectorBundle.restrictScalars ℝ ℂ _ _

/-- **A product of first Chern classes with one transverse common zero.** Let `L₀, …, L_r` be
complex line bundles over a compact manifold `M` of dimension `2r + 2` with a homological
orientation, and `σ₀, …, σ_r` continuous sections vanishing simultaneously only at a point `z`.
Suppose that in a chart `φ` of `M`, with values in the sum of the model fibres, and trivializations
`eₖ` of the lines in their atlases at `z`, the map `y ↦ ((eₖ (σₖ (φ⁻¹ y))).2)ₖ` is differentiable at
`φ z` with derivative of nonzero determinant. Then the product `c₁(L₀) ⌣ ⋯ ⌣ c₁(L_r)` takes the
value `1` or `-1` on the fundamental class of `M`. -/
theorem isUnit_evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass
    (oM : HomologicalOrientation M E' (2 * r + 2)) (hE : finrank ℝ E' = 2 * r + 2)
    (hF : ∀ k, finrank ℂ (F k) = 1) {σ : ∀ k x, L k x}
    (hσ : ∀ k, Continuous fun x ↦ TotalSpace.mk' (F k) x (σ k x)) {z : M}
    (hZ : ∀ x, (∀ k, σ k x = 0) ↔ x = z) (e : ∀ k, Trivialization (F k) (π (F k) (L k)))
    [∀ k, MemTrivializationAtlas (e k)] (hze : ∀ k, z ∈ (e k).baseSet)
    (φ : OpenPartialHomeomorph M (∀ k, F k)) (hzφ : z ∈ φ.source)
    {A : (∀ k, F k) →L[ℝ] ∀ k, F k}
    (hA : HasFDerivAt (fun y k ↦ (e k ⟨φ.symm y, σ k (φ.symm y)⟩).2) A (φ z))
    (hdet : A.det ≠ 0) :
    IsUnit (oM.evalFundamentalClass hE (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
      ((TopCat.of M).degreeTwoCupMultilinear r fun k ↦ firstChernClass (F k) (L k))).down := by
  have h : finrank ℂ (∀ k, F k) = r + 1 := by simp [Module.finrank_pi_fintype, hF]
  have hR : finrank ℝ (∀ k, F k) = 2 * r + 2 := by
    rw [finrank_real_eq_two_mul_finrank_complex, h]
    ring
  -- The sections form one section of the direct sum, whose only zero is `z`.
  have hs : Continuous fun x ↦ TotalSpace.mk' (∀ k, F k) (E := fun x ↦ ∀ k, L k x) x
      (fun k ↦ σ k x) :=
    FiberBundle.Pi.continuous_iff.2 ⟨continuous_id, hσ⟩
  -- The product of the first Chern classes is the Euler class of the direct sum, read in the
  -- trivialization `(eₖ)ₖ` of the direct sum as the given map.
  rw [← complexEulerClass_pi_of_finrank_eq_one hF h, complexEulerClass_def]
  have (k : Fin (r + 1)) : (e k).IsLinear ℝ := Trivialization.isLinear_restrictScalars ℝ ℂ (e k)
  exact VectorBundleOrientation.isUnit_evalFundamentalClass_eulerClass_of_hasFDerivAt _ hR oM hs
    (Trivialization.pi e) hE (fun x ↦ funext_iff.trans (hZ x)) φ
    ((Trivialization.mem_pi_baseSet e).2 hze) hzφ hA hdet

end LineSum

end TauCeti
