/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.TwoSided
public import TauCeti.RepresentationTheory.Tensor.External

/-!
# The matrix coefficients of a compact representation as test functions

Let `ρ` be a smooth representation of a topological group `G` on `V` whose matrix coefficients have
compact support (`Representation.HasCompactMatrixCoefficients`). For a smooth linear form `l` and a
vector `v`, the function `c_{l,v}(g) = l(ρ(g⁻¹) v)` is a test function, and `l ⊗ v ↦ c_{l,v}` is an
equivariant map `V^∨ ⊗ V → C_c^∞(G)` for `G × G`, where `G × G` acts on test functions by two-sided
translation (`Representation.compactMatrixCoefficient`). No measure is involved.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §5.2, p. 23.
-/

public section

open LocallyConstant Module TauCeti
open scoped TensorProduct

namespace Representation

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid V] [Module A V] (ρ : Representation A G V) [ρ.HasCompactMatrixCoefficients]

/-- **The matrix coefficients of a compact representation as test functions**: the
`G × G`-equivariant map `V^∨ ⊗ V → C_c^∞(G)` sending `l ⊗ v` to `g ↦ l(ρ(g⁻¹) v)`. -/
noncomputable def compactMatrixCoefficient :
    IntertwiningMap (ρ.smoothDual.externalTensor ρ) (compactlySupportedTwoSidedRep A G A) where
  toLinearMap := TensorProduct.lift <| LinearMap.mk₂ A
    (fun l v ↦ ⟨⟨fun g ↦ (l : Dual A V) (ρ g⁻¹ v),
        by simpa [Function.comp_def, matrixCoefficient_apply] using
          (ρ.isLocallyConstant_matrixCoefficient l v).comp_continuous continuous_inv⟩,
      mem_compactlySupported.2 <| by
        simpa [Function.comp_def, matrixCoefficient_apply] using
          (HasCompactMatrixCoefficients.hasCompactSupport_matrixCoefficient l.property
            v).comp_homeomorph (Homeomorph.inv G)⟩)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
  isIntertwining' p := TensorProduct.ext' fun l v ↦ by
    ext g
    simp [dual_apply, Dual.transpose_apply, ← mul_apply_eq_comp, ← map_mul, mul_assoc]

/-- The test function attached to `l ⊗ v` is `g ↦ l(ρ(g⁻¹) v)`. -/
@[simp]
theorem compactMatrixCoefficient_tmul_apply (l : ρ.dual.smoothVectors.toSubmodule) (v : V)
    (g : G) :
    (ρ.compactMatrixCoefficient (l ⊗ₜ v) : LocallyConstant G A) g = (l : Dual A V) (ρ g⁻¹ v) := by
  simp [compactMatrixCoefficient]

end Representation
