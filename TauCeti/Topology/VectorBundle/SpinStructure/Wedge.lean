/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Bilinear
public import TauCeti.Topology.VectorBundle.SpinStructure.Vector
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# The wedge of vectors of a `Spinᶜ` structure of rank four

Let `s` be a `Spinᶜ` structure of rank four on a real vector bundle `E → X` with fibre inner
products, with vector bundle `Λ¹_s` (`TauCeti.SpinCStructure.vectorBundle`) and bundle of
two-vectors `Λ²_s` (`TauCeti.SpinCStructure.twoFormBundle`). The wedge `(v, w) ↦ v ∧ w` of the model
vectors is a `Spinᶜ(4)`-equivariant continuous bilinear map, so it descends to a bilinear map
`Λ¹_s x × Λ¹_s x → Λ²_s x`. Through the identifications `E x ≃ Λ¹_s x` and `⋀² (E x) ≃ Λ²_s x` it
is the wedge of vectors of `E x`.

## Main definitions

* `TauCeti.SpinCStructure.TwoFormModel.wedgeL`: the wedge of model vectors.

## Main results

* `TauCeti.SpinCStructure.TwoFormModel.wedgeL_smul_smul`: the model wedge is equivariant.
* `TauCeti.SpinCStructure.bilinearMap_wedgeL_vectorEquiv`: its descent is the wedge of vectors of
  `E x`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §3 and Appendix D.
-/

public section

noncomputable section

open Bundle Module TauCeti CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra

universe w

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

namespace TauCeti.SpinCStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_wedgeModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-! ### The model wedge -/

namespace TwoFormModel

variable (hQ b) in
/-- The wedge `(v, w) ↦ v ∧ w` of the model vectors, as a continuous real-bilinear map. -/
def wedgeL : VectorModel hQ b →L[ℝ] VectorModel hQ b →L[ℝ] TwoFormModel hQ b :=
  LinearMap.toContinuousBilinearMap <|
    ((TensorProduct.mk ℝ V V).compr₂
      ((toExteriorPower (hQ := hQ) (b := b)).symm.toLinearEquiv.toLinearMap ∘ₗ
        exteriorPower.wedgeTwo)).compl₁₂
      (VectorModel.toVector (hQ := hQ) (b := b)).toLinearEquiv.toLinearMap
      (VectorModel.toVector (hQ := hQ) (b := b)).toLinearEquiv.toLinearMap

/-- The model wedge is `v ∧ w` in `⋀² V`. -/
@[simp]
theorem toExteriorPower_wedgeL_apply_apply (v w : VectorModel hQ b) :
    toExteriorPower (wedgeL hQ b v w) =
      exteriorPower.ιMulti ℝ 2 ![VectorModel.toVector v, VectorModel.toVector w] := by
  simp [wedgeL]

/-- The model wedge is `Spinᶜ(4)`-equivariant. -/
theorem wedgeL_smul_smul (g : SpinC) (v w : VectorModel hQ b) :
    wedgeL hQ b (g • v) (g • w) = g • wedgeL hQ b v w :=
  toExteriorPower.injective <| by
    simp only [toExteriorPower_smul, toExteriorPower_wedgeL_apply_apply,
      VectorModel.toVector_smul, exteriorPower.map_apply_ιMulti_two]

end TwoFormModel

open TwoFormModel

/-! ### The wedge in the associated bundles -/

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

/-- **The wedge in the associated bundles**: the two-vector `v ∧ w` of `E x`, as an element of
`Λ²_s x`, is the descent of the model wedge evaluated on the classes of `v` and `w` in `Λ¹_s x`. -/
theorem bilinearMap_wedgeL_vectorEquiv (s : SpinCStructure F E 4) {x : X} (v w : E x) :
    AssociatedBundle.bilinearMap (P := s.P) (wedgeL hQ b) wedgeL_smul_smul x
        (s.vectorEquiv hQ b x v) (s.vectorEquiv hQ b x w) =
      s.twoFormEquiv hQ b x (exteriorPower.ιMulti ℝ 2 ![v, w]) := by
  obtain ⟨p⟩ := s.nonempty_P x
  rw [vectorEquiv_apply s p, vectorEquiv_apply s p, AssociatedBundle.bilinearMap_mk,
    twoFormEquiv_apply s p]
  congr 1
  apply (toExteriorPower (hQ := hQ) (b := b)).injective
  rw [toExteriorPower_wedgeL_apply_apply, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    exteriorPower.map_apply_ιMulti_two, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv]

end TauCeti.SpinCStructure
