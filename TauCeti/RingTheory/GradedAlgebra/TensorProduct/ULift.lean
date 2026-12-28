/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.ULift
public import TauCeti.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.RingTheory.GradedAlgebra.ULift

/-!
# Universe lifts of graded tensor products

The signed graded tensor product of the universe lifts of two graded algebras
(`TauCeti.uliftGrading`) is the universe lift of their graded tensor product, by a `ULift S`-linear
equivalence that lowers both factors of a pure tensor and preserves total degree.

## Main definitions

* `TauCeti.gradedTensorULiftEquiv`: the comparison.
* `TauCeti.gradedTensorULiftEquiv_tmul`: its evaluation on pure tensors.
* `TauCeti.isHomogeneous_gradedTensorULiftEquiv`: it preserves total degree.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe uR uA uB uLift uι

variable {S : Type uR} {M : Type uA} {N : Type uB}
  [CommRing S] [Ring M] [Algebra S M] [Ring N] [Algebra S N]
  {ι : Type uι} [CommSemiring ι] [DecidableEq ι] [Module ι (Additive ℤˣ)]
  {𝓜 : ι → Submodule S M} {𝓝 : ι → Submodule S N} [GradedAlgebra 𝓜] [GradedAlgebra 𝓝]

attribute [local instance] ULift.algebra'

/-- The graded tensor equivalence `GradedTensorProduct.of` viewed over the lifted scalar ring. -/
private noncomputable def scalarGradedTensorOf :
    M ⊗[S] N ≃ₗ[ULift.{uLift} S] 𝓜 ᵍ⊗[S] 𝓝 :=
  (GradedTensorProduct.of S 𝓜 𝓝).restrictScalars (ULift.{uLift} S)

/-- `scalarGradedTensorOf` is `GradedTensorProduct.of` on elements. -/
@[simp]
private theorem scalarGradedTensorOf_apply (x : M ⊗[S] N) :
    scalarGradedTensorOf.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝) x =
      GradedTensorProduct.of S 𝓜 𝓝 x := (rfl)

/-- The first two stages of the comparison: undo `GradedTensorProduct.of` over the lifted
scalars, then lower the ordinary tensor product. -/
private noncomputable def gradedTensorULiftLower :
    uliftGrading.{uR, uA, uLift} 𝓜 ᵍ⊗[ULift.{uLift} S]
      uliftGrading.{uR, uB, uLift} 𝓝 ≃ₗ[ULift.{uLift} S] M ⊗[S] N :=
  (GradedTensorProduct.of (ULift.{uLift} S) (uliftGrading.{uR, uA, uLift} 𝓜)
    (uliftGrading.{uR, uB, uLift} 𝓝)).symm ≪≫ₗ
    tensorProductULiftEquiv (S := S) (M := M) (N := N)

/-- The first two stages evaluate as the lowering applied after undoing `GradedTensorProduct.of`. -/
private theorem gradedTensorULiftLower_apply
    (x : uliftGrading.{uR, uA, uLift} 𝓜 ᵍ⊗[ULift.{uLift} S] uliftGrading.{uR, uB, uLift} 𝓝) :
    gradedTensorULiftLower.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝) x =
      tensorProductULiftEquiv (S := S) (M := M) (N := N)
        ((GradedTensorProduct.of (ULift.{uLift} S) (uliftGrading.{uR, uA, uLift} 𝓜)
          (uliftGrading.{uR, uB, uLift} 𝓝)).symm x) := (rfl)

omit [Module ι (Additive ℤˣ)] in
/-- `tensorProductULiftEquiv_tmul`, stated with the module instances that
`GradedTensorProduct.of` uses on the lifted factors. -/
private theorem tensorProductULiftEquiv_tmul_of (a : ULift.{uLift} M) (b : ULift.{uLift} N) :
    tensorProductULiftEquiv (S := S) (M := M) (N := N)
      ((GradedTensorProduct.of (ULift.{uLift} S) (uliftGrading.{uR, uA, uLift} 𝓜)
        (uliftGrading.{uR, uB, uLift} 𝓝)).symm (a ᵍ⊗ₜ[ULift.{uLift} S] b)) =
      a.down ⊗ₜ[S] b.down := by
  rw [GradedTensorProduct.tmul, GradedTensorProduct.of_symm_of]
  exact tensorProductULiftEquiv_tmul a b

/-- The first two stages lower both factors of a graded pure tensor. -/
private theorem gradedTensorULiftLower_tmul (a : ULift.{uLift} M) (b : ULift.{uLift} N) :
    gradedTensorULiftLower.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)
      (a ᵍ⊗ₜ[ULift.{uLift} S] b) = a.down ⊗ₜ[S] b.down := by
  rw [gradedTensorULiftLower_apply, tensorProductULiftEquiv_tmul_of]

/-- The graded tensor product of the lifted gradings is the lift of the graded tensor product. -/
noncomputable def gradedTensorULiftEquiv :
    uliftGrading.{uR, uA, uLift} 𝓜 ᵍ⊗[ULift.{uLift} S]
      uliftGrading.{uR, uB, uLift} 𝓝 ≃ₗ[ULift.{uLift} S]
      ULift.{uLift} (𝓜 ᵍ⊗[S] 𝓝) :=
  gradedTensorULiftLower.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝) |>.trans
    (scalarGradedTensorOf.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)) |>.trans
    (ULift.moduleEquiv : ULift.{uLift} (𝓜 ᵍ⊗[S] 𝓝) ≃ₗ[ULift.{uLift} S] 𝓜 ᵍ⊗[S] 𝓝).symm

/-- The graded tensor lift comparison evaluates on pure tensors by lowering both factors. -/
@[simp]
theorem gradedTensorULiftEquiv_tmul (a : ULift.{uLift} M) (b : ULift.{uLift} N) :
    (gradedTensorULiftEquiv.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)
      (a ᵍ⊗ₜ[ULift.{uLift} S] b)).down = a.down ᵍ⊗ₜ[S] b.down := by
  simp only [gradedTensorULiftEquiv, LinearEquiv.trans_apply, gradedTensorULiftLower_tmul,
    scalarGradedTensorOf_apply, ULift.moduleEquiv_symm_apply, GradedTensorProduct.tmul]

/-- The graded tensor lift comparison preserves total degree. -/
theorem isHomogeneous_gradedTensorULiftEquiv :
    LinearMap.IsHomogeneous
      (gradedTensorULiftEquiv.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)).toLinearMap
      (gradedTensorGrading (uliftGrading.{uR, uA, uLift} 𝓜) (uliftGrading.{uR, uB, uLift} 𝓝))
      (uliftGrading.{uR, max uA uB, uLift} (gradedTensorGrading 𝓜 𝓝)) 0 := by
  apply LinearMap.isHomogeneous_def.mpr
  intro n x hx
  rw [add_zero]
  refine (gradedTensorGrading_le_of_add_eq (uliftGrading.{uR, uA, uLift} 𝓜)
    (uliftGrading.{uR, uB, uLift} 𝓝) (C := Submodule.comap
      (gradedTensorULiftEquiv.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)).toLinearMap
      (uliftGrading.{uR, max uA uB, uLift} (gradedTensorGrading 𝓜 𝓝) n)) ?_) hx
  intro p q hpq a ha b hb
  rw [Submodule.mem_comap, mem_uliftGrading_iff, LinearEquiv.coe_toLinearMap,
    gradedTensorULiftEquiv_tmul]
  rw [mem_uliftGrading_iff] at ha hb
  rw [← hpq]
  exact tmul_mem_gradedTensorGrading 𝓜 𝓝 ha hb

end TauCeti
