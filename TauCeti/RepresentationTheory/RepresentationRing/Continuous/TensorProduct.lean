/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TensorProduct
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous

/-!
# Tensor product classes in the continuous representation ring

The product of the representation ring `TauCeti.contRepRing 𝕜 G` of continuous
finite-dimensional representations is the tensor product, `[X] * [V] = [X ⊗ V]`
(`TauCeti.SplitK0.of_mul_of`), where `X ⊗ V` is the tensor product in the monoidal category
`TauCeti.ContFDRep 𝕜 G`. This file reads that rule on continuous representations on
finite-dimensional normed spaces: whenever a continuous representation `ρ` on `W` is identified with
the tensor product of `σ` on `X` and `π` on `V`, by a linear equivalence `X ⊗[𝕜] V ≃ₗ[𝕜] W` that
intertwines `σ g ⊗ π g` with `ρ g`, its class is `[σ] * [π]`
(`ContRepresentation.contRepRing_of_eq_of_mul_of`). No norm on `X ⊗[𝕜] V` is involved, so this
applies to spaces such as cokernels, which are quotient normed spaces rather than inner product
spaces. On finite-dimensional inner product spaces the tensor product representation
`ContRepresentation.tprod σ π` has class `[σ] * [π]` (`ContRepresentation.contRepRing_of_tprod`).
-/

public section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace ContRepresentation

/-- **A model of a tensor product has the product class.** If a linear equivalence
`e : X ⊗[𝕜] V ≃ₗ[𝕜] W` sends `σ g x ⊗ π g v` to `ρ g (e (x ⊗ v))`, the class of `ρ` in the
representation ring is the product of the classes of `σ` and `π`. -/
theorem contRepRing_of_eq_of_mul_of {𝕜 G X V W : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [Monoid G] [TopologicalSpace G] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [FiniteDimensional 𝕜 X] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    {σ : ContRepresentation 𝕜 G X} {π : ContRepresentation 𝕜 G V}
    {ρ : ContRepresentation 𝕜 G W} (hσ : Continuous σ) (hπ : Continuous π) (hρ : Continuous ρ)
    (e : X ⊗[𝕜] V ≃ₗ[𝕜] W) (he : ∀ g x v, e (σ g x ⊗ₜ π g v) = ρ g (e (x ⊗ₜ v))) :
    (SplitK0.of (ContFDRep.ofContRepresentation ρ hρ) : contRepRing 𝕜 G) =
      SplitK0.of (ContFDRep.ofContRepresentation σ hσ) *
        SplitK0.of (ContFDRep.ofContRepresentation π hπ) := by
  rw [SplitK0.of_mul_of]
  refine SplitK0.of_congr (ObjectProperty.isoMk _ ?_)
  -- `e⁻¹` is an equivalence from `ρ` to the tensor product of the representations `σ` and `π`,
  -- which the carriers of `ContFDRep.ofContRepresentation` and the monoidal structure of `FDRep`
  -- identify with the tensor product of the two objects.
  let E₁ : Representation.Equiv ρ.toRepresentation
      (σ.toRepresentation.tprod π.toRepresentation) :=
    .mk e.symm fun g ↦ LinearMap.ext fun w ↦ by
      obtain ⟨z, rfl⟩ := e.surjective w
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
      induction z using TensorProduct.inductionOn with
      | tmul x v =>
        simpa [Representation.tprod_apply, toMonoidHom_apply] using (he g x v).symm
      | add y z hy hz => simp only [map_add, hy, hz]
  let E := (((FDRep.ofShrinkEquiv ρ.toRepresentation).trans E₁).trans
    ((ContFDRep.ofContRepresentationEquiv hσ).tprod
      (ContFDRep.ofContRepresentationEquiv hπ)).symm).trans
    (FDRep.tprodEquiv (ContFDRep.ofContRepresentation σ hσ).obj
      (ContFDRep.ofContRepresentation π hπ).obj).symm
  dsimp only [ObjectProperty.tensorObj_obj]
  rw [ContFDRep.ofContRepresentation_obj]
  exact E.toLinearEquiv.toFDRepIso fun g x ↦
    Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap g x

/-- **The class of a tensor product.** For continuous representations `σ` and `π` on
finite-dimensional inner product spaces, the class of the tensor product representation `σ ⊗ π`
in the representation ring is the product of the classes of `σ` and `π`. -/
@[simp]
theorem contRepRing_of_tprod {𝕜 G X V : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (σ : ContRepresentation 𝕜 G X) (π : ContRepresentation 𝕜 G V) (hσ : Continuous σ)
    (hπ : Continuous π) :
    (SplitK0.of (ContFDRep.ofContRepresentation (σ.tprod π) (continuous_tprod σ π hσ hπ)) :
      contRepRing 𝕜 G) =
      SplitK0.of (ContFDRep.ofContRepresentation σ hσ) *
        SplitK0.of (ContFDRep.ofContRepresentation π hπ) :=
  contRepRing_of_eq_of_mul_of hσ hπ _ (LinearEquiv.refl 𝕜 _) fun g x v ↦ by
    simp [tprod_apply]

end ContRepresentation
