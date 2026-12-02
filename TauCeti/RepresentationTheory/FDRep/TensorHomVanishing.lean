/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.FDRep
import Mathlib.RingTheory.Flat.Basic
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Vanishing of self-tensor Hom spaces in `FDRep`

Over an algebraically closed field, if a central element `g₀ : G` has no eigenvalue `1` on `V`,
then `Hom_G(X, V ⊗ X) = 0` for every simple `X : FDRep k G`
(`FDRep.finrank_hom_tensor_self_eq_zero_of_central_of_not_hasEigenvalue_one`).

## Main results

* `FDRep.finrank_hom_tensor_self_eq_zero_of_central_of_not_hasEigenvalue_one`: vanishing of
  `dim_k Hom_G(X, V ⊗ X)` from a central element without eigenvalue `1` on `V`.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u v

namespace FDRep

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- Over an algebraically closed field, if a central group element `g₀` has no eigenvalue `1` on
`V`, then `dim_k Hom_G(X, V ⊗ X) = 0` for every simple object `X : FDRep k G`. -/
theorem finrank_hom_tensor_self_eq_zero_of_central_of_not_hasEigenvalue_one [IsAlgClosed k]
    {V : FDRep k G} {g₀ : G} (hcomm : ∀ h : G, g₀ * h = h * g₀)
    (hev : ¬ Module.End.HasEigenvalue (V.ρ g₀) 1) (X : FDRep k G) [Simple X] :
    Module.finrank k (X ⟶ V ⊗ X) = 0 := by
  have hX : _root_.Representation.IsIrreducible X.ρ := FDRep.isIrreducible_of_simple X
  obtain ⟨μ, hμ⟩ := hX.exists_forall_apply_eq_smul (X.ρ g₀) fun h x ↦ by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, hcomm h]
  have hμ0 : μ ≠ 0 := by
    have := hX.nontrivial; obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    rintro rfl; apply hx₀
    calc x₀ = X.ρ (g₀⁻¹ * g₀) x₀ := by simp
      _ = X.ρ g₀⁻¹ (X.ρ g₀ x₀) := by rw [map_mul, mul_apply_eq_comp]
      _ = 0 := by rw [hμ x₀, zero_smul, map_zero]
  have htens : (V ⊗ X : FDRep k G).ρ g₀ = μ • (V.ρ g₀).rTensor X := by
    have hX_map : X.ρ g₀ = μ • LinearMap.id := LinearMap.ext fun y ↦ by simp [hμ y]
    rw [FDRep.tensor_ρ, hX_map]
    exact TensorProduct.ext' fun v y ↦ by simp [TensorProduct.tmul_smul]
  have hker : LinearMap.ker (V.ρ g₀ - 1) = ⊥ := by
    simpa [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def] using hev
  have hinj : Function.Injective ((V.ρ g₀ - 1).rTensor X) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := X) _ (LinearMap.ker_eq_bot.mp hker)
  have hf0 (f : X ⟶ V ⊗ X) : f = 0 := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext; refine LinearMap.ext fun x ↦ ?_
    set z : V ⊗[k] X := f.hom.hom.hom x
    have heq : (V ⊗ X : FDRep k G).ρ g₀ z = μ • z := by
      simpa only [LinearMap.comp_apply, hμ x, map_smul] using
        (LinearMap.congr_fun (FDRep.hom_hom_hom_comm f g₀) x).symm
    rw [htens, LinearMap.smul_apply] at heq
    have hz : (V.ρ g₀).rTensor X z = z := smul_right_injective _ hμ0 heq
    have hz0 : ((V.ρ g₀ - 1).rTensor X) z = 0 := by simp [hz, Module.End.one_eq_id]
    rw [FDRep.zero_hom_hom_hom_apply]; exact hinj (hz0.trans (map_zero _).symm)
  have : Subsingleton (X ⟶ V ⊗ X) := ⟨fun φ ψ ↦ (hf0 φ).trans (hf0 ψ).symm⟩
  exact Module.finrank_zero_of_subsingleton

end FDRep
