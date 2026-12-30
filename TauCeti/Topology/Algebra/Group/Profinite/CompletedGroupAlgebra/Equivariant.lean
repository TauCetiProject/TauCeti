/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.CompletedGroupAlgebraModule
import TauCeti.NumberTheory.Padics.Module

/-!
# Equivariant maps of completed group algebra modules for abelian pro-p groups

Continuous equivariant homomorphisms of abelian pro-`p` groups intertwine their completed
`ℤ_[p]`-group algebra actions, even when the acting groups differ along a continuous group
homomorphism. This follows from `AddMonoidHom.toPadicIntLinearMap` and the general semilinearity
theorem `TauCeti.completedGroupAlgebra.map_smul_of_forall_of_smul` in `Map.lean`.

## Main results

* `TauCeti.IsProP.map_completedGroupAlgebraModule_smul`: continuous equivariant homomorphisms
  intertwine completed scalars along the induced homomorphism of completed group algebras.
* `TauCeti.IsProP.toCompletedContinuousLinearMap`: for a fixed acting group, such a homomorphism
  is a continuous linear map over its completed group algebra.
-/

public section

namespace TauCeti.IsProP

variable {p : ℕ} [Fact p.Prime] {X Y : Type*} [CommGroup X] [CommGroup Y]
  [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X] [TotallyDisconnectedSpace X]
  [TopologicalSpace Y] [IsTopologicalGroup Y] [CompactSpace Y] [TotallyDisconnectedSpace Y]
  (hX : IsProP p X) (hY : IsProP p Y)

variable {Γ Δ : Type*} [Group Γ] [Group Δ] [TopologicalSpace Γ] [TopologicalSpace Δ]
  [CompactSpace Γ] [CompactSpace Δ] [SeparatelyContinuousMul Γ] [SeparatelyContinuousMul Δ]
  [MulDistribMulAction Γ X] [MulDistribMulAction Δ Y]
  [ContinuousSMul Γ X] [ContinuousSMul Δ Y]

/-- A continuous equivariant homomorphism of abelian pro-p groups intertwines completed
scalars, including when the acting groups change along a continuous homomorphism. -/
theorem map_completedGroupAlgebraModule_smul (φ : Γ →* Δ) (hφ : Continuous φ)
    (f : X →* Y) (hf : Continuous f) (he : ∀ γ x, f (γ • x) = φ γ • f x)
    (a : completedGroupAlgebra ℤ_[p] Γ) (x : Additive X) :
    letI := hX.completedGroupAlgebraModule Γ
    letI := hY.completedGroupAlgebraModule Δ
    Additive.ofMul (f (a • x).toMul) =
      completedGroupAlgebra.map ℤ_[p] φ hφ a • Additive.ofMul (f x.toMul) := by
  let := hX.module
  let := hY.module
  let := hX.completedGroupAlgebraModule Γ
  let := hY.completedGroupAlgebraModule Δ
  have := hX.isScalarTower_completedGroupAlgebraModule Γ
  have := hY.isScalarTower_completedGroupAlgebraModule Δ
  have := hX.continuousSMul_completedGroupAlgebraModule Γ
  have := hY.continuousSMul_completedGroupAlgebraModule Δ
  have := hY.isCompactModule.t2Space
  have := hX.continuousSMul_module
  have := hY.continuousSMul_module
  have hcoe := AddMonoidHom.coe_toPadicIntLinearMap p (MonoidHom.toAdditive f) hf
  simpa only [hcoe, MonoidHom.coe_toAdditive, Function.comp_apply] using
    completedGroupAlgebra.map_smul_of_forall_of_smul φ hφ
      (completedGroupAlgebra.continuous_map ℤ_[p] φ hφ)
      ((MonoidHom.toAdditive f).toPadicIntLinearMap p hf)
      (fun γ m ↦ by simp only [hX.completedGroupAlgebraModule_of_smul,
        hY.completedGroupAlgebraModule_of_smul, hcoe, MonoidHom.coe_toAdditive,
        Function.comp_apply, Additive.toMul_smul, he, Additive.ofMul_smul]) a x

/-- For a fixed acting group, a continuous equivariant homomorphism of abelian pro-p groups
is a continuous linear map over the completed group algebra. -/
noncomputable def toCompletedContinuousLinearMap [MulDistribMulAction Γ Y] [ContinuousSMul Γ Y]
    (f : X →* Y) (hf : Continuous f) (he : ∀ (γ : Γ) x, f (γ • x) = γ • f x) :
    letI := hX.completedGroupAlgebraModule Γ
    letI := hY.completedGroupAlgebraModule Γ
    Additive X →L[completedGroupAlgebra ℤ_[p] Γ] Additive Y :=
  letI := hX.completedGroupAlgebraModule Γ
  letI := hY.completedGroupAlgebraModule Γ
  { toFun x := Additive.ofMul (f x.toMul)
    map_add' x y := map_mul f x.toMul y.toMul
    map_smul' a x := by
      have h := hX.map_completedGroupAlgebraModule_smul hY (MonoidHom.id Γ)
        continuous_id f hf he a x
      simpa only [completedGroupAlgebra.map_id, AlgHom.id_apply, RingHom.id_apply] using h
    cont := hf }

@[simp]
theorem toCompletedContinuousLinearMap_apply [MulDistribMulAction Γ Y] [ContinuousSMul Γ Y]
    (f : X →* Y) (hf : Continuous f) (he : ∀ (γ : Γ) x, f (γ • x) = γ • f x)
    (x : Additive X) :
    hX.toCompletedContinuousLinearMap hY f hf he x = Additive.ofMul (f x.toMul) := (rfl)

end TauCeti.IsProP
