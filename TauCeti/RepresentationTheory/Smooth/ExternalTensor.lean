/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.RepresentationTheory.Tensor.External

/-!
# Smoothness of external tensor products

The external tensor product `ρ.externalTensor σ` of a smooth representation `ρ` of `G` and a smooth
representation `σ` of `H` is a smooth representation of `G × H`
(`Representation.instIsSmoothExternalTensor`).
-/

public section

open scoped TensorProduct

namespace Representation

variable {k G H V W : Type*} [CommSemiring k] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k H W}

/-- The external tensor product of two smooth representations is smooth. -/
instance instIsSmoothExternalTensor [SeparatelyContinuousMul G] [SeparatelyContinuousMul H]
    [ρ.IsSmooth] [σ.IsSmooth] : (ρ.externalTensor σ).IsSmooth := by
  have h₁ : IsSmooth (ρ.comp (MonoidHom.fst G H)) := .comp continuous_fst
  have h₂ : IsSmooth (σ.comp (MonoidHom.snd G H)) := .comp continuous_snd
  have h : ρ.externalTensor σ =
      tprod (ρ.comp (MonoidHom.fst G H)) (σ.comp (MonoidHom.snd G H)) :=
    MonoidHom.ext fun p ↦ by simp [tprod_apply]
  rw [h]
  infer_instance

end Representation
