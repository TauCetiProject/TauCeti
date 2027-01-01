/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.ContinuousParameter.Basic
public import TauCeti.RepresentationTheory.Langlands.LParameter.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.CondensedFamily

/-!
# Continuous parameters over `ℚ_ℓ` and L-parameters

Let a discrete group `Q` act on an affine group `G` over `ℤ_ℓ`, let `η : Γ → Q` be a continuous
homomorphism from a locally compact group, such as the Weil group of a local field, and let `Λ` be a
finite-dimensional commutative `ℚ_ℓ`-algebra, for example a finite extension of `ℚ_ℓ`. There are two
notions of a parameter of `Γ` with values in `G(Λ)`.

* A continuous parameter `TauCeti.Langlands.ContinuousParameter` uses the `ℓ`-adic topology of `Λ`.
* An L-parameter `TauCeti.LParameter` in the sense of Fargues and Scholze does not use a topology on
  `Λ`. The coordinates of the crossed cocycle are, on each compact subset, continuous functions to
  a finitely generated `ℤ_ℓ`-submodule of `Λ`.

This file shows that they agree, compatibly with conjugation, change of coefficients and
restriction. The input is `TauCeti.isCondensedFamily_padicInt_iff_continuous`: a family of points
with values in `Λ` is condensed if and only if it is continuous.

## Main definitions

* `TauCeti.LParameter.continuousParameterEquiv`: the L-parameters over `Λ` are the continuous
  parameters over `Λ`.

## Main results

* `TauCeti.LParameter.continuousParameterEquiv_map`,
  `TauCeti.LParameter.continuousParameterEquiv_comap` and
  `TauCeti.LParameter.continuousParameterEquiv_smul`: compatibility with change of coefficients,
  restriction and conjugation.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.Langlands

namespace TauCeti

variable {ℓ : ℕ} [Fact ℓ.Prime] {Λ Λ' : Type*}
  [CommRing Λ] [Algebra ℚ_[ℓ] Λ] [FiniteDimensional ℚ_[ℓ] Λ] [Algebra ℤ_[ℓ] Λ]
  [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] Λ] [TopologicalSpace Λ] [IsTopologicalAddGroup Λ]
  [ContinuousSMul ℚ_[ℓ] Λ] [T2Space Λ]
  [CommRing Λ'] [Algebra ℚ_[ℓ] Λ'] [FiniteDimensional ℚ_[ℓ] Λ'] [Algebra ℤ_[ℓ] Λ']
  [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] Λ'] [TopologicalSpace Λ'] [IsTopologicalAddGroup Λ']
  [ContinuousSMul ℚ_[ℓ] Λ'] [T2Space Λ']

namespace LParameter

variable {H : _root_.CommHopfAlgCat ℤ_[ℓ]} {Γ Q : Type*} [Group Γ] [TopologicalSpace Γ]
  [CompactlyCoherentSpace Γ] [Group Q] [TopologicalSpace Q] {ρ : Q →* Aut H} {η : Γ →ₜ* Q}

/-- **L-parameters over `ℚ_ℓ` are continuous parameters.** Let `Λ` be a finite-dimensional
commutative `ℚ_ℓ`-algebra, for example a finite extension of `ℚ_ℓ`, with its `ℓ`-adic topology. The
L-parameters of `Γ` with values in `G(Λ)` in the sense of Fargues and Scholze are the continuous
homomorphisms `Γ → G(Λ) ⋊ Γ` over `Γ`. -/
def continuousParameterEquiv :
    LParameter ρ η Λ ≃ ContinuousParameter (ρ.comp (η : Γ →* Q)) Λ where
  toFun φ := .ofCrossedCocycle
    (φ.toCrossedCocycle.map (.id _) fun γ x ↦ by simp [pointsAction_comp])
    ((isCondensedFamily_padicInt_iff_continuous.1 φ.isCondensedFamily).congr fun γ ↦ by simp)
  invFun φ :=
    ⟨φ.toCrossedCocycle.map (.id _) fun γ x ↦ by simp [pointsAction_comp],
      isCondensedFamily_padicInt_iff_continuous.2 <|
        φ.continuous_toCrossedCocycle.congr fun γ ↦ by simp⟩
  left_inv φ := LParameter.ext fun γ ↦ by simp
  right_inv φ := ContinuousParameter.ext fun γ ↦ by simp

@[simp]
theorem continuousParameterEquiv_apply (φ : LParameter ρ η Λ) (γ : Γ) :
    continuousParameterEquiv φ γ = ⟨φ γ, γ⟩ := by
  simp [continuousParameterEquiv]

@[simp]
theorem continuousParameterEquiv_symm_apply (φ : ContinuousParameter (ρ.comp (η : Γ →* Q)) Λ)
    (γ : Γ) : continuousParameterEquiv.symm φ γ = (φ γ).left := by
  simp [continuousParameterEquiv]

/-- The comparison of L-parameters with continuous parameters is compatible with change of
coefficients. -/
theorem continuousParameterEquiv_map (f : Λ →A[ℤ_[ℓ]] Λ') (φ : LParameter ρ η Λ) :
    continuousParameterEquiv (φ.map (f : Λ →ₐ[ℤ_[ℓ]] Λ')) = (continuousParameterEquiv φ).map f :=
  ContinuousParameter.ext fun γ ↦ by simp

/-- The comparison of L-parameters with continuous parameters is compatible with restriction along a
continuous homomorphism. -/
theorem continuousParameterEquiv_comap {Δ : Type*} [Group Δ] [TopologicalSpace Δ]
    [CompactlyCoherentSpace Δ] (f : Δ →ₜ* Γ) (φ : LParameter ρ η Λ) :
    continuousParameterEquiv (φ.comap f) = (continuousParameterEquiv φ).comap f :=
  -- The two sides are parameters for `ρ.comp (η.comp f)` and `(ρ.comp η).comp f`, which agree by
  -- definition, but not syntactically, so the formulas for them are used as terms.
  ContinuousParameter.ext fun δ ↦ calc
    _ = φ.comap f δ := congrArg left (continuousParameterEquiv_apply (φ.comap f) δ)
    _ = (continuousParameterEquiv φ (f δ)).left := by simp
    _ = _ := (congrArg left ((continuousParameterEquiv φ).comap_apply f δ)).symm

/-- The comparison of L-parameters with continuous parameters is compatible with the conjugation
actions of `G(Λ)`. -/
theorem continuousParameterEquiv_smul [DiscreteTopology Q]
    [SeparatelyContinuousMul (LGroup (ρ.comp (η : Γ →* Q)) Λ)] (g : WithConv (H →ₐ[ℤ_[ℓ]] Λ))
    (φ : LParameter ρ η Λ) :
    continuousParameterEquiv (g • φ) = g • continuousParameterEquiv φ :=
  ContinuousParameter.ext fun γ ↦ by
    simp [pointsAction_comp]

end LParameter

end TauCeti
