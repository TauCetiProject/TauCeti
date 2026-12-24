/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Topology.Defs.Basic

/-!
# Coefficientwise continuous maps to a tensor product

Let `R` and `N` be modules over a commutative semiring `k`, and let `N` carry a topology. A map
`σ : X → R ⊗[k] N` from a topological space is *coefficientwise continuous*
(`TauCeti.IsCoefficientwiseContinuous`) if it is a finite sum `x ↦ ∑ i, r i ⊗ τ i x` with
coefficients `r i` in `R` and continuous maps `τ i : X → N`. This is a notion of continuity for
families of maps `X → N` with coefficients in `R`, and it involves no topology on `R` or on
`R ⊗[k] N`.

## Main results

* `TauCeti.IsCoefficientwiseContinuous.of_basis`: if `R` is finite and free over `k`, a map is
  coefficientwise continuous as soon as its coordinates in a basis of `R` are continuous.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {k : Type*} [CommSemiring k] {R : Type*} [AddCommMonoid R] [Module k R]
  {N : Type*} [AddCommMonoid N] [Module k N] [TopologicalSpace N]
  {X : Type*} [TopologicalSpace X]

/-- A map `σ : X → R ⊗[k] N` is *coefficientwise continuous* if it is a finite sum
`x ↦ ∑ i, r i ⊗ τ i x` with coefficients `r i` in `R` and continuous maps `τ i : X → N`. No
topology on `R ⊗[k] N` is involved. -/
def IsCoefficientwiseContinuous (σ : X → R ⊗[k] N) : Prop :=
  ∃ (n : ℕ) (r : Fin n → R) (τ : Fin n → X → N),
    (∀ i, Continuous (τ i)) ∧ ∀ x, σ x = ∑ i, r i ⊗ₜ[k] τ i x

/-- A map is coefficientwise continuous exactly when it is a finite sum of continuous maps with
coefficients in `R`. -/
theorem isCoefficientwiseContinuous_iff {σ : X → R ⊗[k] N} :
    IsCoefficientwiseContinuous σ ↔ ∃ (n : ℕ) (r : Fin n → R) (τ : Fin n → X → N),
      (∀ i, Continuous (τ i)) ∧ ∀ x, σ x = ∑ i, r i ⊗ₜ[k] τ i x :=
  Iff.rfl

namespace IsCoefficientwiseContinuous

/-- A continuous map `τ : X → N`, with constant coefficient `r`, is coefficientwise
continuous. -/
theorem tmul (r : R) {τ : X → N} (hτ : Continuous τ) :
    IsCoefficientwiseContinuous fun x => r ⊗ₜ[k] τ x :=
  ⟨1, fun _ => r, fun _ => τ, fun _ => hτ, fun _ => by simp⟩

/-- If `R` is finite and free over `k`, a map to `R ⊗[k] N` is coefficientwise continuous as soon
as its coordinates in a basis of `R` are continuous. -/
theorem of_basis {ι : Type*} [Finite ι] (b : Module.Basis ι k R) {σ : X → R ⊗[k] N}
    (h : ∀ i, Continuous fun x => TensorProduct.lid k N ((b.coord i).rTensor N (σ x))) :
    IsCoefficientwiseContinuous σ := by
  classical
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => b (e.symm i), _, fun i => h (e.symm i), fun x => ?_⟩
  rw [e.symm.sum_comp fun i => b i ⊗ₜ[k] TensorProduct.lid k N ((b.coord i).rTensor N (σ x))]
  simp only [← TensorProduct.equivFinsuppOfBasisLeft_apply]
  conv_lhs => rw [← (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply (σ x),
    TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
  exact Finsupp.sum_fintype _ _ fun _ => TensorProduct.tmul_zero _ _

end IsCoefficientwiseContinuous

end TauCeti
