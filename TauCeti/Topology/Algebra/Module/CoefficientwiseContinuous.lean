/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Topology.Continuous

/-!
# Coefficientwise continuous maps to a tensor product

Let `R` and `N` be modules over a commutative semiring `k`, and let `N` carry a topology. A map
`σ : X → R ⊗[k] N` from a topological space is *coefficientwise continuous*
(`TauCeti.IsCoefficientwiseContinuous`) if it is a finite sum `x ↦ ∑ i, r i ⊗ τ i x` with
coefficients `r i` in `R` and continuous maps `τ i : X → N`. This is a notion of continuity for
families of maps `X → N` with coefficients in `R`, and it involves no topology on `R` or on
`R ⊗[k] N`.

## Main results

* `TauCeti.IsCoefficientwiseContinuous.add`, `TauCeti.IsCoefficientwiseContinuous.sum`,
  `TauCeti.IsCoefficientwiseContinuous.comp`: finite sums of coefficientwise continuous maps and
  their composites with continuous maps `Y → X` are coefficientwise continuous.
* `TauCeti.IsCoefficientwiseContinuous.map`: so are their composites with `f ⊗ g`, for a linear map
  `f : R → R'` and a continuous linear map `g : N → N'`.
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

/-- The zero map is coefficientwise continuous. -/
theorem zero : IsCoefficientwiseContinuous fun _ : X => (0 : R ⊗[k] N) :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun _ => by simp⟩

/-- The sum of two coefficientwise continuous maps is coefficientwise continuous. -/
theorem add {σ σ' : X → R ⊗[k] N} (hσ : IsCoefficientwiseContinuous σ)
    (hσ' : IsCoefficientwiseContinuous σ') :
    IsCoefficientwiseContinuous fun x => σ x + σ' x := by
  obtain ⟨n, r, τ, hτ, h⟩ := hσ
  obtain ⟨n', r', τ', hτ', h'⟩ := hσ'
  refine ⟨n + n', Fin.append r r', Fin.append τ τ', fun i => ?_, fun x => ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using hτ i
    | right i => simpa using hτ' i
  · simp [h, h', Fin.sum_univ_add]

/-- A finite sum of coefficientwise continuous maps is coefficientwise continuous. -/
theorem sum {ι : Type*} (s : Finset ι) {σ : ι → X → R ⊗[k] N}
    (h : ∀ i ∈ s, IsCoefficientwiseContinuous (σ i)) :
    IsCoefficientwiseContinuous fun x => ∑ i ∈ s, σ i x := by
  simpa only [← Finset.sum_apply] using
    Finset.sum_induction σ IsCoefficientwiseContinuous (fun _ _ hσ hσ' => hσ.add hσ') zero h

/-- The composite of a coefficientwise continuous map with a continuous map `φ : Y → X` is
coefficientwise continuous. -/
theorem comp {Y : Type*} [TopologicalSpace Y] {σ : X → R ⊗[k] N}
    (hσ : IsCoefficientwiseContinuous σ) {φ : Y → X} (hφ : Continuous φ) :
    IsCoefficientwiseContinuous fun y => σ (φ y) := by
  obtain ⟨n, r, τ, hτ, h⟩ := hσ
  exact ⟨n, r, fun i => τ i ∘ φ, fun i => (hτ i).comp hφ, fun y => h (φ y)⟩

/-- The composite of a coefficientwise continuous map with `f ⊗ g`, for a linear map `f` of
coefficients and a continuous linear map `g`, is coefficientwise continuous. -/
theorem map {R' N' : Type*} [AddCommMonoid R'] [Module k R'] [AddCommMonoid N'] [Module k N']
    [TopologicalSpace N'] {σ : X → R ⊗[k] N} (hσ : IsCoefficientwiseContinuous σ)
    (f : R →ₗ[k] R') {g : N →ₗ[k] N'} (hg : Continuous g) :
    IsCoefficientwiseContinuous fun x => TensorProduct.map f g (σ x) := by
  obtain ⟨n, r, τ, hτ, h⟩ := hσ
  exact ⟨n, f ∘ r, fun i => g ∘ τ i, fun i => hg.comp (hτ i), fun x => by simp [h]⟩

/-- If `R` is finite and free over `k`, a map to `R ⊗[k] N` is coefficientwise continuous as soon
as its coordinates in a basis of `R` are continuous. -/
theorem of_basis {ι : Type*} [Finite ι] (b : Module.Basis ι k R) {σ : X → R ⊗[k] N}
    (h : ∀ i, Continuous fun x => TensorProduct.lid k N ((b.coord i).rTensor N (σ x))) :
    IsCoefficientwiseContinuous σ := by
  classical
  have := Fintype.ofFinite ι
  have hσ : σ = fun x =>
      ∑ i, b i ⊗ₜ[k] TensorProduct.lid k N ((b.coord i).rTensor N (σ x)) := by
    funext x
    simp only [← TensorProduct.equivFinsuppOfBasisLeft_apply]
    conv_lhs => rw [← (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply (σ x),
      TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
    exact Finsupp.sum_fintype _ _ fun _ => TensorProduct.tmul_zero _ _
  rw [hσ]
  exact sum _ fun i _ => tmul (b i) (h i)

end IsCoefficientwiseContinuous

end TauCeti
