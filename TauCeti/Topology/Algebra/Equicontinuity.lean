/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.UniformConvergence
public import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# Equicontinuous families and the algebraic operations

This file records consequences of equicontinuity at `0` for families of maps that send `0` to
`0`, such as linear maps between topological modules or additive group homomorphisms. For
continuous maps, uniform convergence to zero near `0` along the cofinite filter gives the same
conclusion, without a uniform structure (`Filter.Tendsto.eventually_forall_apply_mem`).

It also shows that uniform equicontinuity on a set is preserved by the pointwise operations of a
uniform group: pointwise products (`UniformEquicontinuousOn.mul`) and finite products
(`TauCeti.uniformEquicontinuousOn_finsetProd`), their additive versions, and multiplication by a
constant scalar (`UniformEquicontinuousOn.const_smul`). A family is uniformly equicontinuous on `S`
exactly when the map `S → (ι →ᵤ G)` it defines is uniformly continuous
(`uniformEquicontinuousOn_iff_uniformContinuousOn`), and the operations of the uniform group
`ι →ᵤ G` are uniformly continuous.

The iterates of a left translation of a left-uniform group are uniformly equicontinuous
(`TauCeti.uniformEquicontinuous_iterate_mul_left`).
-/

public section

open Filter Function Topology

variable {ι F M N : Type*} [TopologicalSpace M] [Zero M] [UniformSpace N] [Zero N]
  [FunLike F M N] [ZeroHomClass F M N]

/-- A family of zero-preserving maps that is equicontinuous at `0` sends some common
neighbourhood of zero into any given neighbourhood of zero. -/
theorem EquicontinuousAt.eventually_forall_apply_mem {φ : ι → F}
    (hφ : EquicontinuousAt (fun i ↦ ⇑(φ i)) 0) {W : Set N} (hW : W ∈ 𝓝 0) :
    ∀ᶠ m in 𝓝 (0 : M), ∀ i, φ i m ∈ W := by
  -- The entourage of pairs whose second entry lies in `W` whenever the first one is `0`.
  filter_upwards [hφ _ (mem_nhds_uniformity_iff_right.mp hW)] with m hm i
  exact hm i (map_zero (φ i))

/-- Let the zero-preserving continuous maps `φ i` tend to zero uniformly near zero, in the sense
that `φ i m → 0` as `i → ∞` along the cofinite filter and `m → 0`. Then they send some common
neighbourhood of zero into any given neighbourhood of zero. -/
theorem Filter.Tendsto.eventually_forall_apply_mem {ι F M N : Type*} [TopologicalSpace M] [Zero M]
    [TopologicalSpace N] [Zero N] [FunLike F M N] [ZeroHomClass F M N] [ContinuousMapClass F M N]
    {φ : ι → F} (hφ : Tendsto (fun p : ι × M ↦ φ p.1 p.2) (cofinite ×ˢ 𝓝 0) (𝓝 0)) {W : Set N}
    (hW : W ∈ 𝓝 0) : ∀ᶠ m in 𝓝 (0 : M), ∀ i, φ i m ∈ W := by
  obtain ⟨A, hA, V, hV, h⟩ := mem_prod_iff.mp (hφ hW)
  -- The `φ i` with `i ∉ A` are finitely many continuous maps.
  have hfin : ∀ᶠ m in 𝓝 (0 : M), ∀ i ∈ Aᶜ, φ i m ∈ W :=
    (mem_cofinite.mp hA).eventually_all.mpr fun i _ ↦
      (map_continuous (φ i)).tendsto' 0 0 (map_zero _) hW
  filter_upwards [hV, hfin] with m hm hm' i
  by_cases hi : i ∈ A
  · exact h (a := (i, m)) ⟨hi, hm⟩
  · exact hm' i hi

section UniformGroup

variable {ι κ β G : Type*} [UniformSpace β] [UniformSpace G] {S : Set β}

/-- The pointwise product of two families of maps into a uniform group that are uniformly
equicontinuous on a set is uniformly equicontinuous on that set. -/
@[to_additive /-- The pointwise sum of two families of maps into a uniform additive group that are
uniformly equicontinuous on a set is uniformly equicontinuous on that set. -/]
theorem UniformEquicontinuousOn.mul [Group G] [IsUniformGroup G] {F₁ F₂ : ι → β → G}
    (h₁ : UniformEquicontinuousOn F₁ S) (h₂ : UniformEquicontinuousOn F₂ S) :
    UniformEquicontinuousOn (fun i x ↦ F₁ i x * F₂ i x) S := by
  rw [uniformEquicontinuousOn_iff_uniformContinuousOn, uniformContinuousOn_iff_restrict] at h₁ h₂ ⊢
  exact h₁.mul h₂

/-- Multiplying a family of maps uniformly equicontinuous on a set by a constant scalar keeps it
uniformly equicontinuous on that set. -/
theorem UniformEquicontinuousOn.const_smul {M : Type*} [SMul M G] [UniformContinuousConstSMul M G]
    (c : M) {F : ι → β → G} (h : UniformEquicontinuousOn F S) :
    UniformEquicontinuousOn (fun i x ↦ c • F i x) S := by
  rw [uniformEquicontinuousOn_iff_uniformContinuousOn, uniformContinuousOn_iff_restrict] at h ⊢
  exact h.const_smul c

namespace TauCeti

/-- A finite product of families of maps into a commutative uniform group, each uniformly
equicontinuous on a set, is uniformly equicontinuous on that set. -/
@[to_additive /-- A finite sum of families of maps into a commutative uniform additive group, each
uniformly equicontinuous on a set, is uniformly equicontinuous on that set. -/]
theorem uniformEquicontinuousOn_finsetProd [CommGroup G] [IsUniformGroup G] {F : κ → ι → β → G}
    (s : Finset κ) (h : ∀ k ∈ s, UniformEquicontinuousOn (F k) S) :
    UniformEquicontinuousOn (fun i x ↦ ∏ k ∈ s, F k i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact uniformEquicontinuousOn_iff_uniformContinuousOn.2
      uniformContinuous_const.uniformContinuousOn
  | insert k s hk ih =>
    simp only [Finset.prod_insert hk]
    exact (h k (s.mem_insert_self k)).mul (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The iterates of a left translation of a group with its left uniform structure are uniformly
equicontinuous. -/
@[to_additive /-- The iterates of a left translation of an additive group with its left uniform
structure are uniformly equicontinuous. -/]
theorem uniformEquicontinuous_iterate_mul_left [Group G] [IsLeftUniformGroup G] (g : G) :
    UniformEquicontinuous fun n : ℕ ↦ (g * ·)^[n] := by
  intro U hU
  rw [IsLeftUniformGroup.uniformity_eq (G := G)] at hU ⊢
  obtain ⟨V, hV, hVU⟩ := hU
  refine ⟨V, hV, fun x hx n ↦ hVU ?_⟩
  simpa [mul_assoc] using hx

end TauCeti

end UniformGroup
