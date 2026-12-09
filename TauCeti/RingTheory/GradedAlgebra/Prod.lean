/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
# Coordinatewise products of graded algebras

The product of two internal decompositions has degree `i` piece `(𝒜 i).prod (ℬ i)`.
Its components are obtained by decomposing each coordinate. Multiplication and the unit
respect these pieces when the original decompositions are graded algebras.
-/

@[expose] public section

namespace DirectSum

variable {R ι A B : Type*} [Semiring R] [DecidableEq ι]
  [AddCommMonoid A] [AddCommMonoid B] [Module R A] [Module R B]
  (𝒜 : ι → Submodule R A) (ℬ : ι → Submodule R B)

/-- Include a first-coordinate summand in the product summand of the same degree. -/
def prodInl (i : ι) : 𝒜 i →ₗ[R] (𝒜 i).prod (ℬ i) :=
  ((LinearMap.inl R A B) ∘ₗ (𝒜 i).subtype).codRestrict ((𝒜 i).prod (ℬ i))
    (fun a ↦ ⟨a.property, Submodule.zero_mem _⟩)

/-- Include a second-coordinate summand in the product summand of the same degree. -/
def prodInr (i : ι) : ℬ i →ₗ[R] (𝒜 i).prod (ℬ i) :=
  ((LinearMap.inr R A B) ∘ₗ (ℬ i).subtype).codRestrict ((𝒜 i).prod (ℬ i))
    (fun b ↦ ⟨Submodule.zero_mem _, b.property⟩)

private theorem coe_lmap_prodInl (z : ⨁ i, 𝒜 i) :
    coeLinearMap (fun i ↦ (𝒜 i).prod (ℬ i)) (lmap (prodInl 𝒜 ℬ) z) =
      (coeLinearMap 𝒜 z, 0) := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]; rfl
  | of i a =>
    simp [prodInl, ← lof_eq_of]
    rfl
  | add x y hx hy => simp [hx, hy]

private theorem coe_lmap_prodInr (z : ⨁ i, ℬ i) :
    coeLinearMap (fun i ↦ (𝒜 i).prod (ℬ i)) (lmap (prodInr 𝒜 ℬ) z) =
      (0, coeLinearMap ℬ z) := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]; rfl
  | of i b =>
    simp [prodInr, ← lof_eq_of]
    rfl
  | add x y hx hy => simp [hx, hy]

variable [Decomposition 𝒜] [Decomposition ℬ]

/-- Decompose both coordinates into the corresponding product summands. -/
noncomputable def prodDecompose :
    A × B →ₗ[R] ⨁ i, (𝒜 i).prod (ℬ i) :=
  lmap (prodInl 𝒜 ℬ) ∘ₗ (decomposeLinearEquiv 𝒜).toLinearMap ∘ₗ LinearMap.fst R A B +
    lmap (prodInr 𝒜 ℬ) ∘ₗ (decomposeLinearEquiv ℬ).toLinearMap ∘ₗ LinearMap.snd R A B

/-- Recomposing the coordinatewise decomposition recovers the original pair. -/
theorem prodDecompose_left_inv :
    coeLinearMap (fun i ↦ (𝒜 i).prod (ℬ i)) ∘ₗ prodDecompose 𝒜 ℬ = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, prodDecompose, LinearMap.add_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearEquiv.coe_toLinearMap, map_add,
    coe_lmap_prodInl, coe_lmap_prodInr]
  change ((decompose 𝒜).symm (decompose 𝒜 x.1), 0) +
    (0, (decompose ℬ).symm (decompose ℬ x.2)) = x
  simp

/-- Decomposing a recomposed product of summands recovers those summands. -/
theorem prodDecompose_right_inv :
    prodDecompose 𝒜 ℬ ∘ₗ coeLinearMap (fun i ↦ (𝒜 i).prod (ℬ i)) = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro a
  simp only [LinearMap.comp_apply, lof_eq_of, coeLinearMap_of, prodDecompose,
    LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.id_apply]
  rw [decomposeLinearEquiv_apply_coe 𝒜 i ⟨a.val.fst, a.property.1⟩,
    decomposeLinearEquiv_apply_coe ℬ i ⟨a.val.snd, a.property.2⟩]
  simp only [lmap_lof, ← map_add]
  rw [lof_eq_of]
  apply congrArg (DirectSum.of (fun i ↦ (𝒜 i).prod (ℬ i)) i)
  apply Subtype.ext
  change (a.val.fst, 0) + (0, a.val.snd) = a.val
  exact Prod.ext (add_zero _) (zero_add _)

/-- Coordinatewise product pieces form an internal decomposition. -/
noncomputable instance instDecompositionProd :
    Decomposition (fun i ↦ (𝒜 i).prod (ℬ i)) := by
  exact Decomposition.ofLinearMap (fun i ↦ (𝒜 i).prod (ℬ i)) (prodDecompose 𝒜 ℬ)
    (prodDecompose_left_inv 𝒜 ℬ) (prodDecompose_right_inv 𝒜 ℬ)

end DirectSum

variable {R ι A B : Type*} [CommSemiring R] [AddMonoid ι] [DecidableEq ι]
  [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
  (𝒜 : ι → Submodule R A) (ℬ : ι → Submodule R B)
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- The product of two graded algebras has coordinatewise homogeneous pieces. -/
noncomputable instance GradedAlgebra.instProd :
    GradedAlgebra (fun i ↦ (𝒜 i).prod (ℬ i)) where
  toDecomposition := DirectSum.instDecompositionProd 𝒜 ℬ
  one_mem := ⟨SetLike.one_mem_graded 𝒜, SetLike.one_mem_graded ℬ⟩
  mul_mem _ _ _ _ ha hb := ⟨SetLike.mul_mem_graded ha.1 hb.1, SetLike.mul_mem_graded ha.2 hb.2⟩
