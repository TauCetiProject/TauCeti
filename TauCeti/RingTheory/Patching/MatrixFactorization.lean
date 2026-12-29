/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.Data
public import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Module
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.Topology.UniformSpace.Matrix

/-!
# Generating a piece of a patching datum by sections

* `TauCeti.PatchingData.surjective_compareLeft_of_denseRange`: for a patching datum
  with finite pieces over a square with topological overlap, the left comparison map
  is surjective if the right map has dense range and matrices near the identity can
  be multiplied on the left by a matrix from the right piece to give an invertible
  matrix from the left piece.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 2.7.4(a), p. 57 ([arXiv:1301.0792](https://arxiv.org/abs/1301.0792)).
-/

public section

open TensorProduct Filter Topology
open scoped Matrix.Module

universe u

namespace TauCeti.PatchingData

variable {R R₁ R₂ L : Type u} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing L]
  [Algebra R R₁] [Algebra R R₂] [Algebra R₁ L] [Algebra R₂ L]
  (D : PatchingData R R₁ R₂ L) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Two spanning families of the same size give transition matrices in both directions. -/
private theorem exists_transition_matrix (x : ι → D.left) (y : ι → D.right)
    (hx : Submodule.span R₁ (Set.range x) = ⊤) (hy : Submodule.span R₂ (Set.range y) = ⊤) :
    ∃ A B : Matrix ι ι L,
      (fun i ↦ D.transition (1 ⊗ₜ x i)) = A • (fun i ↦ (1 : L) ⊗ₜ[R₂] y i) ∧
      (fun i ↦ (1 : L) ⊗ₜ[R₂] y i) = B • (fun i ↦ D.transition (1 ⊗ₜ x i)) := by
  choose a ha using fun i ↦ exists_eq_sum_tmul_of_span_eq_top hy (D.transition (1 ⊗ₜ x i))
  choose b hb using fun i ↦ exists_eq_sum_tmul_of_span_eq_top hx (D.transition.symm (1 ⊗ₜ y i))
  refine ⟨Matrix.of a, Matrix.of b, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · simpa [smul_tmul'] using ha i
  · simpa [← map_smul, smul_tmul'] using congrArg D.transition (hb i)

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]

/-- If an invertible change of left generators agrees on the overlap with combinations
of right elements, the left comparison map is surjective. -/
private theorem surjective_compareLeft_of_span (x : ι → D.left) (y : ι → D.right)
    (hx : Submodule.span R₁ (Set.range x) = ⊤) (U : (Matrix ι ι R₁)ˣ) (V : Matrix ι ι R₂)
    (h : U.val.map (algebraMap R₁ L) • (fun i ↦ D.transition (1 ⊗ₜ x i)) =
      V.map (algebraMap R₂ L) • (fun i ↦ (1 : L) ⊗ₜ[R₂] y i)) :
    Function.Surjective D.compareLeft := by
  have hmem (i : ι) : (U.val • x) i ∈ LinearMap.range D.compareLeft := by
    have hs : ((U.val • x) i, (V • y) i) ∈ D.sections := by
      rw [mem_sections_iff]
      simpa [tmul_sum, tmul_smul, Algebra.smul_def, ← map_smul, smul_tmul']
        using congrFun h i
    exact ⟨1 ⊗ₜ[R] (⟨_, hs⟩ : D.sections), by simp⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← hx, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have he : U.inv • (U.val • x) = x := by rw [← mul_smul, U.inv_val, one_smul]
  rw [← he, Matrix.Module.smul_apply]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hmem j)

/-- For finite pieces and a topological overlap, sections generate the left piece if
`R₂ → L` has dense range and each matrix near the identity admits a left multiplier
over `R₂` making it the image of an invertible matrix over `R₁`. -/
theorem surjective_compareLeft_of_denseRange [TopologicalSpace L] [IsTopologicalRing L]
    [Module.Finite R₁ D.left] [Module.Finite R₂ D.right]
    (hd : DenseRange (algebraMap R₂ L))
    (hf : ∀ (n : Type) [Fintype n] [DecidableEq n], ∀ᶠ T : Matrix n n L in 𝓝 1,
      ∃ (U : (Matrix n n R₁)ˣ) (V : Matrix n n R₂),
        U.val.map (algebraMap R₁ L) = V.map (algebraMap R₂ L) * T) :
    Function.Surjective D.compareLeft := by
  obtain ⟨m, a, ha⟩ := Module.Finite.exists_fin (R := R₁) (M := D.left)
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := R₂) (M := D.right)
  let x : Fin m ⊕ Fin n → D.left := Sum.elim a 0
  let y : Fin m ⊕ Fin n → D.right := Sum.elim 0 b
  have hx : Submodule.span R₁ (Set.range x) = ⊤ := by
    apply top_unique
    rw [← ha]
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun i ↦ ⟨Sum.inl i, rfl⟩)
  have hy : Submodule.span R₂ (Set.range y) = ⊤ := by
    apply top_unique
    rw [← hb]
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun i ↦ ⟨Sum.inr i, rfl⟩)
  obtain ⟨A, B, hA, hB⟩ := D.exists_transition_matrix x y hx hy
  have hc : Continuous (fun C ↦ 1 + (C - A) * B) :=
    continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
  have ht : Tendsto (fun C ↦ 1 + (C - A) * B) (𝓝 A) (𝓝 1) := by
    simpa only [sub_self, zero_mul, add_zero] using hc.tendsto A
  obtain ⟨_, ⟨U, V, h⟩, C, rfl⟩ :=
    mem_closure_iff_nhds.mp (hd.matrix_map A) _ (ht.eventually (hf _))
  have hcorr (Z : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) L) :
      (1 + (Z - A) * B) • (fun i ↦ D.transition (1 ⊗ₜ x i)) =
        Z • (fun i ↦ (1 : L) ⊗ₜ[R₂] y i) := by
    rw [_root_.add_smul, one_smul, mul_smul, ← hB]
    rw [hA, add_comm]
    have he := _root_.add_smul (Z - A) A (fun i ↦ (1 : L) ⊗ₜ[R₂] y i)
    rw [sub_add_cancel] at he
    exact he.symm
  apply D.surjective_compareLeft_of_span x y hx U (V * C)
  rw [h, Matrix.map_mul, mul_smul, mul_smul]
  exact congrArg (V.map (algebraMap R₂ L) • ·) (hcorr (C.map (algebraMap R₂ L)))

end TauCeti.PatchingData
