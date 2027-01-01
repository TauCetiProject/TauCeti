/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.Data
public import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.Module.Submodule
import TauCeti.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.Topology.UniformSpace.Matrix

/-!
# Generating a piece of a patching datum by sections

* `TauCeti.PatchingData.surjective_compareLeft_of_denseRange`: for a patching datum
  with finite overlap module over a topological ring, the left comparison map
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

/-- For families that span after scalar extension, the correction matrix takes the
transported left family to the prescribed combinations of the right family. -/
private theorem exists_transition_matrix (x : ι → D.left) (y : ι → D.right)
    (hx : (Submodule.span R₁ (Set.range x)).baseChange L = ⊤)
    (hy : (Submodule.span R₂ (Set.range y)).baseChange L = ⊤) :
    ∃ A B : Matrix ι ι L, ∀ Z : Matrix ι ι L,
      (1 + (Z - A) * B) • (fun i ↦ D.transition (1 ⊗ₜ x i)) =
        Z • (fun i ↦ (1 : L) ⊗ₜ[R₂] y i) := by
  rw [Submodule.baseChange_span, ← Set.range_comp, Submodule.eq_top_iff'] at hx hy
  choose a ha using fun i ↦ (Submodule.mem_span_range_iff_exists_fun L).mp
    (hy (D.transition (1 ⊗ₜ x i)))
  choose b hb using fun i ↦ (Submodule.mem_span_range_iff_exists_fun L).mp
    (hx (D.transition.symm (1 ⊗ₜ y i)))
  have hA : (fun i ↦ D.transition (1 ⊗ₜ x i)) =
      Matrix.of a • (fun i ↦ (1 : L) ⊗ₜ[R₂] y i) := by
    funext i
    simpa using (ha i).symm
  have hB : (fun i ↦ (1 : L) ⊗ₜ[R₂] y i) =
      Matrix.of b • (fun i ↦ D.transition (1 ⊗ₜ x i)) := by
    funext i
    simpa using congrArg D.transition (hb i).symm
  refine ⟨Matrix.of a, Matrix.of b, fun Z ↦ ?_⟩
  rw [_root_.add_smul, one_smul, mul_smul, ← hB]
  rw [hA, ← _root_.add_smul, add_comm, sub_add_cancel]

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]

/-- If an invertible change of a left family agrees on the overlap with combinations
of right elements, every member of that family belongs to the left comparison range. -/
private theorem mem_range_compareLeft (x : ι → D.left) (y : ι → D.right)
    (U : (Matrix ι ι R₁)ˣ) (V : Matrix ι ι R₂)
    (h : U.val.map (algebraMap R₁ L) • (fun i ↦ D.transition (1 ⊗ₜ x i)) =
      V.map (algebraMap R₂ L) • (fun i ↦ (1 : L) ⊗ₜ[R₂] y i)) (i : ι) :
    x i ∈ LinearMap.range D.compareLeft := by
  refine Matrix.mem_of_forall_sum_smul_mem (Matrix.isUnits_det_units U) (y := x) ?_ i
  intro j
  have hs : ((U.val • x) j, (V • y) j) ∈ D.sections := by
    rw [mem_sections_iff]
    simpa [tmul_sum, tmul_smul, Algebra.smul_def, ← map_smul, smul_tmul']
      using congrFun h j
  exact ⟨1 ⊗ₜ[R] (⟨_, hs⟩ : D.sections), by simp⟩

/-- If the overlap module is finite over the topological ring `L`, sections generate
the left piece whenever `R₂ → L` has dense range and each matrix near the identity
admits a left multiplier over `R₂` making it the image of an invertible matrix over `R₁`. -/
theorem surjective_compareLeft_of_denseRange [TopologicalSpace L] [IsTopologicalRing L]
    [Module.Finite L (L ⊗[R₂] D.right)]
    (hd : DenseRange (algebraMap R₂ L))
    (hf : ∀ (n : Type) [Fintype n] [DecidableEq n], ∀ᶠ T : Matrix n n L in 𝓝 1,
      ∃ (U : (Matrix n n R₁)ˣ) (V : Matrix n n R₂),
        U.val.map (algebraMap R₁ L) = V.map (algebraMap R₂ L) * T) :
    Function.Surjective D.compareLeft := by
  intro z
  obtain ⟨P, hP, hp⟩ := Submodule.exists_fg_baseChange_eq_top_iff.mpr
    (Module.Finite.equiv D.transition.symm)
  obtain ⟨Q, hQ, hq⟩ := Submodule.exists_fg_baseChange_eq_top_iff.mpr
    (inferInstance : Module.Finite L (L ⊗[R₂] D.right))
  obtain ⟨m, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hP
  obtain ⟨n, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hQ
  let x : Fin m ⊕ Fin n ⊕ Unit → D.left := Sum.elim a (Sum.elim 0 fun _ ↦ z)
  let y : Fin m ⊕ Fin n ⊕ Unit → D.right := Sum.elim 0 (Sum.elim b 0)
  have hx : (Submodule.span R₁ (Set.range x)).baseChange L = ⊤ := by
    simp only [x, Set.Sum.elim_range, Submodule.span_union, ha, Submodule.baseChange_sup, hp,
      top_sup_eq]
  have hy : (Submodule.span R₂ (Set.range y)).baseChange L = ⊤ := by
    simp only [y, Set.Sum.elim_range, Submodule.span_union, hb, Submodule.baseChange_sup, hq,
      top_sup_eq, sup_top_eq]
  obtain ⟨A, B, hcorr⟩ := D.exists_transition_matrix x y hx hy
  have hc : Continuous (fun C ↦ 1 + (C - A) * B) :=
    continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
  have ht : Tendsto (fun C ↦ 1 + (C - A) * B) (𝓝 A) (𝓝 1) := by
    simpa only [sub_self, zero_mul, add_zero] using hc.tendsto A
  obtain ⟨C, U, V, h⟩ := hd.matrix_map.mem_nhds (ht.eventually (hf _))
  refine D.mem_range_compareLeft x y U (V * C) ?_ (.inr (.inr ()))
  rw [h, Matrix.map_mul, mul_smul, mul_smul]
  exact congrArg (V.map (algebraMap R₂ L) • ·) (hcorr (C.map (algebraMap R₂ L)))

end TauCeti.PatchingData
