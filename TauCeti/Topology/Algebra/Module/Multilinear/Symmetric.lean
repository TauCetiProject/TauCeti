/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Data.Fin.Tuple.Reflection
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Multilinear.Polarization

/-!
# Symmetric continuous multilinear maps

A continuous multilinear map `f : M [×ι]→L[R] N` is *symmetric* when it is invariant under every
permutation of its arguments, `f (v ∘ σ) = f v`. The symmetric maps form a submodule
`ContinuousMultilinearMap.symmetric R M N ι`. Iterated derivatives of `C^k` maps over `ℝ` or `ℂ`
are symmetric, and the symmetric `m`-linear forms on a tangent space are the symmetric cotangent
tensors of degree `m`, in which the top-order jets of functions vanishing to order `m` at a point
take their values. A bilinear map is symmetric as soon as exchanging its two arguments preserves it
(`ContinuousMultilinearMap.mem_symmetric_fin_two`).

By polarization, over a field of characteristic zero a symmetric map is determined by its values
on the diagonal (`ContinuousMultilinearMap.eq_of_mem_symmetric_of_apply_const_eq`).
-/

public section

namespace ContinuousMultilinearMap

variable (R : Type*) [CommSemiring R] (M N : Type*) [AddCommMonoid M] [Module R M]
  [TopologicalSpace M] [AddCommMonoid N] [Module R N] [TopologicalSpace N] [ContinuousAdd N]
  [ContinuousConstSMul R N] (ι : Type*)

/-- The submodule of symmetric continuous multilinear maps `M [×ι]→L[R] N`, those invariant
under every permutation of their arguments. -/
def symmetric : Submodule R (ContinuousMultilinearMap R (fun _ : ι ↦ M) N) where
  carrier := {f | ∀ (v : ι → M) (σ : Equiv.Perm ι), f (v ∘ σ) = f v}
  add_mem' hf hg v σ := by simp [hf v σ, hg v σ]
  zero_mem' _ _ := rfl
  smul_mem' c f hf v σ := by simp [hf v σ]

variable {R M N ι}

theorem mem_symmetric {f : ContinuousMultilinearMap R (fun _ : ι ↦ M) N} :
    f ∈ symmetric R M N ι ↔ ∀ (v : ι → M) (σ : Equiv.Perm ι), f (v ∘ σ) = f v :=
  Iff.rfl

/-- A continuous bilinear map is symmetric if and only if exchanging its two arguments preserves
its values. -/
theorem mem_symmetric_fin_two {f : ContinuousMultilinearMap R (fun _ : Fin 2 ↦ M) N} :
    f ∈ symmetric R M N (Fin 2) ↔ ∀ x y, f ![x, y] = f ![y, x] := by
  have hswap (x y : M) : ![x, y] ∘ Equiv.swap 0 1 = ![y, x] := by
    ext i
    fin_cases i <;> simp
  refine ⟨fun hf x y ↦ by rw [← mem_symmetric.1 hf ![x, y] (Equiv.swap 0 1), hswap],
    fun h ↦ mem_symmetric.2 fun v σ ↦ ?_⟩
  obtain rfl | rfl := σ.eq_one_or_swap_fin_two
  · rw [Equiv.Perm.coe_one, Function.comp_id]
  · obtain ⟨x, y, rfl⟩ : ∃ x y, v = ![x, y] := ⟨v 0, v 1, (FinVec.etaExpand_eq v).symm⟩
    rw [hswap, h]

/-- A symmetric map takes the same value on a tuple and on any permutation of it. -/
@[simp]
theorem symmetric_apply_comp_perm (f : symmetric R M N ι) (v : ι → M) (σ : Equiv.Perm ι) :
    (f : ContinuousMultilinearMap R (fun _ : ι ↦ M) N) (v ∘ σ) =
      (f : ContinuousMultilinearMap R (fun _ : ι ↦ M) N) v :=
  f.property v σ

end ContinuousMultilinearMap

namespace ContinuousMultilinearMap

variable {R M N ι : Type*} [CommRing R] [TopologicalSpace R] [ContinuousMul R] [Fintype ι]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M] [AddCommMonoid N] [Module R N]
  [TopologicalSpace N] [ContinuousAdd N] [ContinuousSMul R N]

/-- The tensor `ξ ⊗ ⋯ ⊗ ξ ⊗ z`, the multilinear map `v ↦ (∏ i, ξ (v i)) • z`, is symmetric. -/
theorem mkPiRing_compContinuousLinearMap_const_mem_symmetric (ξ : M →L[R] R) (z : N) :
    (ContinuousMultilinearMap.mkPiRing R ι z).compContinuousLinearMap (fun _ ↦ ξ) ∈
      symmetric R M N ι :=
  mem_symmetric.2 fun v σ ↦ by
    simp only [compContinuousLinearMap_apply, mkPiRing_apply, Function.comp_apply]
    exact congrArg (· • z) (Equiv.prod_comp σ fun i ↦ ξ (v i))

end ContinuousMultilinearMap

namespace ContinuousMultilinearMap

variable {𝕜 F G ι : Type*} [Field 𝕜] [CharZero 𝕜] [Finite ι]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousConstSMul 𝕜 G]

/-- **Polarization**: over a field of characteristic zero, two symmetric maps with the same values
on the diagonal are equal. -/
theorem eq_of_mem_symmetric_of_apply_const_eq
    {A A' : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G} (hA : A ∈ symmetric 𝕜 F G ι)
    (hA' : A' ∈ symmetric 𝕜 F G ι) (h : ∀ x : F, A (fun _ ↦ x) = A' fun _ ↦ x) : A = A' := by
  have : HasUniqueDiv G := .of_isTorsionFree 𝕜 G
  have h0 := MultilinearMap.eq_zero_of_apply_const_eq_zero
    (f := A.toMultilinearMap - A'.toMultilinearMap)
    (fun v σ ↦ congrArg₂ (· - ·) (mem_symmetric.1 hA v σ) (mem_symmetric.1 hA' v σ))
    fun x ↦ sub_eq_zero.2 (h x)
  exact toMultilinearMap_injective (sub_eq_zero.1 h0)

end ContinuousMultilinearMap
