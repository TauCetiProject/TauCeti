/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# Continuity of corner matrices

Over a topological ring, the invertible left corner matrix `TauCeti.leftCornerGL a y`, which is
`L(a, y) = [[a, y], [0, 1]]`, depends continuously on the block `a` and the column `y`
(`Continuous.leftCornerGL`). The blocks are recovered continuously from the matrix, and the
corner matrices are the invertible matrices whose last row is the last standard row, so over a
Hausdorff ring `(a, y) ↦ L(a, y)` is a closed embedding
(`TauCeti.isClosedEmbedding_uncurry_leftCornerGL`). In particular a compact set of corner matrices
has compactly many blocks. When the square matrices have open units, every invertible matrix whose
last row is close to that of `g₀` has the form `L(a, y) g₀ k` with `k` close to `1`
(`TauCeti.eventually_exists_eq_leftCornerGL_mul`).
-/

public section

open Matrix
open scoped Topology

variable {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ}

/-- The left corner matrix `L(a, y) = [[a, y], [0, 1]]` depends continuously on `a` and `y`. -/
@[fun_prop]
theorem Continuous.leftCornerGL {X : Type*} [TopologicalSpace X] {f : X → GL (Fin n) R}
    {g : X → Fin n → R} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ TauCeti.leftCornerGL (f x) (g x) := by
  have h {f : X → GL (Fin n) R} {g : X → Fin n → R} (hf : Continuous f) (hg : Continuous g) :
      Continuous fun p ↦
        (TauCeti.leftCornerGL (f p) (g p) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
    have hf' := Units.continuous_val.comp hf
    refine continuous_matrix fun i j ↦ ?_
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [TauCeti.coe_leftCornerGL_last_last, TauCeti.coe_leftCornerGL_last_castSucc,
        TauCeti.coe_leftCornerGL_castSucc_last, TauCeti.coe_leftCornerGL_castSucc_castSucc]
    · fun_prop
    · fun_prop
    · fun_prop
    · exact hf'.matrix_elem _ _
  refine Units.continuous_iff.2 ⟨h hf hg, ?_⟩
  simp only [TauCeti.leftCornerGL_inv]
  exact h hf.inv ((Units.continuous_val.comp hf.inv).matrix_mulVec hg).neg

namespace TauCeti

/-- The left corner matrices `L(a, y) = [[a, y], [0, 1]]` form a closed subset of `GL (n + 1) R`
homeomorphic to `GL n R × Rⁿ`. -/
theorem isClosedEmbedding_uncurry_leftCornerGL [T1Space R] :
    Topology.IsClosedEmbedding
      (Function.uncurry (leftCornerGL : GL (Fin n) R → (Fin n → R) → GL (Fin (n + 1)) R)) := by
  have hL : Continuous
      (Function.uncurry (leftCornerGL : GL (Fin n) R → (Fin n → R) → GL (Fin (n + 1)) R)) :=
    continuous_fst.leftCornerGL continuous_snd
  refine ⟨?_, ?_⟩
  · -- The entries of `L(a, y)` and of its inverse contain those of `a`, `a⁻¹` and `y`.
    let r (g : GL (Fin (n + 1)) R) :
        (Matrix (Fin n) (Fin n) R × (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ) × (Fin n → R) :=
      ((g.val.submatrix Fin.castSucc Fin.castSucc,
        .op (g⁻¹.val.submatrix Fin.castSucc Fin.castSucc)), fun i ↦ g.val i.castSucc (Fin.last n))
    have hr : Continuous r := by
      have h1 : Continuous fun g : GL (Fin (n + 1)) R ↦ g.val := Units.continuous_val
      have h2 : Continuous fun g : GL (Fin (n + 1)) R ↦ g⁻¹.val := Units.continuous_coe_inv
      exact ((h1.matrix_submatrix _ _).prodMk
        (MulOpposite.continuous_op.comp (h2.matrix_submatrix _ _))).prodMk
          (continuous_pi fun i ↦ h1.matrix_elem _ _)
    refine .of_comp hL hr ?_
    convert Units.isEmbedding_embedProduct.prodMap (Topology.IsEmbedding.id (X := Fin n → R))
      using 1
    ext p : 1
    refine Prod.ext (Prod.ext ?_ (congrArg MulOpposite.op ?_)) ?_ <;> ext <;>
      simp [r, Function.uncurry_def]
  · have h : Set.range (Function.uncurry
        (leftCornerGL : GL (Fin n) R → (Fin n → R) → GL (Fin (n + 1)) R)) =
        ⋂ j, (fun g ↦ g.val (Fin.last n) j) ⁻¹'
          {(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j} := by
      ext g
      simp only [mem_range_uncurry_leftCornerGL_iff, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff]
    rw [h]
    exact isClosed_iInter fun j ↦
      isClosed_singleton.preimage (Units.continuous_val.matrix_elem _ _)

/-- **Matrices with nearby last row.** Let the square matrices over `R` have open units, and let `K`
be a neighbourhood of `1`. If the last row of `g` is close to that of `g₀`, then `g = L(a, y) g₀ k`
for a left corner matrix `L(a, y)` and some `k ∈ K`. -/
theorem eventually_exists_eq_leftCornerGL_mul
    [IsOpenUnits (Matrix (Fin (n + 1)) (Fin (n + 1)) R)] (g₀ : GL (Fin (n + 1)) R)
    {K : Set (GL (Fin (n + 1)) R)} (hK : K ∈ 𝓝 1) :
    ∀ᶠ ξ in 𝓝 (g₀.val.row (Fin.last n)), ∀ g : GL (Fin (n + 1)) R, g.val.row (Fin.last n) = ξ →
      ∃ a y, ∃ k ∈ K, g = leftCornerGL a y * g₀ * k := by
  have hg₀ : (g₀ * ·) '' K ∈ 𝓝 g₀ := by
    simpa using (isOpenMap_mul_left g₀).image_mem_nhds hK
  filter_upwards [(GeneralLinearGroup.isOpenMap_row (Fin.last n)).image_mem_nhds hg₀]
  rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩ g hg
  obtain ⟨⟨a, y⟩, h⟩ := mul_inv_mem_range_uncurry_leftCornerGL_iff.2 (congrFun hg.symm)
  exact ⟨a, y, k, hk, by rw [mul_assoc]; exact eq_mul_of_mul_inv_eq h.symm⟩

end TauCeti
