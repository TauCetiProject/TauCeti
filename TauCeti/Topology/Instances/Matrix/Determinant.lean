/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix

/-!
# Determinants of decaying translation-invariant kernels decouple

Let `K` be a function on an additive commutative group `G`, with values in a topological ring,
that tends to `0` along `cofinite`. The matrix `K(b_i − c_j)` of a finite family of pairs
`(b_i, c_i)` does not change when all pairs are translated together. For two families, the second
one translated by `d`, it is a block matrix whose diagonal blocks do not depend on `d` and whose
off-diagonal blocks tend to `0` as `d` leaves every finite set. Hence its determinant tends to the
product of the determinants of the two families (`TauCeti.tendsto_det_sumElim_add_cofinite`). This
is why determinantal measures with a decaying kernel are mixing.
-/

public section

open Filter Topology

namespace TauCeti

/-- **Decoupling of determinants.** If `K` tends to `0` along `cofinite`, then the determinant of
the matrix `K(b_i − c_j)` of two families of pairs, the second one translated by `d`, tends to the
product of the determinants of the two families as `d` leaves every finite set. -/
theorem tendsto_det_sumElim_add_cofinite {G R ι κ : Type*} [AddCommGroup G] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {K : G → R} (hK : Tendsto K cofinite (𝓝 0)) (b c : ι → G) (b' c' : κ → G) :
    Tendsto (fun d : G => (Matrix.of fun i j : ι ⊕ κ =>
        K (Sum.elim b (fun k => d + b' k) i - Sum.elim c (fun k => d + c' k) j)).det) cofinite
      (𝓝 ((Matrix.of fun i j => K (b i - c j)).det *
        (Matrix.of fun i j => K (b' i - c' j)).det)) := by
  have hM : Tendsto (fun d : G => Matrix.of fun i j : ι ⊕ κ =>
        K (Sum.elim b (fun k => d + b' k) i - Sum.elim c (fun k => d + c' k) j)) cofinite
      (𝓝 (Matrix.fromBlocks (Matrix.of fun i j => K (b i - c j)) 0 0
        (Matrix.of fun i j => K (b' i - c' j)))) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, add_sub_add_left_eq_sub]
    · exact tendsto_const_nhds
    · have h : Function.Injective fun d : G => b i - (d + c' j) := fun d₁ d₂ h => by
        simpa using h
      exact hK.comp h.tendsto_cofinite
    · have h : Function.Injective fun d : G => d + b' i - c j := fun d₁ d₂ h => by
        simpa using h
      exact hK.comp h.tendsto_cofinite
    · exact tendsto_const_nhds
  rw [← Matrix.det_fromBlocks_zero₂₁ (Matrix.of fun i j => K (b i - c j)) 0
    (Matrix.of fun i j => K (b' i - c' j))]
  exact (continuous_id.matrix_det.tendsto _).comp hM

end TauCeti
