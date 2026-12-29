/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearMap.Gram.CrossDiscriminant
public import TauCeti.RingTheory.IntegralOrder.ClassIndex.Bound

/-!
# Products of small norm from the cross-discriminant

Let `M, M' ⊆ D` be full lattices in a division `ℚ`-algebra `D`. The regular trace pairs them by
`(x, y) ↦ tr (x * y)`, the trace of left multiplication by `x * y` on the whole of `D`. Its
cross-discriminant `c(M, M')` on `ℤ`-bases `u` of `M` and `v` of `M'` is the square of the
determinant of the pairing matrix (`LinearMap.crossDiscr`), which does not depend on the bases.

This file proves that some nonzero `μ ∈ M` and `ν ∈ M'` have `N(μ * ν) ^ 2 ≤ c(M, M')`, where `N`
is the regular norm, the determinant of left multiplication
(`Submodule.exists_norm_mul_sq_le_crossDiscr`). The rank-one class-index bound, for the left
orders of `M` and `M'`, gives `μ` and `ν` with `N(μ) ^ 2 ≤ |disc(u)|` and `N(ν) ^ 2 ≤ |disc(v)|`
(`Submodule.exists_norm_sq_le_abs_regularDiscr`), and the cross-discriminant is the product
`c(M, M') = disc(u) * disc(v)` of the two regular discriminants.

For simple isogenous abelian varieties `A` and `B`, applied to the images of the homomorphism
groups `Hom(B, A)` and `Hom(A, B)` in the rational endomorphism algebra of `A`, this produces a
composite `B → A → B` whose regular norm is controlled by the cross-discriminant
`c(Hom(B, A), Hom(A, B))` alone, independently of the discriminant of `End A`. Masser and Wüstholz
convert this into a bound for the degree of an isogeny `B → A`.

## References

* D. W. Masser and G. Wüstholz, *Factorization estimates for abelian varieties*, Publ. Math.
  IHÉS 81 (1995), §4, Lemma 4.2 and its proof.
-/

public section

open Module

namespace Submodule

variable {D : Type*} [DivisionRing D] [Algebra ℚ D] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The cross-discriminant of the regular trace pairing on a basis `u` of a full lattice and a
basis `v` of any lattice is the product of their regular discriminants. -/
private theorem crossDiscr_eq_regularDiscr_mul {M M' : Submodule ℤ D} [M.IsFullLattice ℚ]
    (u : Basis ι ℤ M) (v : Basis ι ℤ M') :
    (Algebra.regularTraceForm ℚ D).crossDiscr (fun i ↦ (u i : D)) (fun i ↦ (v i : D)) =
      Algebra.regularDiscr ℚ (fun i ↦ (u i : D)) * Algebra.regularDiscr ℚ fun i ↦ (v i : D) := by
  let cu := u.extendOfIsFullLattice ℚ
  have hu : (fun i ↦ (u i : D)) = ⇑cu :=
    funext fun i => (Basis.extendOfIsFullLattice_apply ℚ u i).symm
  rw [LinearMap.crossDiscr_eq_det_toMatrix_sq_mul _ cu cu, hu, Basis.toMatrix_self,
    Matrix.det_one, LinearMap.BilinForm.crossDiscr_self, ← Algebra.regularDiscr_eq_gramDet,
    Algebra.regularDiscr_eq_det_toMatrix_sq_mul cu (fun i ↦ (v i : D))]
  ring

/-- **A product of small norm from the cross-discriminant.** Let `M, M' ⊆ D` be full lattices in a
division `ℚ`-algebra, with `ℤ`-bases `u` and `v`. Then some nonzero `μ ∈ M` and `ν ∈ M'` satisfy
`N(μ * ν) ^ 2 ≤ c(M, M')`, where `N` is the regular norm and `c(M, M')` is the cross-discriminant
of the regular trace pairing `(x, y) ↦ tr (x * y)` on the bases `u` and `v`. -/
theorem exists_norm_mul_sq_le_crossDiscr {M M' : Submodule ℤ D} [M.IsFullLattice ℚ]
    [M'.IsFullLattice ℚ] (u : Basis ι ℤ M) (v : Basis ι ℤ M') :
    ∃ μ ∈ M, ∃ ν ∈ M', μ ≠ 0 ∧ ν ≠ 0 ∧
      Algebra.norm ℚ (μ * ν) ^ 2 ≤
        (Algebra.regularTraceForm ℚ D).crossDiscr (fun i ↦ (u i : D)) (fun i ↦ (v i : D)) := by
  obtain ⟨μ, hμ, hμ0, hleμ⟩ := exists_norm_sq_le_abs_regularDiscr u
  obtain ⟨ν, hν, hν0, hleν⟩ := exists_norm_sq_le_abs_regularDiscr v
  refine ⟨μ, hμ, ν, hν, hμ0, hν0, ?_⟩
  have hC := crossDiscr_eq_regularDiscr_mul u v
  have hC0 : 0 ≤ (Algebra.regularTraceForm ℚ D).crossDiscr (fun i ↦ (u i : D))
      (fun i ↦ (v i : D)) := by
    rw [LinearMap.crossDiscr_def]
    exact sq_nonneg _
  rw [map_mul, mul_pow, ← abs_of_nonneg hC0, hC, abs_mul]
  exact mul_le_mul hleμ hleν (sq_nonneg _) (abs_nonneg _)

end Submodule
