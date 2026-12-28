/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.LinearAlgebra.BilinearMap.Gram.Determinant
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.LinearAlgebra.BilinearMap.Gram.Nondegenerate
import TauCeti.LinearAlgebra.Multilinear.SectionalPolarization

/-!
# Density of the nondegenerate planes of a bilinear form

Let `B` be a bilinear form on a real vector space. The pairs `(u, v)` with nonzero Gram determinant
`B(u, u) B(v, v) - B(u, v) B(v, u)` are the bases of the planes on which `B` is nondegenerate
(`LinearMap.BilinForm.gramDet_pair_ne_zero_iff`). On a line through any pair and one of these pairs
the Gram determinant is a nonzero polynomial, so it vanishes at finitely many points only. Hence,
as soon as there is a pair of nonzero Gram determinant, an identity which is continuous along lines
and holds on these pairs holds on all pairs. For a semi-Riemannian metric this is why the sectional
curvatures of the nondegenerate planes determine the curvature tensor.

A nondegenerate form has such a pair unless all pairs of vectors are linearly dependent
(`LinearMap.BilinForm.exists_gramDet_pair_ne_zero`).

## Main results

* `LinearMap.BilinForm.eq_zero_of_forall_gramDet_pair_ne_zero`: a function which vanishes on
  the pairs of nonzero Gram determinant vanishes on all pairs.
* `LinearMap.eq_of_apply_self_eq_of_gramDet_pair_ne_zero`: two curvature-type tensors `T₁`, `T₂`
  with `T₁(u, v, v, u) = T₂(u, v, v, u)` on the pairs of nonzero Gram determinant of a
  left-separating form are equal.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 3 (sectional curvature of nondegenerate planes).
-/

public section

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}

/-- **Density of the nondegenerate planes.** Let `f` be a function of two vectors that is continuous
along all affine lines `t ↦ (u + t u', v + t v')`. If it vanishes on the pairs on which the Gram
determinant of a bilinear form is nonzero, and there is such a pair, then it vanishes on every
pair. -/
theorem eq_zero_of_forall_gramDet_pair_ne_zero {X : Type*} [TopologicalSpace X] [T1Space X] [Zero X]
    {a b : V} (hab : B.gramDet ![a, b] ≠ 0) {f : V → V → X}
    (hf : ∀ u v u' v', Continuous fun t : ℝ ↦ f (u + t • u') (v + t • v'))
    (h : ∀ u v, B.gramDet ![u, v] ≠ 0 → f u v = 0) (u v : V) : f u v = 0 := by
  -- On the line from `(u, v)` to `(a, b)` the determinant is a polynomial in the parameter, which
  -- is nonzero at `t = 1`.
  let q (w z w' z' : V) : Polynomial ℝ := .C (B w z) + .C (B w z' + B w' z) * .X +
    .C (B w' z') * .X ^ 2
  let P : Polynomial ℝ := q u u (a - u) (a - u) * q v v (b - v) (b - v) -
    q u v (a - u) (b - v) * q v u (b - v) (a - u)
  have hP (t : ℝ) : P.eval t = B.gramDet ![u + t • (a - u), v + t • (b - v)] := by
    simp only [P, q, BilinForm.gramDet_pair, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
      LinearMap.add_apply, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hP0 : P ≠ 0 := fun h0 ↦ hab <| by simpa [h0] using (hP 1).symm
  have hd : Dense {t : ℝ | P.IsRoot t}ᶜ := (P.finite_setOfPred_isRoot hP0).countable.dense_compl ℝ
  have hsub : {t : ℝ | P.IsRoot t}ᶜ ⊆ {t : ℝ | f (u + t • (a - u)) (v + t • (b - v)) = 0} :=
    fun t ht ↦ h _ _ fun hz ↦ ht ((hP t).trans hz)
  have hcl : IsClosed {t : ℝ | f (u + t • (a - u)) (v + t • (b - v)) = 0} :=
    isClosed_singleton.preimage (hf u v (a - u) (b - v))
  simpa using hcl.closure_subset_iff.2 hsub (hd 0)

end LinearMap.BilinForm

namespace LinearMap

variable {V N : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]

/-- **Nondegenerate planes determine a curvature-type tensor.** Two quadrilinear maps antisymmetric
in their first and in their last pair of arguments and satisfying the first Bianchi identity are
equal as soon as `T₁(u, v, v, u) = T₂(u, v, v, u)` for all pairs `u, v` on which the Gram
determinant of a left-separating bilinear form `B` is nonzero. These pairs are the bases of the
planes on which `B` is nondegenerate. -/
theorem eq_of_apply_self_eq_of_gramDet_pair_ne_zero {B : LinearMap.BilinForm ℝ V}
    (hB : B.SeparatingLeft) {T₁ T₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] N}
    (h₁ : ∀ x y z w, T₁ x y z w = -T₁ y x z w) (h₂ : ∀ x y z w, T₁ x y z w = -T₁ x y w z)
    (h₃ : ∀ x y z w, T₁ x y z w + T₁ y z x w + T₁ z x y w = 0)
    (h₁' : ∀ x y z w, T₂ x y z w = -T₂ y x z w) (h₂' : ∀ x y z w, T₂ x y z w = -T₂ x y w z)
    (h₃' : ∀ x y z w, T₂ x y z w + T₂ y z x w + T₂ z x y w = 0)
    (hT : ∀ u v, B.gramDet ![u, v] ≠ 0 → T₁ u v v u = T₂ u v v u) : T₁ = T₂ := by
  refine T₁.eq_of_apply_self_eq_of_linearIndependent (fun _ ↦ smul_left_injective ℝ) (by norm_num)
    h₁ h₂ h₃ h₁' h₂' h₃' fun u v huv ↦ ?_
  obtain ⟨a, b, hab⟩ := LinearMap.BilinForm.exists_gramDet_pair_ne_zero hB huv
  -- After applying a linear functional, the difference of the two sides is a real-valued function
  -- which is polynomial along lines, so the density of the nondegenerate planes applies.
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ ↦ ?_)
  refine LinearMap.BilinForm.eq_zero_of_forall_gramDet_pair_ne_zero hab
    (f := fun u v ↦ φ (T₁ u v v u - T₂ u v v u)) (fun u v u' v' ↦ ?_) (fun u v h ↦ ?_) u v
  · simp only [map_sub, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul]
    fun_prop
  · simp only [hT u v h, sub_self, map_zero]

end LinearMap
