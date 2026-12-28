/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.LinearAlgebra.BilinearMap.Gram.Determinant
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.LinearAlgebra.BilinearMap.Gram.Nondegenerate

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
  have hP0 : P ≠ 0 := fun h0 ↦ hab <| by
    have h1 := hP 1
    rwa [h0, Polynomial.eval_zero, one_smul, one_smul, add_sub_cancel, add_sub_cancel, eq_comm]
      at h1
  have hd : Dense {t : ℝ | P.IsRoot t}ᶜ := (P.finite_setOfPred_isRoot hP0).countable.dense_compl ℝ
  have hsub : {t : ℝ | P.IsRoot t}ᶜ ⊆ {t : ℝ | f (u + t • (a - u)) (v + t • (b - v)) = 0} :=
    fun t ht ↦ h _ _ fun hz ↦ ht ((hP t).trans hz)
  have hcl : IsClosed {t : ℝ | f (u + t • (a - u)) (v + t • (b - v)) = 0} :=
    isClosed_singleton.preimage (hf u v (a - u) (b - v))
  simpa using hcl.closure_subset_iff.2 hsub (hd 0)

end LinearMap.BilinForm
