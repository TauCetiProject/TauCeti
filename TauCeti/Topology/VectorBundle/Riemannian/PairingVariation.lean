/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Analysis.Calculus.Deriv.Matrix

/-! # Variation of inverse Riemannian pairing matrices

Fix a finite family orthonormal in one fibre at the time of differentiation.
If its pairings have derivatives within a time set, the inverse matrix entries have
the corresponding negated derivatives within the same set.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle
open scoped RealInnerProductSpace

namespace TauCeti

variable {B : Type*} {E : B → Type*}
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousConstSMul ℝ (E x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a finite family orthonormal for `r t`, the within-set derivative of each entry of the
inverse pairing matrix is the negative of the derivative of that metric pairing. -/
theorem hasDerivWithinAt_inv_matrix_inner
    {r : ℝ → RiemannianMetric E} {S : Set ℝ} {t : ℝ} (x : B)
    {v : ι → E x} (hv : letI : RiemannianBundle E := ⟨r t⟩; Orthonormal ℝ v) {D : ι → ι → ℝ}
    (hg : ∀ k l, HasDerivWithinAt (fun s ↦ (r s).inner x (v k) (v l)) (D k l) S t)
    (i j : ι) :
    HasDerivWithinAt (fun s ↦ (Matrix.of fun k l ↦ (r s).inner x (v k) (v l))⁻¹ i j)
      (-D i j) S t := by
  let G (s : ℝ) : Matrix ι ι ℝ := Matrix.of fun k l ↦ (r s).inner x (v k) (v l)
  have hG (k l : ι) : HasDerivWithinAt (fun s ↦ G s k l) (Matrix.of D k l) S t := by
    simpa only [G, Matrix.of_apply] using hg k l
  have hGt : G t = 1 := by
    let _ : RiemannianBundle E := ⟨r t⟩
    -- The fibre instance uses the pairing of the metric at the differentiation time.
    have hinner (u w : E x) : ⟪u, w⟫ = (r t).inner x u w := rfl
    have hgram : Matrix.gram ℝ v = G t := Matrix.ext fun k l ↦ by
      simp only [Matrix.gram_apply, G, Matrix.of_apply, hinner]
    rw [← hgram]
    exact Matrix.gram_eq_one_iff_orthonormal.2 hv
  have hdet : IsUnit (G t).det := by simp [hGt]
  simpa only [hGt, inv_one, one_mul, mul_one, Matrix.neg_apply, Matrix.of_apply] using
    Matrix.hasDerivWithinAt_inv_of_entries hG hdet i j

end TauCeti
