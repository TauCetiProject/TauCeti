/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Discriminant.Regular
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks

/-!
# The regular discriminant of a Peirce-adapted family

Let `S` be an algebra over a commutative ring `R` and `e`, `f` elements of `S` with
`e f = f e = 0`, typically an idempotent `e` and `f = 1 - e`. Then `S` contains the four Peirce
pieces `e S e`, `f S f`, `e S f` and `f S e`. The regular trace of a product of two elements of
these pieces vanishes unless the product lies in `e S e` or `f S f`: by cyclicity of the trace the
regular trace of `e x f` is that of `x f e = 0`, and likewise for `f x e`.

So for families `a` in `e S e`, `d` in `f S f`, and `u` in `e S f` and `v` in `f S e` with the same
index type `μ`, the Gram matrix of the regular trace form on the concatenated family is block
diagonal, with blocks the Gram matrices of `a` and `d` and the block
`[[0, P], [Pᵀ, 0]]`, where `P = (tr (L_{u i * v j}))`. Its determinant is
`(-1) ^ card μ * disc(a) * disc(d) * det P ^ 2`.

For abelian varieties `A` and `B` and the projection `e` of `A × B` onto `A`, the four pieces of the
endomorphism order of `A × B` are `End A`, `End B`, `Hom(B, A)` and `Hom(A, B)`; the factor
`det P ^ 2` is the cross-discriminant of the pairing `Hom(B, A) × Hom(A, B) → ℚ` by the trace of
composition.

## Main results

* `Algebra.regularDiscr_peirce`: the regular discriminant of the concatenation of families in the
  four Peirce pieces.

## References

* D. W. Masser and G. Wüstholz, *Factorization estimates for abelian varieties*, Publ. Math.
  IHÉS 81 (1995), Lemma 5.1, whose proof takes the determinant of the four blocks of the
  endomorphism order of `A × B`.
-/

public section

open LinearMap Matrix

namespace Algebra

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]

/-- If `x = p x q` and `y = q' y p'`, then the regular trace of `x y` equals that of
`x q q' y p' p`, by cyclicity; so it vanishes if `q q' = 0` or `p' p = 0`. -/
private theorem regularTraceForm_eq_zero_of_mul_eq_zero {p q q' p' x y : S} (hx : p * x * q = x)
    (hy : q' * y * p' = y) (h : q * q' = 0 ∨ p' * p = 0) : regularTraceForm R S x y = 0 := by
  have hxy : x * y = p * (x * q * q' * y * p') := by
    conv_lhs => rw [← hx, ← hy]
    simp only [mul_assoc]
  rw [regularTraceForm_apply, hxy, map_mul, trace_mul_comm, ← map_mul]
  rcases h with h | h <;> simp [mul_assoc, h]

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
  [DecidableEq μ]

/-- **The regular discriminant of a Peirce-adapted family.** Let `e f : S` with `e f = f e = 0`,
and let `a` lie in `e S e`, `d` in `f S f`, `u` in `e S f` and `v` in `f S e`, with `u` and `v`
indexed by the same type `μ`. Then the regular discriminant of the concatenation of `a`, `d`, `u`
and `v` is `(-1) ^ card μ * disc(a) * disc(d) * det P ^ 2`, where `P` is the matrix of regular
traces `tr (L_{u i * v j})`. All traces are taken on `S`. -/
theorem regularDiscr_peirce {e f : S} (hef : e * f = 0) (hfe : f * e = 0) (a : ι → S) (d : κ → S)
    (u v : μ → S) (ha : ∀ i, e * a i * e = a i) (hd : ∀ i, f * d i * f = d i)
    (hu : ∀ i, e * u i * f = u i) (hv : ∀ i, f * v i * e = v i) :
    regularDiscr R (Sum.elim (Sum.elim a d) (Sum.elim u v)) =
      (-1) ^ Fintype.card μ * regularDiscr R a * regularDiscr R d *
        (Matrix.of fun i j => regularTraceForm R S (u i) (v j)).det ^ 2 := by
  set P : Matrix μ μ R := Matrix.of fun i j => regularTraceForm R S (u i) (v j)
  have hgram : (Matrix.of fun x y => regularTraceForm R S
      (Sum.elim (Sum.elim a d) (Sum.elim u v) x) (Sum.elim (Sum.elim a d) (Sum.elim u v) y)) =
      fromBlocks (fromBlocks (Matrix.of fun i j => regularTraceForm R S (a i) (a j)) 0 0
        (Matrix.of fun i j => regularTraceForm R S (d i) (d j))) 0 0 (fromBlocks 0 P Pᵀ 0) := by
    refine Matrix.ext fun x y => ?_
    rcases x with (i | i) | (i | i) <;> rcases y with (j | j) | (j | j) <;>
      simp only [of_apply, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, P] <;>
      first
      | exact (regularTraceForm_isSymm R S).eq _ _
      | exact regularTraceForm_eq_zero_of_mul_eq_zero
          (by first | exact ha i | exact hd i | exact hu i | exact hv i)
          (by first | exact ha j | exact hd j | exact hu j | exact hv j) (by simp [hef, hfe])
  rw [regularDiscr_def, hgram, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₁,
    det_transpose, ← regularDiscr_def, ← regularDiscr_def]
  ring

end Algebra
