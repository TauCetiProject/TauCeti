/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Discriminant.Regular
public import TauCeti.RingTheory.Trace.Regular.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.GroupTheory.Perm.ProdCongr

/-!
# The regular discriminant of a matrix algebra

Let `S` be an algebra over a commutative ring `R`, free as an `R`-module, and `b` a finite family in
`S` with `m` members. The matrices `single i j (b k)`, for `i, j` in a finite type `n` of size `N`,
form the standard family of `Matrix n n S`; when `b` is a basis they form its standard basis
`Module.Basis.matrix`. Their regular discriminant is
`(-1) ^ (N.choose 2 * m) * N ^ (N² m) * disc(b) ^ (N²)`.

The regular trace form pairs `single i j x` with `single i' j' y` to `N • tr (L_{x y})` when
`j = i'` and `i = j'`, and to zero otherwise
(`Algebra.regularTraceForm_matrix_apply`), so the Gram matrix of the standard family is `N` times
the Kronecker product of the permutation matrix of `(i, j) ↦ (j, i)` with the Gram matrix of `b`.
That permutation has sign `(-1) ^ N.choose 2` (`Equiv.Perm.sign_prodComm`).

For an order `O` with `ℤ`-basis `b` this computes the regular discriminant of the matrix order
`M_N(O)`. For `N = 2` it reads `disc M₂(O) = (-1) ^ m 2 ^ (4 m) disc(O) ^ 4`: for instance
`disc M₂(ℤ) = -16`, `disc M₂(ℤ[i]) = 2 ^ 16`, and `disc M₄(ℤ) = 2 ^ 32`. This is the endomorphism
order of the square of an abelian variety in terms of that of the variety itself.

## Main results

* `Algebra.regularDiscr_matrix`: the regular discriminant of the standard family of
  `Matrix n n S` built from `b`.

## References

* D. W. Masser and G. Wüstholz, *Factorization estimates for abelian varieties*, Publ. Math.
  IHÉS 81 (1995), Lemma 5.1, which computes the discriminants of the endomorphism orders of
  `A²` and `A × B` from those of `A` and `B`.
-/

public section

open Matrix

open scoped Kronecker

namespace Algebra

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Type*} [Fintype n]
  [DecidableEq n] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The regular discriminant of a matrix algebra.** For an algebra `S` free over `R` and a family
`b` of `m` elements of `S`, the matrices `single i j (b k)`, with `i, j` in `n` of size `N`, have
regular discriminant `(-1) ^ (N.choose 2 * m) * N ^ (N² m) * disc(b) ^ (N²)` in `Matrix n n S`. -/
theorem regularDiscr_matrix [Module.Free R S] (b : ι → S) :
    regularDiscr R (fun x : n × n × ι => single x.1 x.2.1 (b x.2.2)) =
      (-1) ^ ((Fintype.card n).choose 2 * Fintype.card ι) *
        (Fintype.card n : R) ^ (Fintype.card n ^ 2 * Fintype.card ι) *
          regularDiscr R b ^ (Fintype.card n ^ 2) := by
  set σ : Equiv.Perm (n × n) := Equiv.prodComm n n
  have hgram : (Matrix.of fun x y : (n × n) × ι => regularTraceForm R (Matrix n n S)
      (single x.1.1 x.1.2 (b x.2)) (single y.1.1 y.1.2 (b y.2))) =
      (Fintype.card n : R) •
        (σ.permMatrix R ⊗ₖ Matrix.of fun k l => regularTraceForm R S (b k) (b l)) := by
    refine Matrix.ext fun ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩ => ?_
    rw [of_apply, regularTraceForm_apply, Matrix.smul_apply, kroneckerMap_apply, of_apply]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, σ, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.mk.injEq]
    by_cases hj : j = i'
    · subst hj
      rw [single_mul_single_same, trace_lmul_matrix]
      by_cases hi : i = j'
      · subst hi
        simp [single_apply, apply_ite (fun z => LinearMap.trace R S (LinearMap.mul R S z))]
      · have hx (x : n) : ¬(i = x ∧ j' = x) := fun h => hi (h.1.trans h.2.symm)
        simp [hx, hi]
    · simp [hj]
  have hfam : (fun x : n × n × ι => single x.1 x.2.1 (b x.2.2)) =
      (fun y : (n × n) × ι => single y.1.1 y.1.2 (b y.2)) ∘ (Equiv.prodAssoc n n ι).symm :=
    funext fun _ => by simp [Equiv.prodAssoc_symm_apply]
  rw [hfam, regularDiscr_reindex, regularDiscr_def, hgram, det_smul, det_kronecker,
    det_permutation, Equiv.Perm.sign_prodComm, ← regularDiscr_def]
  simp only [Fintype.card_prod]
  push_cast
  ring

end Algebra
