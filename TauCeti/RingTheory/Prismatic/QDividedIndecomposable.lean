/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.Algebra.Ring.QInteger
public import TauCeti.RingTheory.Prismatic.QDividedAlgebra

/-!
# Indecomposability of a q-divided power of weight p

Let `L` be an ideal of the coefficient semiring containing `[p]_q`, and assume the
q-factorials of index less than `p` are units. Suppose that all weight-zero coefficients
of elements of an ideal `J` in the q-divided power algebra lie in `L`. Then all coefficients
of weight `p` in `J²` lie in `L`. Thus for proper `L`, the normalized monomials of
weight `p` cannot belong to `J²`.

In the algebraic model of Bhatt and Scholze, *Prisms and prismatic cohomology*, §12,
one can take `L` to contain both `[p]_q` and its Frobenius preimage. This gives the
obstruction to computing Nygaard steps as powers of the first step.
-/

public section

namespace TauCeti.Prismatic.QDividedAlgebra

open QCrys

variable {A ι : Type*} [CommSemiring A] [AddMonoid ι] (K : Type*) [Semifield K]
  [Algebra A K] [FaithfulSMul A K] {q : A} {w : ι → ℕ}
  (hw : ∀ i j, w i + w j ≤ w (i + j)) (hq : ∀ i, qFactorial q (w i) ≠ 0)
  {p : ℕ} (hu : ∀ n < p, IsUnit (qFactorial q n)) {k : ι}
  {L : Ideal A} (hd : qInteger q p ∈ L)

include hu hd

/-- If the coefficients of weight zero in both factors belong to `L`, then the
coefficients of weight `p` in their product belong to `L`. For two positive weights
summing to at most `p`, the factor `[p]_q` comes from the multiplication of the
normalized monomials. -/
theorem repr_mul_mem {x y : algebra K q w}
    (hx : ∀ i, w i = 0 → (basis K hw hq).repr x i ∈ L)
    (hy : ∀ i, w i = 0 → (basis K hw hq).repr y i ∈ L)
    (hk : w k = p) :
    (basis K hw hq).repr (x * y) k ∈ L := by
  classical
  let b := basis K hw hq
  change b.coord k (x * y) ∈ L
  rw [← b.linearCombination_repr x, ← b.linearCombination_repr y,
    Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum, Finset.sum_mul, map_sum]
  refine sum_mem fun i _ ↦ ?_
  rw [Finset.mul_sum, map_sum]
  refine sum_mem fun j _ ↦ ?_
  rw [smul_mul_smul_comm, map_smul, smul_eq_mul]
  by_cases hi : w i = 0
  · exact L.mul_mem_right _ (L.mul_mem_right _ (hx i hi))
  by_cases hj : w j = 0
  · exact L.mul_mem_right _ (L.mul_mem_left _ (hy j hj))
  apply L.mul_mem_left
  obtain ⟨a, ha⟩ := qFactorial_mul_dvd q (hw i j)
  have hm : b i * b j = a • b (i + j) := by
    simpa only [b, basis_apply] using generator_mul K (hq _) ha
  rw [hm, map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  split
  · rename_i he
    have h := hw i j
    rw [he, hk] at h ha
    apply L.mul_mem_right
    apply (L.smul_mem_iff_of_isUnit ((hu (w i) (by omega)).mul (hu (w j) (by omega)))).mp
    rw [smul_eq_mul, ← ha]
    obtain _ | n := p
    · omega
    rw [qFactorial_succ, ← qInteger_eq_sum]
    exact L.mul_mem_left _ hd
  · simp

variable {J : Ideal (algebra K q w)}

/-- If the weight-zero coefficients of `J` lie in `L`, so do the weight-`p`
coefficients of `J²`. -/
theorem repr_of_mem_sq_mem
    (hJ : ∀ x ∈ J, ∀ i, w i = 0 → (basis K hw hq).repr x i ∈ L)
    (hk : w k = p) {z : algebra K q w} (hz : z ∈ J ^ 2) :
    (basis K hw hq).repr z k ∈ L := by
  rw [Submodule.pow_succ, Submodule.pow_one] at hz
  refine Submodule.mul_induction_on hz
    (fun x hx y hy ↦ repr_mul_mem K hw hq hu hd (hJ x hx) (hJ y hy) hk)
    fun x y hx hy ↦ ?_
  rw [map_add, add_apply]
  exact L.add_mem hx hy

/-- If `L` is proper, no normalized monomial of weight `p` belongs to the
square of an ideal whose weight-zero coefficients lie in `L`. -/
theorem generator_notMem_sq (hn : L ≠ ⊤)
    (hJ : ∀ x ∈ J, ∀ i, w i = 0 → (basis K hw hq).repr x i ∈ L)
    (hk : w k = p) : generator K q w k ∉ J ^ 2 := by
  intro hz
  have h := repr_of_mem_sq_mem K hw hq hu hd hJ hk hz
  rw [← basis_apply K hw hq, Module.Basis.repr_self, Finsupp.single_eq_same] at h
  exact hn ((Ideal.eq_top_iff_one L).mpr h)

end TauCeti.Prismatic.QDividedAlgebra
