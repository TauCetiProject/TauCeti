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

In the q-divided power algebra, let `J` be an ideal whose elements have all coefficients
of weight zero divisible by `[p]_q`. Suppose that all q-factorials of index less than
`p` are units. Every coefficient of weight `p` in `J²` is divisible by `[p]_q`. Thus if
`[p]_q` is a nonunit, the normalized monomials of weight `p` cannot belong to `J²`.

This is the obstruction to computing Nygaard steps as powers of the first step in the
algebraic model of Bhatt and Scholze, *Prisms and prismatic cohomology*, §12.
-/

public section

namespace TauCeti.Prismatic.QDividedAlgebra

open QCrys

variable {A ι : Type*} [CommSemiring A] [AddMonoid ι] (K : Type*) [Semifield K]
  [Algebra A K] [FaithfulSMul A K] {q : A} {w : ι → ℕ}
  (hw : ∀ i j, w i + w j ≤ w (i + j)) (hq : ∀ i, qFactorial q (w i) ≠ 0)
  {p : ℕ} (hu : ∀ n < p, IsUnit (qFactorial q n)) {k : ι}

include hu

/-- Products of elements with divisible coefficients in weight zero have divisible
coefficients in weight `p`. For two positive weights summing to at most `p`, the
factor `[p]_q` comes from the multiplication of the normalized monomials. -/
theorem qInteger_dvd_repr_mul {x y : algebra K q w}
    (hx : ∀ i, w i = 0 → qInteger q p ∣ (basis K hw hq).repr x i)
    (hy : ∀ i, w i = 0 → qInteger q p ∣ (basis K hw hq).repr y i)
    (hk : w k = p) :
    qInteger q p ∣ (basis K hw hq).repr (x * y) k := by
  classical
  let b := basis K hw hq
  change qInteger q p ∣ b.coord k (x * y)
  rw [← b.linearCombination_repr x, ← b.linearCombination_repr y,
    Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum, Finset.sum_mul, map_sum]
  refine Finset.dvd_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.dvd_sum fun j _ ↦ ?_
  rw [smul_mul_smul_comm, map_smul, smul_eq_mul]
  by_cases hi : w i = 0
  · exact ((hx i hi).mul_right _).mul_right _
  by_cases hj : w j = 0
  · exact ((hy j hj).mul_left _).mul_right _
  apply dvd_mul_of_dvd_right
  obtain ⟨a, ha⟩ := qFactorial_mul_dvd q (hw i j)
  have hm : b i * b j = a • b (i + j) := by
    simpa only [b, basis_apply] using generator_mul K (hq _) ha
  rw [hm, map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  split
  · rename_i he
    have h := hw i j
    rw [he, hk] at h ha
    apply dvd_mul_of_dvd_left
    apply ((hu (w i) (by omega)).mul (hu (w j) (by omega))).dvd_mul_left.mp
    rw [← ha]
    obtain _ | n := p
    · omega
    rw [qFactorial_succ, ← qInteger_eq_sum]
    exact dvd_mul_left _ _
  · simp

variable {J : Ideal (algebra K q w)}

/-- Divisibility of the weight-zero coefficients on an ideal forces divisibility of
all its square's weight-`p` coefficients. -/
theorem qInteger_dvd_repr_of_mem_sq
    (hJ : ∀ x ∈ J, ∀ i, w i = 0 → qInteger q p ∣ (basis K hw hq).repr x i)
    (hk : w k = p) {z : algebra K q w} (hz : z ∈ J ^ 2) :
    qInteger q p ∣ (basis K hw hq).repr z k := by
  rw [Submodule.pow_succ, Submodule.pow_one] at hz
  refine Submodule.mul_induction_on hz
    (fun x hx y hy ↦ qInteger_dvd_repr_mul K hw hq hu (hJ x hx) (hJ y hy) hk)
    fun x y hx hy ↦ ?_
  rw [map_add, add_apply]
  exact dvd_add hx hy

/-- If `[p]_q` is not a unit, no normalized monomial of weight `p` belongs to the
square of an ideal whose weight-zero coefficients are divisible by `[p]_q`. -/
theorem generator_notMem_sq (hn : ¬ IsUnit (qInteger q p))
    (hJ : ∀ x ∈ J, ∀ i, w i = 0 → qInteger q p ∣ (basis K hw hq).repr x i)
    (hk : w k = p) : generator K q w k ∉ J ^ 2 := by
  intro hz
  have h := qInteger_dvd_repr_of_mem_sq K hw hq hu hJ hk hz
  rw [← basis_apply K hw hq, Module.Basis.repr_self, Finsupp.single_eq_same] at h
  exact hn (isUnit_of_dvd_one h)

end TauCeti.Prismatic.QDividedAlgebra
