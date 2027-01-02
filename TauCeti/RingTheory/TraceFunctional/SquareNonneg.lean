/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.RealRadical
public import TauCeti.RingTheory.TraceFunctional.Radical
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# The trace radical of a functional nonnegative on squares

Every linear functional `L` on a commutative `R`-algebra `A` is tracial, so it has a trace radical
`L.traceRadical`, the ideal of the `a` with `L (a * b) = 0` for every `b`. If `R` is an ordered ring
and `L` is nonnegative on squares, the Cauchy–Schwarz inequality makes this ideal the set of `a`
with `L (a ^ 2) = 0`, and it is a real ideal. For integration of polynomials against a measure `μ`
with finite moments it is the ideal of the polynomials that vanish `μ`-almost everywhere.

The analogue for positive functionals on complex star algebras is in
`TauCeti.RingTheory.TraceFunctional.Positive`.

## Main statements

* `LinearMap.mem_traceRadical_iff_map_sq_eq_zero`: for `L` nonnegative on squares, `a` lies in the
  trace radical exactly when `L (a ^ 2) = 0`.
* `LinearMap.isReal_traceRadical`: the trace radical of a functional nonnegative on squares is real.

## References

* M. Laurent, *Revisiting two theorems of Curto and Fialkow on moment matrices*, Proc. Amer. Math.
  Soc. 133 (2005), 2965–2976, Corollary 2.2 and Note added in proof (p. 2974), where the trace
  radical of a functional on polynomials is the kernel of its moment matrix. That it is real is
  credited there to C. Scheiderer.
* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Theorem 17.29 (p. 433), where the trace radical is written `N_L`.
-/

public section

namespace LinearMap

variable {R A : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [CommRing A]
  [Algebra R A] {L : A →ₗ[R] R}

/-- For a functional nonnegative on squares, `a` lies in the trace radical exactly when
`L (a ^ 2) = 0`. -/
theorem mem_traceRadical_iff_map_sq_eq_zero (hL : ∀ a, 0 ≤ L (a ^ 2)) {a : A} :
    a ∈ L.traceRadical (fun x y ↦ by rw [mul_comm]) ↔ L (a ^ 2) = 0 := by
  have h := BilinForm.apply_apply_same_eq_zero_iff ((LinearMap.mul R A).compr₂ L)
    (fun x ↦ by simpa [sq] using hL x) ⟨fun x y ↦ by simp [mul_comm]⟩ (x := a)
  rw [mem_traceRadical, sq]
  simpa [LinearMap.ext_iff] using h.symm

/-- The trace radical of a functional nonnegative on squares is real. -/
theorem isReal_traceRadical (hL : ∀ a, 0 ≤ L (a ^ 2)) :
    (L.traceRadical fun x y ↦ by rw [mul_comm]).IsReal := by
  refine Ideal.isReal_def.2 fun n a h i ↦ (mem_traceRadical_iff_map_sq_eq_zero hL).2 ?_
  have h0 : L (∑ j, a j ^ 2) = 0 := L.traceRadical_le_ker _ h
  rw [map_sum] at h0
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hL (a j)).1 h0 i (Finset.mem_univ i)

end LinearMap
