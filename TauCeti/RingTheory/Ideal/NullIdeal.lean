/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.RingTheory.Ideal.Defs
public import TauCeti.RingTheory.Ideal.RealRadical
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# The null ideal of a linear functional

For a linear map `L` out of a commutative `R`-algebra `A`, the null ideal `L.nullIdeal` consists of
the `a` with `L (a * b) = 0` for every `b`. It is the largest ideal on which `L` vanishes, and for
a functional it is the radical of the bilinear form `(a, b) ↦ L (a * b)`.

If `L` is a functional over an ordered ring which is nonnegative on squares, the Cauchy–Schwarz
inequality makes `L.nullIdeal` the set of `a` with `L (a ^ 2) = 0`, and it is a real ideal. For
integration of polynomials against a measure `μ` with finite moments it is the ideal of the
polynomials that vanish `μ`-almost everywhere.

## Main definitions

* `LinearMap.nullIdeal`: the null ideal of a linear map out of a commutative algebra.

## Main statements

* `LinearMap.le_nullIdeal_iff`: an ideal lies in `L.nullIdeal` exactly when `L` vanishes on it.
* `LinearMap.mem_nullIdeal_iff_map_sq_eq_zero`: for `L` nonnegative on squares, `a ∈ L.nullIdeal`
  exactly when `L (a ^ 2) = 0`.
* `LinearMap.isReal_nullIdeal`: the null ideal of a functional nonnegative on squares is real.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Theorem 17.29 (p. 433), where the null ideal is written `N_L`.
-/

public section

namespace LinearMap

section CommSemiring

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid M]
  [Module R M]

/-- The **null ideal** of a linear map `L` out of a commutative algebra: the elements `a` with
`L (a * b) = 0` for every `b`. -/
def nullIdeal (L : A →ₗ[R] M) : Ideal A where
  carrier := {a | ∀ b, L (a * b) = 0}
  add_mem' ha hb c := by rw [add_mul, map_add, ha, hb, add_zero]
  zero_mem' b := by rw [zero_mul, map_zero]
  smul_mem' c a ha b := by rw [smul_eq_mul, mul_comm c, mul_assoc, ha]

variable {L : A →ₗ[R] M} {a : A}

theorem mem_nullIdeal : a ∈ L.nullIdeal ↔ ∀ b, L (a * b) = 0 := .rfl

/-- A linear map vanishes on its null ideal. -/
theorem map_eq_zero_of_mem_nullIdeal (ha : a ∈ L.nullIdeal) : L a = 0 := by
  simpa using mem_nullIdeal.1 ha 1

/-- The null ideal of `L` is the largest ideal on which `L` vanishes. -/
theorem le_nullIdeal_iff {I : Ideal A} : I ≤ L.nullIdeal ↔ ∀ a ∈ I, L a = 0 :=
  ⟨fun h _ ha ↦ map_eq_zero_of_mem_nullIdeal (h ha),
    fun h _ ha b ↦ h _ (I.mul_mem_right b ha)⟩

end CommSemiring

section Ordered

variable {R A : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [CommRing A]
  [Algebra R A] {L : A →ₗ[R] R}

/-- For a functional nonnegative on squares, `a` lies in the null ideal exactly when
`L (a ^ 2) = 0`. -/
theorem mem_nullIdeal_iff_map_sq_eq_zero (hL : ∀ a, 0 ≤ L (a ^ 2)) {a : A} :
    a ∈ L.nullIdeal ↔ L (a ^ 2) = 0 := by
  have h := BilinForm.apply_apply_same_eq_zero_iff ((LinearMap.mul R A).compr₂ L)
    (fun x ↦ by simpa [sq] using hL x) ⟨fun x y ↦ by simp [mul_comm]⟩ (x := a)
  rw [mem_nullIdeal, sq]
  simpa [LinearMap.ext_iff] using h.symm

/-- The null ideal of a functional nonnegative on squares is real. -/
theorem isReal_nullIdeal (hL : ∀ a, 0 ≤ L (a ^ 2)) : L.nullIdeal.IsReal := by
  refine Ideal.isReal_def.2 fun n a h i ↦ (mem_nullIdeal_iff_map_sq_eq_zero hL).2 ?_
  have h0 := map_eq_zero_of_mem_nullIdeal h
  rw [map_sum] at h0
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hL (a j)).1 h0 i (Finset.mem_univ i)

end Ordered

end LinearMap
