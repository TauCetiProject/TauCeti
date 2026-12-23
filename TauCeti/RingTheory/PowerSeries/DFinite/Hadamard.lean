/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.DFinite.PRecursive
public import TauCeti.RingTheory.PowerSeries.DFinite.Subalgebra
public import TauCeti.RingTheory.PowerSeries.Hadamard

/-!
# Hadamard products of D-finite series

Let `k` be a field and `K` a commutative `k`-algebra. The Hadamard product
`hadamard f g = ∑ aₙ bₙ Xⁿ` of two power series `f = ∑ aₙ Xⁿ` and `g = ∑ bₙ Xⁿ` over `K` that are
D-finite over `k` is again D-finite over `k`. A series is D-finite exactly when its coefficient
sequence is P-recursive (`PowerSeries.isDFinite_iff_isPRecursive`), and termwise products of
P-recursive sequences are P-recursive (`TauCeti.IsPRecursive.mul`); the coefficients of the
Hadamard product are the termwise products of the coefficients. In particular the
`k`-subalgebra `PowerSeries.dfiniteSubalgebra k K` of D-finite series is closed under Hadamard
products.

## Main results

* `PowerSeries.IsDFinite.hadamard`: the Hadamard product of two D-finite series is D-finite.
* `PowerSeries.hadamard_mem_dfiniteSubalgebra`: the D-finite subalgebra is closed under Hadamard
  products.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press,
  2024, Theorem 6.4.12, p. 210.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem B.2, p. 749.
-/

public section

open scoped PowerSeries

namespace PowerSeries

variable {k K : Type*} [Field k] [CommRing K] [Algebra k K]

/-- **Hadamard closure** (Stanley EC2, Theorem 6.4.12): the Hadamard product `∑ aₙ bₙ Xⁿ` of two
power series `∑ aₙ Xⁿ` and `∑ bₙ Xⁿ` that are D-finite over `k` is D-finite over `k`. -/
protected theorem IsDFinite.hadamard {f g : K⟦X⟧} (hf : IsDFinite k f) (hg : IsDFinite k g) :
    IsDFinite k (hadamard f g) := by
  have h : hadamard f g = mk ((fun n ↦ coeff n f) * fun n ↦ coeff n g) := by
    ext n
    simp
  rw [h, isDFinite_mk_iff_isPRecursive]
  exact (isDFinite_iff_isPRecursive.mp hf).mul (isDFinite_iff_isPRecursive.mp hg)

/-- The `k`-subalgebra of power series over `K` that are D-finite over `k` is closed under
Hadamard products. -/
theorem hadamard_mem_dfiniteSubalgebra {f g : K⟦X⟧} (hf : f ∈ dfiniteSubalgebra k K)
    (hg : g ∈ dfiniteSubalgebra k K) : hadamard f g ∈ dfiniteSubalgebra k K :=
  mem_dfiniteSubalgebra.mpr <|
    (mem_dfiniteSubalgebra.mp hf).hadamard (mem_dfiniteSubalgebra.mp hg)

end PowerSeries
