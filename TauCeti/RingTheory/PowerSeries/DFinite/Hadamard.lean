/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.DFinite.Subalgebra
public import TauCeti.RingTheory.PowerSeries.Hadamard
import TauCeti.RingTheory.PowerSeries.DFinite.PRecursive

/-!
# Hadamard products of D-finite series

Let `k` be a field and `K` a commutative `k`-algebra. The Hadamard product `∑ aₙ bₙ Xⁿ` of two
series `∑ aₙ Xⁿ` and `∑ bₙ Xⁿ` over `K` that are D-finite over `k` is D-finite over `k`: a series
is D-finite exactly when its coefficients form a P-recursive sequence, and termwise products of
P-recursive sequences are P-recursive (`TauCeti.IsPRecursive.mul`).

## Main results

* `PowerSeries.IsDFinite.hadamard`: the Hadamard product of two D-finite series is D-finite.
* `PowerSeries.hadamard_mem_dfiniteSubalgebra`: the subalgebra of D-finite series is closed under
  Hadamard products.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, second edition, Cambridge University
  Press, 2024, Theorem 6.4.12, p. 210.
* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem B.2, p. 749.
-/

public section

namespace PowerSeries

variable {k K : Type*} [Field k] [CommRing K] [Algebra k K] {f g : K⟦X⟧}

/-- **Hadamard products of D-finite series** (Stanley EC2, Theorem 6.4.12): if `∑ aₙ Xⁿ` and
`∑ bₙ Xⁿ` are D-finite over `k`, then so is `∑ aₙ bₙ Xⁿ`. -/
protected theorem IsDFinite.hadamard (hf : IsDFinite k f) (hg : IsDFinite k g) :
    IsDFinite k (hadamard f g) :=
  isDFinite_iff_isPRecursive.2 <| by
    simpa only [coeff_hadamard, Pi.mul_def] using
      (isDFinite_iff_isPRecursive.1 hf).mul (isDFinite_iff_isPRecursive.1 hg)

/-- The subalgebra of D-finite series is closed under Hadamard products. -/
theorem hadamard_mem_dfiniteSubalgebra (hf : f ∈ dfiniteSubalgebra k K)
    (hg : g ∈ dfiniteSubalgebra k K) : PowerSeries.hadamard f g ∈ dfiniteSubalgebra k K :=
  mem_dfiniteSubalgebra.2 ((mem_dfiniteSubalgebra.1 hf).hadamard (mem_dfiniteSubalgebra.1 hg))

end PowerSeries
