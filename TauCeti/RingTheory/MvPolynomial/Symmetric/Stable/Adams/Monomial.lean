/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial

/-!
# The Adams operations on the monomial symmetric functions

The Adams operation `ψ_n`, the substitution `x_i ↦ x_iⁿ` for `n ≠ 0`, multiplies every exponent of
a monomial by `n`. So it sends the monomial symmetric function `m_μ` to `m_ν`, where the parts of
`ν` are `n` times the parts of `μ`. With `f = ∑_μ c_μ m_μ` this gives `ψ_n f`, which is the plethysm
`p_n[f]` over `ℤ`, in the monomial basis.

The partition `ν` is given by its parts, as a partition of any number `m`; the hypothesis on the
parts forces `m = n k` for `μ` a partition of `k`.

## Main results

* `TauCeti.stableSymmetricAdams_stableMsymm`, `TauCeti.SymmetricFunction.adams_of_stableMsymm`:
  `ψ_n(m_μ) = m_ν`, among the symmetric functions of degree `n * k` and in `Λ_R`.

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, Exercises 2.9.9
  and 2.9.10: the Frobenius endomorphisms `f ↦ f(x₀ⁿ, x₁ⁿ, …)` of `Λ`.
-/

public section

namespace TauCeti

variable {R : Type*} [CommSemiring R] (n : ℕ) [NeZero n] {k : ℕ}

/-- **`ψ_n(m_μ) = m_ν`** in degree `n * k`, for `μ` a partition of `k` and `ν` the partition of
`n * k` whose parts are `n` times those of `μ`. -/
theorem stableSymmetricAdams_stableMsymm {μ : k.Partition} {ν : (n * k).Partition}
    (h : ν.parts = μ.parts.map (n * ·)) :
    stableSymmetricAdams R n k (stableMsymm R μ) = stableMsymm R ν :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [expand_msymm R h]

/-- **`ψ_n(m_μ) = m_ν`** in `Λ_R`, where the parts of the partition `ν` are `n` times those of
`μ`. -/
theorem SymmetricFunction.adams_of_stableMsymm {m : ℕ} {μ : k.Partition} {ν : m.Partition}
    (h : ν.parts = μ.parts.map (n * ·)) :
    adams R n (DirectSum.of _ k (stableMsymm R μ)) = DirectSum.of _ m (stableMsymm R ν) := by
  obtain rfl : m = n * k := by
    rw [← ν.parts_sum, h, Multiset.sum_map_mul_left, Multiset.map_id', μ.parts_sum]
  rw [adams_of, stableSymmetricAdams_stableMsymm n h]

end TauCeti
