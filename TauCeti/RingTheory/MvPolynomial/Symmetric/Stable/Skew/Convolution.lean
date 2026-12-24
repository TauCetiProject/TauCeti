/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Schur
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Specialization

/-!
# Convolution products of specializations on Schur functions

A specialization of the symmetric functions is an algebra homomorphism `φ : Λ_R → A`, and two of
them have a convolution product `φ ∗ ψ`, whose value at `f` is `∑ φ(f₁) ψ(f₂)` for
`Δ f = ∑ f₁ ⊗ f₂`. For evaluations at two finite families it is the evaluation at the concatenated
family, so it plays the part of the union of two alphabets. The coproduct formulas for Schur and
skew Schur functions therefore give the values of `φ ∗ ψ` on these functions.

## Main results

* `TauCeti.SymmetricFunction.convMul_apply_of_stableSchur`:
  `(φ ∗ ψ)(s_λ) = ∑_(μ, ν) c^λ_(μν) φ(s_μ) ψ(s_ν)`, with the Littlewood–Richardson coefficients
  `c^λ_(μν)`.
* `TauCeti.SymmetricFunction.convMul_apply_skewSchur`:
  `(φ ∗ ψ)(s_(λ/μ)) = ∑_(μ ≤ ν ≤ λ) φ(s_(ν/μ)) ψ(s_(λ/ν))`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, (5.9) and (5.10), for the union of two alphabets.
-/

public section

open Finset WithConv YoungDiagram

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R] {A : Type*} [CommSemiring A] [Algebra R A]

/-- **Convolution on the Schur functions**: for a partition `λ` of `n`,
`(φ ∗ ψ)(s_λ) = ∑_(μ, ν) c^λ_(μν) φ(s_μ) ψ(s_ν)`, the sum running over the pairs of partitions `μ`
of `i` and `ν` of `j` with `i + j = n`, with the Littlewood–Richardson coefficient
`c^λ_(μν) = Nat.card (LRTableau μ λ ν)`. -/
theorem convMul_apply_of_stableSchur (φ ψ : WithConv (SymmetricFunction R →ₐ[R] A)) {n : ℕ}
    (κ : n.Partition) :
    (φ * ψ) (DirectSum.of _ n (stableSchur R κ)) =
      ∑ p ∈ antidiagonal n, ∑ μ : p.1.Partition, ∑ ν : p.2.Partition,
        Nat.card (LRTableau (ofPartition μ) (ofPartition κ) (ofPartition ν)) •
          (φ (DirectSum.of _ p.1 (stableSchur R μ)) *
            ψ (DirectSum.of _ p.2 (stableSchur R ν))) := by
  simp [AlgHom.convMul_apply, comul_of_stableSchur]

/-- **Convolution on the skew Schur functions**:
`(φ ∗ ψ)(s_(λ/μ)) = ∑_(μ ≤ ν ≤ λ) φ(s_(ν/μ)) ψ(s_(λ/ν))`. For `μ = ∅` this is
`(φ ∗ ψ)(s_λ) = ∑_(ν ≤ λ) φ(s_ν) ψ(s_(λ/ν))`. -/
theorem convMul_apply_skewSchur (φ ψ : WithConv (SymmetricFunction R →ₐ[R] A))
    (inner outer : YoungDiagram) :
    (φ * ψ) (skewSchur R inner outer) =
      ∑ ν ∈ Icc inner outer, φ (skewSchur R inner ν) * ψ (skewSchur R ν outer) := by
  simp [AlgHom.convMul_apply]

end TauCeti.SymmetricFunction
