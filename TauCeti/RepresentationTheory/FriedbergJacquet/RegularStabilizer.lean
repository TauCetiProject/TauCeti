/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FriedbergJacquet.Charpoly
public import TauCeti.RepresentationTheory.FriedbergJacquet.ContractionTorsor

import TauCeti.LinearAlgebra.End.Regular

/-!
# Stabilizers of regular semisimple Hom maps

Let `(W₁, h₁)` and `(W₂, h₂)` be signed hermitian spaces of the same sign and the same finite
dimension over a field `K` with involution, and let `X : W₂ → W₁` be a Hom map whose off-diagonal
block `δ(X) = [[0, X], [-X^τ, 0]]` has a separable characteristic polynomial, the criterion with
which regular semisimplicity of `X` in the symmetric representation of `U(W₁) × U(W₂)` is to be
identified. This file shows that the stabilizer `H_X` of `X` in `U(W₁) × U(W₂)` is commutative, and
locates it inside a commutative algebra of dimension `dim W₁`.

Since `charpoly δ(X) (T) = charpoly r₁(X) (T ^ 2)`, the contraction `r₁(X) = -X X^τ` has a
separable, in particular squarefree, characteristic polynomial, so it is a regular endomorphism
of `W₁`: its minimal polynomial is its characteristic polynomial
(`TauCeti.FriedbergJacquet.minpoly_leftContraction_eq_charpoly`). Moreover `X` is invertible, so
projection to the first factor identifies `H_X` with the centralizer of `r₁(X)` in `U(W₁)`
(`TauCeti.FriedbergJacquet.stabilizerEquivStabilizerLeftContraction`). Every endomorphism
commuting with the regular `r₁(X)` is a polynomial in it, so this centralizer consists of the
unitary elements of the commutative algebra `K[r₁(X)]`, which has dimension `dim W₁`.

For example, for the standard rank-one hermitian spaces over a quadratic extension `E/F` and
`X = z ≠ 0`, the stabilizer `H_X` is `{(t, t) | t ∈ U(1)}`, the norm-one elements of `E`.

## Main results

* `TauCeti.FriedbergJacquet.minpoly_leftContraction_eq_charpoly`: `r₁(X)` is regular.
* `TauCeti.FriedbergJacquet.coe_fst_mem_adjoin_of_mem_stabilizer`: the first component of an
  element of `H_X` is a polynomial in `r₁(X)`.
* `TauCeti.FriedbergJacquet.isMulCommutative_stabilizer_homRepresentation`: `H_X` is commutative.

## References

* S. Leslie, *The endoscopic fundamental lemma for unitary Friedberg–Jacquet periods*,
  Ann. of Math. 201 (2025), 551–645, arXiv:1911.07907, §2.1 (Lemma 2.3 and the discussion of
  regular semisimple elements before Proposition 2.1) and §1.5.4, Lemma 1.8.
-/

public section

open Module

namespace TauCeti.FriedbergJacquet

variable {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
  [Module K V₂] {σ : K →+* K} {ε : ℤˣ}
  {H₁ : SignedHermitianSpace K V₁ σ ε} {H₂ : SignedHermitianSpace K V₂ σ ε}
  [FiniteDimensional K V₁] [FiniteDimensional K V₂] {X : V₂ →ₗ[K] V₁}

/-- If the off-diagonal block `δ(X)` has a separable characteristic polynomial, the contraction
`r₁(X) = -X X^τ` is regular: its minimal polynomial is its characteristic polynomial. -/
theorem minpoly_leftContraction_eq_charpoly (h : finrank K V₁ = finrank K V₂)
    (hX : (offDiagonalBlock H₁ H₂ X).charpoly.Separable) :
    minpoly K (leftContraction H₁ H₂ X) = (leftContraction H₁ H₂ X).charpoly := by
  rw [charpoly_offDiagonalBlock H₁ H₂ h] at hX
  exact LinearMap.minpoly_eq_charpoly_of_squarefree (hX.of_expand two_ne_zero).squarefree

/-- If the off-diagonal block `δ(X)` has a separable characteristic polynomial, the first
component `g₁` of an element `(g₁, g₂)` of the stabilizer `H_X` is a polynomial in the contraction
`r₁(X)`. -/
theorem coe_fst_mem_adjoin_of_mem_stabilizer (h : finrank K V₁ = finrank K V₂)
    (hX : (offDiagonalBlock H₁ H₂ X).charpoly.Separable)
    {g : H₁.form.isometryGroup × H₂.form.isometryGroup}
    (hg : g ∈ (homRepresentation H₁ H₂).stabilizer X) :
    ((g.1 : V₁ ≃ₗ[K] V₁) : Module.End K V₁) ∈ Algebra.adjoin K {leftContraction H₁ H₂ X} := by
  refine (SignedHermitianSpace.mem_stabilizer_conjRepresentation_iff_mem_adjoin
    (minpoly_leftContraction_eq_charpoly h hX)).1 ?_
  rw [Representation.mem_stabilizer, SignedHermitianSpace.conjRepresentation_apply,
    ← leftContraction_homRepresentation, Representation.mem_stabilizer.1 hg]

/-- **The stabilizer of a regular semisimple Hom map is commutative.** If the off-diagonal block
`δ(X)` has a separable characteristic polynomial, the stabilizer `H_X` of `X` in
`U(W₁) × U(W₂)` is commutative: it is isomorphic to the centralizer of the regular endomorphism
`r₁(X)` in `U(W₁)`, which lies in the commutative algebra `K[r₁(X)]`. -/
theorem isMulCommutative_stabilizer_homRepresentation (h : finrank K V₁ = finrank K V₂)
    (hX : (offDiagonalBlock H₁ H₂ X).charpoly.Separable) :
    IsMulCommutative ((homRepresentation H₁ H₂).stabilizer X) := by
  obtain ⟨e, rfl⟩ : ∃ e : V₂ ≃ₗ[K] V₁, (e : V₂ →ₗ[K] V₁) = X :=
    ⟨.ofBijective X (bijective_of_separable_charpoly_offDiagonalBlock H₁ H₂ h hX), rfl⟩
  exact (stabilizerEquivStabilizerLeftContraction H₁ H₂ e).isMulCommutative.2
    (SignedHermitianSpace.isMulCommutative_stabilizer_conjRepresentation
      (minpoly_leftContraction_eq_charpoly h hX))

end TauCeti.FriedbergJacquet
