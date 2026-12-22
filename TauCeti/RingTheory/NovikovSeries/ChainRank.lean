/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.GradedMatrix
public import TauCeti.RingTheory.NovikovSeries.Field

/-!
# The chain-rank inequality over a Novikov field

Let `𝕜` be a field and `N : H →+ ℝ` an injective period map, so that the Novikov ring
`Λ = NovikovSeries 𝕜 H N` is a field (`TauCeti.NovikovSeries.isField_iff`): every nonzero series
is its least-period monomial times a unit `1 - b` with `b` of strictly positive support. Let
`M = gradedMatrixComplex e D` be the complex of a graded matrix over `𝕜`, for instance a Morse
complex, and `M ⊗_𝕜 Λ` its base change, the complex of the matrix of constant series
`D.map (algebraMap 𝕜 Λ)`. If the complex of a graded matrix `δ` over `Λ`, for instance a Floer
complex with completed counts, is homotopy equivalent to `M ⊗_𝕜 Λ`, then `δ` has at least as many
generators as the total dimension of the homology of `M` over `𝕜`, summed over any finite set of
degrees (`TauCeti.NovikovSeries.sum_finrank_homology_le_card_of_homotopyEquiv`).

The two inputs are the field structure of `Λ` and the invariance of the dimension of homology under
the field extension `𝕜 → Λ` (`TauCeti.finrank_homology_gradedMatrixComplex_map`), which lets the
chain-rank inequality over `Λ` (`TauCeti.sum_finrank_homology_le_card_of_homotopyEquiv_map`) count
the homology of `M` itself. No map from `Λ` back to `𝕜` is used: when the period map is nonzero,
`1 - e^h` is a unit of `Λ` for every period `h` of nonzero value, so no unital map from `Λ` to `𝕜`
sends every monomial to `1`. Injectivity of `N` is needed, since a nonzero period of value zero
makes `Λ` fail to be a field.

In Hamiltonian Floer theory on a closed symplectic manifold whose first Chern class vanishes on
spheres, the Floer complex of a nondegenerate Hamiltonian has the contractible periodic orbits as
generators and integer degrees, its coefficients are the Novikov ring of the period group of
spherical classes modulo the kernel of the area, on which the area is injective, and the
Piunikhin–Salamon–Schwarz maps compare it with the Morse complex over that ring. The inequality
then bounds the number of contractible periodic orbits below by the total Betti number over `𝕜`.

## Main results

* `TauCeti.NovikovSeries.sum_finrank_homology_le_card_of_homotopyEquiv`: the chain-rank
  inequality over a Novikov field.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*,
  IAS/Park City Math. Ser. 7 (1999), 143–229, on the rank inequality for the Arnold conjecture.
-/

public section

noncomputable section

open Module

namespace TauCeti.NovikovSeries

universe v

variable {𝕜 : Type*} [Field 𝕜] {H : Type*} [AddCommGroup H] {N : H →+ ℝ} {A : Type*}
  [AddRightCancelSemigroup A] [One A] [DecidableEq A] {ι₁ ι : Type v} [Fintype ι₁] [Fintype ι]
  {e₁ : ι₁ → A} {δ : Matrix ι₁ ι₁ (NovikovSeries 𝕜 H N)}
  {hδ : ∀ i k, δ i k ≠ 0 → e₁ k = e₁ i + 1} {hδδ : δ * δ = 0} {e : ι → A} {D : Matrix ι ι 𝕜}
  {hD : ∀ i k, D i k ≠ 0 → e k = e i + 1} {hDD : D * D = 0}

/-- **The chain-rank inequality over a Novikov field.** Over a field `𝕜` with an injective period
map `N`, if the complex of a graded matrix `δ` over the Novikov ring `Λ = NovikovSeries 𝕜 H N` is
homotopy equivalent to the base change `M ⊗_𝕜 Λ` of `M = gradedMatrixComplex e D`, then `δ` has
at least as many generators as the total dimension of the homology of `M` over `𝕜`, summed over
any finite set of degrees. -/
theorem sum_finrank_homology_le_card_of_homotopyEquiv (hN : Function.Injective N)
    (E : HomotopyEquiv (gradedMatrixComplex e₁ δ hδ hδδ)
      (gradedMatrixComplex e (D.map (algebraMap 𝕜 (NovikovSeries 𝕜 H N)))
        (gradedMatrix_degree_map hD (map_zero _)) (gradedMatrix_map_mul_map_eq_zero hDD _)))
    (S : Finset A) :
    ∑ a ∈ S, finrank 𝕜 ((gradedMatrixComplex e D hD hDD).homology a) ≤ Fintype.card ι₁ :=
  letI := (isField_iff.2 ⟨Field.toIsField 𝕜, hN⟩).toField
  TauCeti.sum_finrank_homology_le_card_of_homotopyEquiv_map (algebraMap 𝕜 _) E S

end TauCeti.NovikovSeries
