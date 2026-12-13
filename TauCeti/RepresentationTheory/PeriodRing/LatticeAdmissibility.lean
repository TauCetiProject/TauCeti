/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.BaseChange
public import TauCeti.RepresentationTheory.PeriodRing.EndomorphismComparison

/-!
# Lattice spanning and dimension criteria for period admissibility

For a scalar tower `R → F → B` (such as `ℤ_p → ℚ_p → B_max`), an `R`-representation `ρT` on a
lattice `T`, and an `F`-representation `ρV` on `V` equipped with an equivariant rationalization
equivalence `(ρT.baseChange F).Equiv ρV`, this file combines scalar-tower cancellation
(`PeriodRing.BaseChange`) with `EndomorphismComparison` and Fontaine's dimension criterion
(`periodComparison_bijective_iff`) to obtain lattice-form `B`-spanning and `finrank` criteria for
`B₀`-admissibility of `V`, under two-way `G`-equivariant maps or a range-factoring endomorphism
(`B_cris ↪ B_max` and Frobenius).

## Main results

* `Representation.periodComparison_bijective_iff_span_eq_top_of_algHom_of_equiv_baseChange`:
  for regular `B₀` linked to `B` by two-way `G`-equivariant `F`-algebra maps,
  `ρV.periodComparison B₀ E₀` is bijective iff `ρT.periodInvariants B E` spans `B ⊗[R] T`.
* `Representation.periodComparison_bijective_iff_span_eq_top_of_range_subset_of_equiv_baseChange`:
  same under an injective `G`-equivariant `ι : B₀ →ₐ[F] B` and a `G`-equivariant
  `φ : B →ₐ[F] B` with `Set.range φ ⊆ Set.range ι`.
* `Representation.finrank_periodInvariants_eq_iff_span_eq_top_of_range_subset_of_equiv_baseChange`:
  finite-dimensional `finrank` version of the range-factoring lattice spanning criterion.

## Provenance

Original formalization with no external formal source; formalizes the lattice spanning and
dimension criteria for admissibility (abstracting Caruso, Theorem 4.3.6).

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
* X. Caruso, *An introduction to p-adic period rings* (2019), Theorem 4.3.6.
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

section SpanCriterion

variable {R F G B₀ B T V : Type*} [CommSemiring R] [Field F] [Algebra R F]
  [CommRing B₀] [Algebra F B₀] [CommRing B] [Algebra R B] [Algebra F B] [IsScalarTower R F B]
  [AddCommMonoid T] [Module R T] [AddCommGroup V] [Module F V]
  {E₀ : Type*} (E : Type*) [Field E₀] [Algebra E₀ B₀] [SMulCommClass F E₀ B₀]
  [CommSemiring E] [Algebra E B] [SMulCommClass R E B] [SMulCommClass F E B]

section Monoid

variable [Monoid G] [MulSemiringAction G B₀] [SMulCommClass G F B₀] [SMulCommClass G E₀ B₀]
  [MulSemiringAction G B] [SMulCommClass G R B] [SMulCommClass G F B] [SMulCommClass G E B]

/-- Lattice spanning criterion under two-way `G`-equivariant maps: if `(ρT.baseChange F).Equiv ρV`,
then `ρV.periodComparison B₀ E₀` is bijective iff `ρT.periodInvariants B E` spans `B ⊗[R] T`. -/
theorem periodComparison_bijective_iff_span_eq_top_of_algHom_of_equiv_baseChange
    (ι : B₀ →ₐ[F] B) (hι : ∀ (g : G) (b₀ : B₀), g • ι b₀ = ι (g • b₀))
    (h₀ : TauCeti.IsRegularPeriodRing F E₀ G B₀)
    (ψ : B →ₐ[F] B₀) (hψ : ∀ (g : G) (b : B), g • ψ b = ψ (g • b))
    {ρT : Representation R G T} {ρV : Representation F G V} (e : (ρT.baseChange F).Equiv ρV) :
    Function.Bijective (ρV.periodComparison B₀ E₀) ↔
      Submodule.span B (ρT.periodInvariants B E : Set (B ⊗[R] T)) = ⊤ :=
  (periodComparison_bijective_iff_of_equiv B₀ E₀ e).symm.trans <|
    (periodComparison_bijective_iff_surjective_of_algHom (ρT.baseChange F) ι hι E h₀ ψ hψ).trans
      (periodComparison_baseChange_surjective_iff_span_eq_top_of_isScalarTower F B E ρT)

/-- Lattice spanning criterion under a range-factoring endomorphism `φ : B →ₐ[F] B`: if
`(ρT.baseChange F).Equiv ρV`, then `ρV.periodComparison B₀ E₀` is bijective iff
`ρT.periodInvariants B E` spans `B ⊗[R] T` over `B`. -/
theorem periodComparison_bijective_iff_span_eq_top_of_range_subset_of_equiv_baseChange
    (ι : B₀ →ₐ[F] B) (hι_inj : Function.Injective ι)
    (hι : ∀ (g : G) (b₀ : B₀), g • ι b₀ = ι (g • b₀))
    (φ : B →ₐ[F] B) (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
    (hrange : Set.range φ ⊆ Set.range ι) (h₀ : TauCeti.IsRegularPeriodRing F E₀ G B₀)
    {ρT : Representation R G T} {ρV : Representation F G V} (e : (ρT.baseChange F).Equiv ρV) :
    Function.Bijective (ρV.periodComparison B₀ E₀) ↔
      Submodule.span B (ρT.periodInvariants B E : Set (B ⊗[R] T)) = ⊤ :=
  (periodComparison_bijective_iff_of_equiv B₀ E₀ e).symm.trans <|
    (periodComparison_bijective_iff_surjective_of_range_subset ι hι_inj hι φ hφ hrange
      (ρT.baseChange F) E₀ E h₀).trans
      (periodComparison_baseChange_surjective_iff_span_eq_top_of_isScalarTower F B E ρT)

end Monoid

section Finrank

variable [Group G] [MulSemiringAction G B₀] [SMulCommClass G F B₀] [SMulCommClass G E₀ B₀]
  [MulSemiringAction G B] [SMulCommClass G R B] [SMulCommClass G F B] [SMulCommClass G E B]
  [FiniteDimensional F V]

/-- Finite-dimensional lattice spanning criterion under a range-factoring endomorphism
`φ : B →ₐ[F] B`: if `(ρT.baseChange F).Equiv ρV`, then `dim_{E₀} D_{B₀}(V) = dim_F V` iff
`ρT.periodInvariants B E` spans `B ⊗[R] T` over `B`. -/
theorem finrank_periodInvariants_eq_iff_span_eq_top_of_range_subset_of_equiv_baseChange
    (ι : B₀ →ₐ[F] B) (hι_inj : Function.Injective ι)
    (hι : ∀ (g : G) (b₀ : B₀), g • ι b₀ = ι (g • b₀))
    (φ : B →ₐ[F] B) (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
    (hrange : Set.range φ ⊆ Set.range ι) (h₀ : TauCeti.IsRegularPeriodRing F E₀ G B₀)
    {ρT : Representation R G T} {ρV : Representation F G V} (e : (ρT.baseChange F).Equiv ρV) :
    finrank E₀ (ρV.periodInvariants B₀ E₀) = finrank F V ↔
      Submodule.span B (ρT.periodInvariants B E : Set (B ⊗[R] T)) = ⊤ :=
  (ρV.periodComparison_bijective_iff h₀).symm.trans
    (periodComparison_bijective_iff_span_eq_top_of_range_subset_of_equiv_baseChange E ι hι_inj hι
      φ hφ hrange h₀ e)

end Finrank

end SpanCriterion

end Representation
