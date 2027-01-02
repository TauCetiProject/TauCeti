/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Affinoid.Subdomain.Rational.Basic
public import TauCeti.RingTheory.Dagger.DaggerAlgebra.RationalLocalization
public import TauCeti.RingTheory.Dagger.DaggerAlgebra.Subdomain.Basic

/-!
# Rational domains are affinoid subdomains of dagger algebras

Let `A` be a dagger algebra over a complete nontrivially normed ultrametric field `K`, and let
`g, f₁, …, fₘ` generate the unit ideal of `A`. The rational domain

`R(f/g) = {x ∈ Sp A : |g(x)| ≠ 0, |fᵢ(x)| ≤ |g(x)| for all i}`

(`TauCeti.rationalDomain K g f`) is represented, as an affinoid subdomain among dagger algebras
(`TauCeti.Dagger.IsDaggerSubdomainMap`), by the structure map `A → A⟨f/g⟩†` into the rational
localisation. Consequently the contraction `Sp A⟨f/g⟩† → Sp A` is a bijection onto `R(f/g)`
(`TauCeti.Dagger.IsDaggerSubdomainMap.maximalSpectrumEquiv`): every point of `R(f/g)` is a
classical point of `A⟨f/g⟩†`, and only one lies over it.

The universal property is the pointwise one of
`TauCeti.Dagger.RationalLocalization.existsUnique_algHom_iff_forall_pointNorm_le`, rewritten with
`TauCeti.pointNorm_maximalSpectrumComap`. The condition `|g(x)| ≠ 0` in `R(f/g)` is
automatic on the image of a map into a dagger algebra satisfying the inequalities, since
`g, f₁, …, fₘ` have no common zero, and on `Sp A⟨f/g⟩†` it holds because `g` becomes a unit.

## Main results

* `TauCeti.Dagger.RationalLocalization.maximalSpectrumComap_mem_rationalDomain`: every classical
  point of `A⟨f/g⟩†` lies over `R(f/g)`.
* `TauCeti.Dagger.RationalLocalization.isDaggerSubdomainMap`: `A → A⟨f/g⟩†` represents `R(f/g)`.

## References

* E. Grosse-Klönne, *Rigid analytic spaces with overconvergent structure sheaf*,
  J. reine angew. Math. 519 (2000), §1.18 and §2.1.
-/

public section

namespace TauCeti.Dagger.RationalLocalization

section Points

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [CommRing A] [Algebra K A] [IsDaggerAlgebra K A] {m : ℕ} {g : A} {f : Fin m → A}

/-- **The classical points of `A⟨f/g⟩†` lie over the rational domain** `R(f/g)`, when
`g, f₁, …, fₘ` generate the unit ideal of `A`. -/
theorem maximalSpectrumComap_mem_rationalDomain (h : Ideal.span (insert g (Set.range f)) = ⊤)
    (x : MaximalSpectrum (RationalLocalization K g f)) :
    (of K g f).maximalSpectrumComap x ∈ rationalDomain K g f := by
  simp only [mem_rationalDomain, pointNorm_maximalSpectrumComap]
  exact ⟨(isUnit_iff_forall_pointNorm_ne_zero (K := K)).mp (isUnit_of h) x, pointNorm_of_le x⟩

end Points

universe u

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A] [IsDaggerAlgebra K A] {m : ℕ} {g : A} {f : Fin m → A}

/-- **Rational domains are affinoid subdomains.** When `g, f₁, …, fₘ` generate the unit ideal of a
dagger algebra `A`, the structure map `A → A⟨f/g⟩†` represents the rational domain `R(f/g)` among
dagger algebras. In particular `Sp A⟨f/g⟩† → Sp A` is injective with image `R(f/g)`
(`TauCeti.Dagger.IsDaggerSubdomainMap.maximalSpectrumEquiv`). -/
theorem isDaggerSubdomainMap (h : Ideal.span (insert g (Set.range f)) = ⊤) :
    IsDaggerSubdomainMap (of K g f) (rationalDomain K g f) where
  prop_target := inferInstance
  range_maximalSpectrumComap_subset :=
    Set.range_subset_iff.mpr (maximalSpectrumComap_mem_rationalDomain h)
  existsUnique_algHom _ ψ hψ := (existsUnique_algHom_iff_forall_pointNorm_le h ψ).mpr fun y i ↦ by
    simpa only [pointNorm_maximalSpectrumComap] using (mem_rationalDomain.mp (hψ ⟨y, rfl⟩)).2 i

end TauCeti.Dagger.RationalLocalization
