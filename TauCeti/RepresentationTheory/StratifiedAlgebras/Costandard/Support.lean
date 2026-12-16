/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.Envelope.Support
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Basic

/-!
# Costandards and composition factors

A finite-length submodule of the i-th ambient module lies in the costandard precisely
when its composition factors among the listed simples have labels at most i. For a
finite-length module supported in this sense, maps to the costandard detect the i-th
simple. The containment test uses injective envelopes of simples at excluded labels.
The Hom criterion needs an injective envelope at i, but only essential images of the
listed simples at excluded labels.

Dually, for projective covers of the listed simples, a supported finite-length module
has the i-th simple as a composition factor exactly when it receives a nonzero map
from the i-th standard quotient.

## References

* V. Dlab and C. M. Ringel, [The module theoretical approach to quasi-hereditary
  algebras](https://www.math.uni-bielefeld.de/~ringel/opus/good-d-r.pdf), §1,
  definition of costandards and the dual of Lemma 1.2(a).
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [LE I] {L E : I → ModuleCat.{v} R}
  (i : I) {ι : ∀ j, ¬j ≤ i → (L j ⟶ E j)}
  (hL : ∀ j, ¬j ≤ i → Simple (L j)) (hι : ∀ j hj, IsInjectiveEnvelope (ι j hj).hom)

include hL hι in
/-- A finite-length submodule of the ambient module lies in the costandard exactly when
all its composition factors among the listed simples have allowed labels. -/
theorem le_range_costandardι_iff_jordanHolderMultiplicity (p : Submodule R (E i))
    [IsNoetherian R p] [IsArtinian R p] :
    p ≤ LinearMap.range (costandardι E i).hom ↔
      ∀ j, jordanHolderMultiplicity R p (L j) ≠ 0 → j ≤ i := by
  simp only [costandardι_hom, Submodule.range_subtype]
  exact Set.le_cotraceFamily_iff_jordanHolderMultiplicity {j | j ≤ i} hL hι (E i) p

include hL hι in
/-- For a map to the ambient module it suffices to test the composition factors of its image.
Only that image needs to have finite length. -/
theorem existsUnique_comp_costandardι_iff_jordanHolderMultiplicity {M : ModuleCat.{v} R}
    (g : M ⟶ E i) [IsNoetherian R (LinearMap.range g.hom)]
    [IsArtinian R (LinearMap.range g.hom)] :
    (∃! f : M ⟶ costandard E i, f ≫ costandardι E i = g) ↔
      ∀ j, jordanHolderMultiplicity R (LinearMap.range g.hom) (L j) ≠ 0 → j ≤ i := by
  rw [← le_range_costandardι_iff_jordanHolderMultiplicity i hL hι, costandardι_hom,
    Submodule.range_subtype, ← cotraceι_eq_costandardι,
    Module.range_le_cotraceFamily_iff_existsUnique]

/-- A composition factor of the costandard cannot map nontrivially to an excluded
injective. Only the target at the tested label needs to be injective. -/
theorem le_of_jordanHolderMultiplicity_costandard_ne_zero {j : I} [Injective (E j)]
    {S : ModuleCat.{v} R} {e : S ⟶ E j} (he : e ≠ 0)
    [IsNoetherian R (costandard E i)] [IsArtinian R (costandard E i)]
    (h : jordanHolderMultiplicity R (costandard E i) S ≠ 0) : j ≤ i := by
  have := Module.injective_module_of_injective_object R (E j)
  have he' : e.hom ≠ 0 := fun h ↦ he (ModuleCat.hom_ext h)
  obtain ⟨f, hf⟩ := exists_ne_zero_of_jordanHolderMultiplicity_ne_zero he' h
  by_contra hji
  exact hf (congrArg ModuleCat.Hom.hom (costandard_hom_eq_zero E i j hji (ModuleCat.ofHom f)))

/-- A nonzero map to a costandard detects a composition factor even without a support
hypothesis on the source. -/
theorem jordanHolderMultiplicity_ne_zero_of_costandard_hom_ne_zero
    {S M : ModuleCat.{v} R} [Simple S] {e : S ⟶ E i} (he : IsEssential (LinearMap.range e.hom))
    [IsNoetherian R M] [IsArtinian R M] {f : M ⟶ costandard E i} (hf : f ≠ 0) :
    jordanHolderMultiplicity R M S ≠ 0 := by
  apply he.jordanHolderMultiplicity_ne_zero_of_ne_zero (f := (f ≫ costandardι E i).hom)
  exact fun h ↦ hf (Limits.zero_of_comp_mono (costandardι E i) (ModuleCat.hom_ext h))

include hL in
/-- On the lower support category, a finite-length module maps nontrivially to the
costandard exactly when the simple at its label occurs as a composition factor.
At excluded labels, the images of the listed simples need only be essential. -/
theorem jordanHolderMultiplicity_ne_zero_iff_exists_costandard_hom_ne_zero
    (hess : ∀ j hj, IsEssential (LinearMap.range (ι j hj).hom)) [Simple (L i)]
    {u : L i ⟶ E i} (hu : IsInjectiveEnvelope u.hom)
    {M : ModuleCat.{v} R} [IsNoetherian R M] [IsArtinian R M]
    (hM : ∀ j, jordanHolderMultiplicity R M (L j) ≠ 0 → j ≤ i) :
    jordanHolderMultiplicity R M (L i) ≠ 0 ↔ ∃ f : M ⟶ costandard E i, f ≠ 0 := by
  have h : ∀ j, ¬j ≤ i → ∀ f : M ⟶ E j, f = 0 := by
    intro j hj f
    have := hL j hj
    by_contra hf
    have hf' : f.hom ≠ 0 := fun hz ↦ hf (ModuleCat.hom_ext hz)
    exact hj (hM j ((hess j hj).jordanHolderMultiplicity_ne_zero_of_ne_zero hf'))
  rw [hu.jordanHolderMultiplicity_ne_zero_iff_exists_ne_zero]
  let e := (costandardHomEquiv E i M h).trans ModuleCat.homAddEquiv
  exact e.symm.toEquiv.exists_congr fun _ ↦ e.symm.map_ne_zero_iff.symm

end TauCeti.StratifiedAlgebras
