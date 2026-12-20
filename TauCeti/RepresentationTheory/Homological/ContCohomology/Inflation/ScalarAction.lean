/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Comparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ScalarAction

/-!
# Inflation is `R`-linear

For a normal subgroup `N` of a topological group `G` and a discrete `G`-module `M` that is a
module over a semiring `R` whose scalars commute with the action of `G`, the invariants `M ^ N` are
an `R`-module as well (`TauCeti.moduleFixedPointsAddSubgroup`), and both `Hⁿ(G ⧸ N, M ^ N)` and
`Hⁿ(G, M)` carry the action `TauCeti.ContinuousCohomology.instModuleOfDiscreteModule` of `R`. This
file shows that inflation between them commutes with these actions.

## Main results

* `TauCeti.ContinuousCohomology.infl_coeffMap_ofDiscreteModuleQuotient_smul`: inflation
  `Hⁿ(G ⧸ N, M ^ N) ⟶ Hⁿ(G, M)`, read through the coefficient dictionary
  `TauCeti.ofDiscreteModuleQuotient`, is `R`-linear.

## References

It builds on the existing Tau Ceti files
`TauCeti.RepresentationTheory.Homological.ContCohomology.ScalarAction` (the `R`-module structure
and the `R`-linearity of maps of compatible pairs) and
`TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Comparison` (inflation read
through the coefficient dictionary as the map of a compatible pair).
-/

public section

open CategoryTheory

namespace TauCeti

namespace ContinuousCohomology

open _root_.ContinuousCohomology

universe v w

variable {R : Type w} [Semiring R] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {M : Type v} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction G M] [SMulCommClass G R M] (N : Subgroup G) [N.Normal]

/-- **Inflation is `R`-linear.** Inflation `Hⁿ(G ⧸ N, M ^ N) ⟶ Hⁿ(G, M)`, read through the
coefficient dictionary `ofDiscreteModuleQuotient` between `M ^ N` and the canonical
`N`-invariants of `M`, commutes with the actions of `R`. The scalars act on `M ^ N` as on `M`
(`TauCeti.moduleFixedPointsAddSubgroup`). -/
theorem infl_coeffMap_ofDiscreteModuleQuotient_smul (n : ℕ) (r : R)
    (x : continuousCohomology n (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N M))) :
    infl N (ofDiscreteModule ℤ G M) n
        ((continuousCohomologyFunctor _ _ n).map (ofDiscreteModuleQuotient G M N) (r • x)) =
      r • infl N (ofDiscreteModule ℤ G M) n
          ((continuousCohomologyFunctor _ _ n).map (ofDiscreteModuleQuotient G M N) x) := by
  -- Read through the dictionary, inflation is the map of the compatible pair of `G → G ⧸ N` and
  -- the inclusion `M ^ N ↪ M`, which is the `R`-linear `fixedPointsLinearSubtype R`.
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ContCohomology.coeffMap_ofDiscreteModuleQuotient_comp_infl]
  simpa only [toAddMonoidHom_fixedPointsLinearSubtype] using
    map_ofDiscreteModulePair_smul (Subgroup.quotientMkContinuousMonoidHom N)
      (fixedPointsLinearSubtype R) (fun g m ↦ by
        simpa only [fixedPointsLinearSubtype_apply, AddSubgroup.coe_subtype] using
          N.fixedPoints_subtype_quotientMk_smul g m)
      n r x

end ContinuousCohomology

end TauCeti
