/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Comparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.AllDegrees

/-!
# The two Shapiro maps agree on compact groups

For a compact group `G`, a subgroup `U` and a smooth discrete `U`-representation `A`, there are two
Shapiro maps out of the cohomology of a module coinduced from `U` to `G`:

* the locally constant one, `TauCeti.ContinuousCohomology.shapiroMapTopRep`, on
  `TauCeti.coindTopRep R G U A`: restriction to `U` followed by evaluation at `1`
  (`TauCeti.coindCounit`); it is an isomorphism for a closed subgroup of a profinite group
  (`TauCeti.ContinuousCohomology.shapiroIsoTopRep`);
* the continuous-coinduction one, `ContinuousCohomology.resMap ι (TopRep.coindEvalOne ι A.obj)`
  for the inclusion `ι : U → G`, on Mathlib's `TopRep.coind ι A.obj`; it is an isomorphism for a
  subgroup of a locally compact group whose quotient map admits a continuous section
  (`TauCeti.ContinuousCohomology.coindShapiroIso`).

The coefficient isomorphism `TauCeti.coindTopRepIsoCoind` between the two coinduced modules carries
one counit to the other (`TauCeti.coindTopRepIsoCoind_hom_comp_coindEvalOne`). Consequently, in
every degree, the locally constant Shapiro map is the coefficient isomorphism followed by the
continuous-coinduction Shapiro map. For a closed subgroup of a profinite group, where both maps are
isomorphisms, the forward map of `coindShapiroIso` is therefore the inverse coefficient isomorphism
followed by the forward map of `shapiroIsoTopRep`.

The argument follows
`TauCeti.ContinuousCohomology.coeffMap_topologicalCoindIsoAlgebraic_comp_algebraicShapiroMap` in
`TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.Algebraic`, which compares the
locally constant Shapiro map with the one of algebraic coinduction in the same way.

## Main results

* `TauCeti.ContinuousCohomology.coeffMap_coindTopRepIsoCoind_hom_comp_resMap_coindEvalOne`: the
  locally constant Shapiro map `shapiroMapTopRep` is the coefficient isomorphism followed by the
  continuous-coinduction Shapiro map `ContinuousCohomology.resMap ι (TopRep.coindEvalOne ι A.obj)`;
  `TauCeti.ContinuousCohomology.resMap_coindEvalOne_eq_coeffMap_inv_comp_shapiroMapTopRep` is the
  same statement solved for the continuous-coinduction Shapiro map.

## References

* P. Fust, *Continuous group cohomology and Ext-groups*, Münster J. Math. 15 (2022), 279–304,
  Lemma 2.1.
-/

public section

open CategoryTheory

/-! ### Comparison of the Shapiro maps -/

namespace TauCeti.ContinuousCohomology

universe u v

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (U : Subgroup G) (A : SmoothDiscreteTopRep.{u, v, v} R U)

/-- **The two Shapiro maps agree in every degree**: the locally constant Shapiro map
`shapiroMapTopRep` is the coefficient isomorphism `coindTopRepIsoCoind` followed by the Shapiro map
of continuous coinduction, `ContinuousCohomology.resMap ι (TopRep.coindEvalOne ι A.obj)` for the
inclusion `ι : U → G`. -/
theorem coeffMap_coindTopRepIsoCoind_hom_comp_resMap_coindEvalOne (n : ℕ) :
    (continuousCohomologyFunctor _ _ n).map (coindTopRepIsoCoind U A).hom ≫
      _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.subgroupSubtype U)
        (TopRep.coindEvalOne (ContinuousMonoidHom.subgroupSubtype U) A.obj) n =
      shapiroMapTopRep U A n := by
  have h := map_comp_coeffMap (ContinuousMonoidHom.subgroupSubtype U)
    (TopRep.ofHom (coindCounit R G U A))
    (TopRep.coindEvalOne (ContinuousMonoidHom.subgroupSubtype U) A.obj)
    (coindTopRepIsoCoind U A).hom (𝟙 A.obj)
    ((coindTopRepIsoCoind_hom_comp_coindEvalOne U A).trans (Category.comp_id _).symm) n
  rw [shapiroMapTopRep_def]
  exact h.symm.trans ((congrArg (_ ≫ ·) ((continuousCohomologyFunctor _ _ n).map_id _)).trans
    (Category.comp_id _))

/-- Reassociated form of `coeffMap_coindTopRepIsoCoind_hom_comp_resMap_coindEvalOne`, stated by hand
since `@[reassoc]` would unfold the coefficient maps. -/
theorem coeffMap_coindTopRepIsoCoind_hom_comp_resMap_coindEvalOne_assoc (n : ℕ) {Z} (h : _ ⟶ Z) :
    (continuousCohomologyFunctor _ _ n).map (coindTopRepIsoCoind U A).hom ≫
      _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.subgroupSubtype U)
        (TopRep.coindEvalOne (ContinuousMonoidHom.subgroupSubtype U) A.obj) n ≫ h =
      shapiroMapTopRep U A n ≫ h := by
  rw [← Category.assoc, coeffMap_coindTopRepIsoCoind_hom_comp_resMap_coindEvalOne]

/-- The Shapiro map of continuous coinduction is the inverse coefficient isomorphism
`coindTopRepIsoCoind` followed by the locally constant Shapiro map `shapiroMapTopRep`. -/
theorem resMap_coindEvalOne_eq_coeffMap_inv_comp_shapiroMapTopRep (n : ℕ) :
    _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.subgroupSubtype U)
        (TopRep.coindEvalOne (ContinuousMonoidHom.subgroupSubtype U) A.obj) n =
      (continuousCohomologyFunctor _ _ n).map (coindTopRepIsoCoind U A).inv ≫
        shapiroMapTopRep U A n :=
  (Iso.eq_inv_comp ((continuousCohomologyFunctor _ _ n).mapIso (coindTopRepIsoCoind U A))).2
    (coeffMap_coindTopRepIsoCoind_hom_comp_resMap_coindEvalOne U A n)

end TauCeti.ContinuousCohomology
