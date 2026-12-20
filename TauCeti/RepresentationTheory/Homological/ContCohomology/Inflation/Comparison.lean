/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ComparisonDegreeTwo
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyIso
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic

/-!
# Explicit inflation is canonical inflation

For a normal subgroup `N` of a topological group `G` and a discrete `G`-module `M`, inflation
exists twice. On the explicit low-degree complex it is `TauCeti.ContCohomology.explicitInfl0`,
`explicitInfl1` and `explicitInfl2`: pullback along `G → G ⧸ N` paired with the inclusion
`M ^ N ↪ M`. On Mathlib's continuous cohomology it is `TauCeti.ContinuousCohomology.infl`, whose
source is the cohomology of the canonical `N`-invariants `TopRep.quotientToInvariants X N` of
`X = ofDiscreteModule ℤ G M`. The coefficient dictionary `TauCeti.ofDiscreteModuleQuotient`
identifies the explicit fixed-point module `M ^ N`, as a discrete `G ⧸ N`-module, with those
canonical invariants.

This file proves that the comparison isomorphisms between the explicit and the canonical models
carry the first inflation to the second in degree `0`, and in degrees `1` and `2` when `G` is
compact and its action on `M` is continuous. The input is a single
identity of coefficient morphisms, `ofDiscreteModulePair_quotientMk_subtype`: the canonical
inflation pair, read through the dictionary, is the compatible pair of explicit inflation. It
turns canonical inflation after the dictionary into a single compatible-pair pullback in every
degree (`coeffMap_ofDiscreteModuleQuotient_comp_infl`), and the naturality of each low-degree
comparison in compatible pairs then gives the transport squares.

## Main results

* `TauCeti.ContCohomology.coeffMap_ofDiscreteModuleQuotient_comp_infl`: in every degree, canonical
  inflation after the dictionary morphism is the pullback along the explicit inflation pair.
* `TauCeti.ContCohomology.explicitH0Iso_infl`, `explicitIso_infl` and `explicitIso_infl2`: the
  comparison isomorphisms in degrees `0`, `1` and `2` carry explicit inflation to canonical
  inflation.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. I, §2 for the
  comparison of inhomogeneous and homogeneous cochains, and Ch. I, §5 for inflation.
-/

public section

open CategoryTheory

namespace TauCeti.ContCohomology

universe u

variable (G M : Type u) [Group G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
  (N : Subgroup G) [N.Normal]

/-- **The inflation pair through the dictionary.** Composing the dictionary morphism
`M ^ N ⟶ (ofDiscreteModule ℤ G M)ᴺ` with the inclusion of the canonical invariants gives the
compatible pair of explicit inflation: the quotient map `G → G ⧸ N` with the inclusion
`M ^ N ↪ M`. -/
theorem ofDiscreteModulePair_quotientMk_subtype :
    ofDiscreteModulePair (Subgroup.quotientMkContinuousMonoidHom N : G →* G ⧸ N)
        (FixedPoints.addSubgroup N M).subtype.toIntLinearMap
        N.fixedPoints_subtype_quotientMk_smul =
      (TopRep.resFunctor (Subgroup.quotientMkContinuousMonoidHom N : G →* G ⧸ N)).map
          (ofDiscreteModuleQuotient G M N) ≫
        eqToHom (congrArg (fun ψ =>
          TopRep.res ψ (TopRep.quotientToInvariants (ofDiscreteModule ℤ G M) N))
            (Subgroup.coe_quotientMkContinuousMonoidHom N)) ≫
        TopRep.quotientToInvariantsι (ofDiscreteModule ℤ G M) N := by
  apply ofDiscreteModulePair_eq_of_hom_apply
  intro m
  -- Evaluate the bundled composite on the underlying linear maps so the public eqToHom
  -- computation lemma can remove the transport between the two restriction objects.
  change (TopRep.quotientToInvariantsι (ofDiscreteModule ℤ G M) N).hom
      ((eqToHom (congrArg (fun ψ =>
        TopRep.res ψ (TopRep.quotientToInvariants (ofDiscreteModule ℤ G M) N))
          (Subgroup.coe_quotientMkContinuousMonoidHom N))).hom
            ((ofDiscreteModuleQuotient G M N).hom m)) = _
  rw [TopRep.eqToHom_hom_apply]
  simp only [cast_eq]
  -- The transport is now gone. Express the dictionary value in the module carrier so
  -- ofDiscreteModuleQuotient_apply matches, without unfolding the quotient construction.
  change ((ofDiscreteModuleQuotient G M N m).val : M) = (m : M)
  exact ofDiscreteModuleQuotient_apply G M N m

variable [IsTopologicalGroup G]

/-- **Canonical inflation on the dictionary.** In every degree, the canonical inflation map of
`ofDiscreteModule ℤ G M`, precomposed with the coefficient map of the dictionary morphism
`ofDiscreteModuleQuotient`, is the pullback along the compatible pair of explicit inflation. -/
theorem coeffMap_ofDiscreteModuleQuotient_comp_infl (n : ℕ) :
    -- Universes pinned at `.{0, u, u}`, the levels the statement elaborates to: otherwise the
    -- third level of each constant stays open as `max u ?w`, and the unifier unfolds the
    -- cohomology objects to compare the two sides (7.5 s).
    (continuousCohomologyFunctor.{0, u, u} _ _ n).map (ofDiscreteModuleQuotient G M N) ≫
        TauCeti.ContinuousCohomology.infl.{0, u, u} N (ofDiscreteModule ℤ G M) n =
      _root_.ContinuousCohomology.resMap.{0, u, u} (Subgroup.quotientMkContinuousMonoidHom N)
        (ofDiscreteModulePair (Subgroup.quotientMkContinuousMonoidHom N : G →* G ⧸ N)
          (FixedPoints.addSubgroup N M).subtype.toIntLinearMap
          N.fixedPoints_subtype_quotientMk_smul) n := by
  rw [continuousCohomologyFunctor_map, TauCeti.ContinuousCohomology.infl_def,
    ofDiscreteModulePair_quotientMk_subtype]
  refine (_root_.ContinuousCohomology.resMap_comp
    (X := ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N M))
    (Y := TopRep.quotientToInvariants (ofDiscreteModule ℤ G M) N) (Z := ofDiscreteModule ℤ G M)
    (ContinuousMonoidHom.id (G ⧸ N)) (Subgroup.quotientMkContinuousMonoidHom N)
    (ofDiscreteModuleQuotient G M N)
    (eqToHom (congrArg (fun ψ =>
      TopRep.res ψ (TopRep.quotientToInvariants (ofDiscreteModule ℤ G M) N))
        (Subgroup.coe_quotientMkContinuousMonoidHom N)) ≫
      TopRep.quotientToInvariantsι (ofDiscreteModule ℤ G M) N) n).symm.trans ?_
  -- `resMap_comp` produces the identity composed with the quotient projection.
  -- This is the projection itself by `rfl`.
  exact TauCeti.ContinuousCohomology.map_congr rfl HEq.rfl n

/-- Reassociated form of `coeffMap_ofDiscreteModuleQuotient_comp_infl`, stated by hand since
`@[reassoc]` would unfold the coefficient maps. -/
theorem coeffMap_ofDiscreteModuleQuotient_comp_infl_assoc (n : ℕ) {Z} (h : _ ⟶ Z) :
    -- Universes pinned at `.{0, u, u}`, the levels the statement elaborates to: otherwise the
    -- third level of each constant stays open as `max u ?w`, and the unifier unfolds the
    -- cohomology objects to compare the two sides (7.5 s).
    (continuousCohomologyFunctor.{0, u, u} _ _ n).map (ofDiscreteModuleQuotient G M N) ≫
        TauCeti.ContinuousCohomology.infl.{0, u, u} N (ofDiscreteModule ℤ G M) n ≫ h =
      _root_.ContinuousCohomology.resMap.{0, u, u} (Subgroup.quotientMkContinuousMonoidHom N)
        (ofDiscreteModulePair (Subgroup.quotientMkContinuousMonoidHom N : G →* G ⧸ N)
          (FixedPoints.addSubgroup N M).subtype.toIntLinearMap
          N.fixedPoints_subtype_quotientMk_smul) n ≫ h := by
  rw [← Category.assoc, coeffMap_ofDiscreteModuleQuotient_comp_infl]

-- The three transport lemmas below state their left-hand sides through `dsimp% only` (#8315):
-- the carriers of the cohomology objects are indexed unreduced, as projections of the
-- `TopModuleCat` and `ModuleCat` structure literals, while `simp` reduces those projections
-- before it looks a term up, so the plain form is never found. `infl` and the coefficient maps
-- are pinned at `.{0, u, u}`, the levels they elaborate to: otherwise their third level stays open
-- as
-- `max u ?w`, and the unifier unfolds the cohomology objects to compare them (3 s each).
/-- **Transport of inflation in degree zero.** The degree-zero comparison carries explicit
inflation to canonical inflation, read through the dictionary morphism
`ofDiscreteModuleQuotient`. -/
@[simp↓]
theorem explicitH0Iso_infl
    (x : H0 (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    (dsimp% only (TauCeti.ContinuousCohomology.infl.{0, u, u} N (ofDiscreteModule ℤ G M) 0
        ((continuousCohomologyFunctor.{0, u, u} _ _ 0).map (ofDiscreteModuleQuotient G M N)
          ((explicitH0IsoContinuousCohomology (G ⧸ N) (FixedPoints.addSubgroup N M)).hom x)))) =
      (explicitH0IsoContinuousCohomology G M).hom (explicitInfl0 G M N x) := by
  rw [← ConcreteCategory.comp_apply, coeffMap_ofDiscreteModuleQuotient_comp_infl,
    explicitInfl0_eq_explicitMap0]
  simpa only [Subgroup.coe_quotientMkContinuousMonoidHom] using
    (explicitH0Iso_map (G ⧸ N) (FixedPoints.addSubgroup N M) G M
      (Subgroup.quotientMkContinuousMonoidHom N) (FixedPoints.addSubgroup N M).subtype
      N.fixedPoints_subtype_quotientMk_smul x)

variable [ContinuousSMul G M] [CompactSpace G]

/-- **Transport of inflation in degree one.** The degree-one comparison carries explicit
inflation to canonical inflation, read through the dictionary morphism
`ofDiscreteModuleQuotient`. -/
@[simp↓]
theorem explicitIso_infl
    (x : DiscreteH1 (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    (dsimp% only (TauCeti.ContinuousCohomology.infl.{0, u, u} N (ofDiscreteModule ℤ G M) 1
        ((continuousCohomologyFunctor.{0, u, u} _ _ 1).map (ofDiscreteModuleQuotient G M N)
          ((explicitH1IsoContinuousCohomology (G ⧸ N) (FixedPoints.addSubgroup N M)).hom x)))) =
      (explicitH1IsoContinuousCohomology G M).hom
        ((discreteH1Equiv G M).symm
          (explicitInfl1 G M N (discreteH1Equiv (G ⧸ N) (FixedPoints.addSubgroup N M) x))) := by
  rw [← ConcreteCategory.comp_apply, coeffMap_ofDiscreteModuleQuotient_comp_infl,
    explicitInfl1_eq_explicitMap1]
  exact explicitIso_map (G ⧸ N) (FixedPoints.addSubgroup N M) G M
    (Subgroup.quotientMkContinuousMonoidHom N) (FixedPoints.addSubgroup N M).subtype
    N.fixedPoints_subtype_quotientMk_smul x

/-- **Transport of inflation in degree two.** The degree-two comparison carries explicit
inflation to canonical inflation, read through the dictionary morphism
`ofDiscreteModuleQuotient`. -/
@[simp↓]
theorem explicitIso_infl2
    (x : DiscreteH2 (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    (dsimp% only (TauCeti.ContinuousCohomology.infl.{0, u, u} N (ofDiscreteModule ℤ G M) 2
        ((continuousCohomologyFunctor.{0, u, u} _ _ 2).map (ofDiscreteModuleQuotient G M N)
          ((explicitH2IsoContinuousCohomology (G ⧸ N) (FixedPoints.addSubgroup N M)).hom x)))) =
      (explicitH2IsoContinuousCohomology G M).hom
        ((discreteH2Equiv G M).symm
          (explicitInfl2 G M N (discreteH2Equiv (G ⧸ N) (FixedPoints.addSubgroup N M) x))) := by
  rw [← ConcreteCategory.comp_apply, coeffMap_ofDiscreteModuleQuotient_comp_infl,
    explicitInfl2_eq_explicitMap2]
  exact explicitIso_map2 (G ⧸ N) (FixedPoints.addSubgroup N M) G M
    (Subgroup.quotientMkContinuousMonoidHom N) (FixedPoints.addSubgroup N M).subtype
    N.fixedPoints_subtype_quotientMk_smul x

end TauCeti.ContCohomology
