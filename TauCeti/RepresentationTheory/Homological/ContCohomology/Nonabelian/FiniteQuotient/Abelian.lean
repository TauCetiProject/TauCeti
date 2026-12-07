/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Colimit
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Abelian
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.FiniteQuotient.Basic

/-!
# Abelian coefficients in the nonabelian finite-quotient theory

Let `G` act on an additive commutative topological group `M`. Nonabelian `H¹` with coefficients
in `Multiplicative M` is the additive continuous `H¹(G, M)` (`TauCeti.NonabelianH1.additiveEquiv`).
This file shows that the nonabelian finite-quotient theory, applied to `Multiplicative M`,
is the additive one under this identification.

For a normal subgroup `N`, the `N`-fixed points of `Multiplicative M` are the `N`-fixed points of
`M` read multiplicatively, equivariantly for `G ⧸ N`. This identifies the cocycles and the
classes of a finite level:

* `TauCeti.NonabelianH1.Cocycle.quotientAdditiveEquiv N`:
  `Z¹(G ⧸ N, (Multiplicative M)ᴺ) ≃ Z¹(G ⧸ N, Mᴺ)`;
* `TauCeti.NonabelianH1.quotientAdditiveEquiv N`:
  `H¹(G ⧸ N, (Multiplicative M)ᴺ) ≃ H¹(G ⧸ N, Mᴺ)`.

Under these identifications

* nonabelian descent of a cocycle trivial on `N` is the additive descent
  `TauCeti.ContCohomology.descendZ1` (`TauCeti.NonabelianH1.Cocycle.quotientAdditiveEquiv_descend`);
* nonabelian inflation is the additive inflation `TauCeti.ContCohomology.explicitInfl1`
  (`TauCeti.NonabelianH1.additiveEquiv_infl`);
* for discrete `M` and open normal subgroups `V ≤ U`, nonabelian refinement is the additive
  transition `TauCeti.ContCohomology.explicitFiniteQuotientTransition1`
  (`TauCeti.NonabelianH1.quotientAdditiveEquiv_transition`).

Consequently the nonabelian finite-quotient diagram of `Multiplicative M` is the diagram of
underlying sets of the additive system `TauCeti.ContCohomology.explicitFiniteQuotientSystem1`
(`TauCeti.NonabelianH1.finiteQuotientDiagramAdditiveIso`), and the inflation cocones correspond
(`TauCeti.NonabelianH1.finiteQuotientCoconeAdditiveIso`). For compact `G` the nonabelian
colimit theorem therefore exhibits `H¹(G, M)` as the colimit of sets of the groups
`H¹(G ⧸ U, Mᵁ)` along the additive inflation maps
(`TauCeti.NonabelianH1.isColimitForgetExplicitFiniteQuotientCocone1`); no total
disconnectedness of `G` is needed for this.

## References

* M. Kim, *The motivic fundamental group of `P¹ ∖ {0, 1, ∞}` and the theorem of Siegel*,
  Invent. Math. **161** (2005), §1.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.2.2 and I.5.8.
-/

public section

open CategoryTheory CategoryTheory.Limits Multiplicative

namespace TauCeti.NonabelianH1

universe u v

variable {G : Type u} {M : Type v} [Group G] [TopologicalSpace G] [AddCommGroup M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]

section Level

variable (N : Subgroup G) [N.Normal]

omit [TopologicalSpace G] [TopologicalSpace M] [IsTopologicalAddGroup M] in
/-- Reading `N`-fixed points of `Multiplicative M` additively is equivariant for `G ⧸ N`. -/
theorem fixedPointsAdditiveEquiv_quotient_smul (q : G ⧸ N)
    (a : FixedPoints.subgroup N (Multiplicative M)) :
    fixedPointsAdditiveEquiv N M (q • a) = q • fixedPointsAdditiveEquiv N M a := by
  induction q using QuotientGroup.induction_on with | H g =>
  apply toAdd.injective
  apply Subtype.ext
  simp [coe_quotient_smul_fixedPoints_subgroup, coe_quotient_smul_fixedPoints_addSubgroup]

/-- The continuous cocycles of `G ⧸ N` with values in the `N`-fixed points of `Multiplicative M`,
read additively as the continuous `1`-cocycles with values in `Mᴺ`. -/
def Cocycle.quotientAdditiveEquiv :
    Cocycle (G ⧸ N) (FixedPoints.subgroup N (Multiplicative M)) ≃
      ContCohomology.Z1 (G ⧸ N) (FixedPoints.addSubgroup N M) :=
  (Cocycle.mapEquiv (fixedPointsAdditiveContinuousMulEquiv N M) fun q a ↦ by
    simpa using fixedPointsAdditiveEquiv_quotient_smul N q a).trans
    (Cocycle.additiveEquiv (G ⧸ N) (FixedPoints.addSubgroup N M))

@[simp]
theorem Cocycle.coe_quotientAdditiveEquiv_apply
    (f : Cocycle (G ⧸ N) (FixedPoints.subgroup N (Multiplicative M))) (q : G ⧸ N) :
    ((Cocycle.quotientAdditiveEquiv N f : G ⧸ N → FixedPoints.addSubgroup N M) q : M) =
      (f q : Multiplicative M).toAdd := by
  simp [Cocycle.quotientAdditiveEquiv]

@[simp]
theorem Cocycle.coe_quotientAdditiveEquiv_symm_apply
    (c : ContCohomology.Z1 (G ⧸ N) (FixedPoints.addSubgroup N M)) (q : G ⧸ N) :
    ((Cocycle.quotientAdditiveEquiv N).symm c q : Multiplicative M) =
      ofAdd ((c : G ⧸ N → FixedPoints.addSubgroup N M) q : M) := by
  simp [Cocycle.quotientAdditiveEquiv]

/-- **Descent commutes with the additive reading**: the nonabelian descent of a cocycle trivial on
`N`, read additively, is the additive descent of the additive reading of the cocycle. -/
theorem Cocycle.quotientAdditiveEquiv_descend (f : Cocycle G (Multiplicative M))
    (hf : ∀ n ∈ N, f n = 1) :
    Cocycle.quotientAdditiveEquiv N (f.descend N hf) =
      ContCohomology.descendZ1 (N := N) (Cocycle.additiveEquiv G M f)
        fun n ↦ by simp [hf n n.property] := by
  refine Subtype.ext (funext fun q ↦ ?_)
  induction q using QuotientGroup.induction_on with | H g =>
  exact Subtype.ext (by simp)

variable [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]

/-- Nonabelian `H¹` of `G ⧸ N` with coefficients in the `N`-fixed points of `Multiplicative M`
is the additive continuous `H¹(G ⧸ N, Mᴺ)`, as a pointed set. -/
def quotientAdditiveEquiv :
    NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N (Multiplicative M)) ≃
      ContCohomology.H1 (G ⧸ N) (FixedPoints.addSubgroup N M) :=
  (mapEquiv (fixedPointsAdditiveContinuousMulEquiv N M) fun q a ↦ by
    simpa using fixedPointsAdditiveEquiv_quotient_smul N q a).trans
    (additiveEquiv (G ⧸ N) (FixedPoints.addSubgroup N M))

@[simp]
theorem quotientAdditiveEquiv_mk
    (f : Cocycle (G ⧸ N) (FixedPoints.subgroup N (Multiplicative M))) :
    quotientAdditiveEquiv N (mk f) =
      ContCohomology.H1pi (G ⧸ N) (FixedPoints.addSubgroup N M)
        (Cocycle.quotientAdditiveEquiv N f) := by
  simp [quotientAdditiveEquiv, Cocycle.quotientAdditiveEquiv]

@[simp]
theorem quotientAdditiveEquiv_symm_coe
    (c : ContCohomology.Z1 (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    (quotientAdditiveEquiv N).symm (c : ContCohomology.H1 (G ⧸ N) (FixedPoints.addSubgroup N M)) =
      mk ((Cocycle.quotientAdditiveEquiv N).symm c) := by
  simp [quotientAdditiveEquiv, Cocycle.quotientAdditiveEquiv]

@[simp]
theorem quotientAdditiveEquiv_one :
    quotientAdditiveEquiv N (1 : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N (Multiplicative M))) =
      0 := by
  simp [quotientAdditiveEquiv]

@[simp]
theorem quotientAdditiveEquiv_symm_zero : (quotientAdditiveEquiv (M := M) N).symm 0 = 1 :=
  (quotientAdditiveEquiv N).symm_apply_eq.mpr (quotientAdditiveEquiv_one N).symm

/-- A class is the base point exactly when its additive reading is `0`. -/
@[simp]
theorem quotientAdditiveEquiv_eq_zero_iff
    {c : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N (Multiplicative M))} :
    quotientAdditiveEquiv N c = 0 ↔ c = 1 := by
  rw [← quotientAdditiveEquiv_one N, (quotientAdditiveEquiv N).apply_eq_iff_eq]

/-- **Inflation commutes with the additive reading**: nonabelian inflation from `G ⧸ N`, read
additively, is the additive inflation `ContCohomology.explicitInfl1`. -/
theorem additiveEquiv_infl [ContinuousSMul G M]
    (a : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N (Multiplicative M))) :
    additiveEquiv G M (infl N a) =
      ContCohomology.explicitInfl1 G M N (quotientAdditiveEquiv N a) := by
  induction a using induction_on with | mk f =>
  simp only [infl_mk, additiveEquiv_mk, quotientAdditiveEquiv_mk, ContCohomology.H1pi,
    QuotientAddGroup.mk'_apply, ContCohomology.explicitInfl1_mk]
  congr 1
  refine Subtype.ext (funext fun g ↦ ?_)
  simp [ContCohomology.cocyclesMap1_apply]

end Level

section FiniteQuotient

variable [IsTopologicalGroup G] [DiscreteTopology M]

/-- **Refinement commutes with the additive reading**: for open normal subgroups `V ≤ U` and
discrete `M`, nonabelian refinement from `G ⧸ U` to `G ⧸ V`, read additively, is the additive
transition `ContCohomology.explicitFiniteQuotientTransition1`. -/
theorem quotientAdditiveEquiv_transition {U V : OpenNormalSubgroup G} (h : V ≤ U)
    (a : NonabelianH1 (G ⧸ U.toSubgroup) (FixedPoints.subgroup U.toSubgroup (Multiplicative M))) :
    quotientAdditiveEquiv V.toSubgroup (transition h a) =
      ContCohomology.explicitFiniteQuotientTransition1 G M U V h
        (quotientAdditiveEquiv U.toSubgroup a) := by
  induction a using induction_on with | mk f =>
  simp only [transition_mk, quotientAdditiveEquiv_mk, ContCohomology.H1pi,
    QuotientAddGroup.mk'_apply, ContCohomology.explicitFiniteQuotientTransition1_mk]
  congr 1
  refine Subtype.ext (funext fun q ↦ ?_)
  induction q using QuotientGroup.induction_on with | H g =>
  exact Subtype.ext (by simp)

variable (G M)

/-- The nonabelian finite-quotient diagram of `Multiplicative M` is the diagram of underlying sets
of the additive degree-one finite-quotient system, through `quotientAdditiveEquiv` at each level. -/
noncomputable def finiteQuotientDiagramAdditiveIso :
    finiteQuotientDiagram G (Multiplicative M) ≅
      ContCohomology.explicitFiniteQuotientSystem1 G M ⋙ forget AddCommGrpCat :=
  NatIso.ofComponents (fun U ↦ (quotientAdditiveEquiv U.unop.toSubgroup).toIso) fun f ↦ by
    ext a
    exact quotientAdditiveEquiv_transition (leOfHom f.unop) a

-- The two component lemmas are not `@[simp]`: the simpNF linter rejects them, as `simp` rewrites
-- the type `(explicitFiniteQuotientSystem1 G M ⋙ forget AddCommGrpCat).obj U` inside their
-- left-hand sides by `Functor.comp_obj`.
/-- The component of `finiteQuotientDiagramAdditiveIso` at a level `U` is
`quotientAdditiveEquiv`. -/
theorem finiteQuotientDiagramAdditiveIso_hom_app_apply (U : (OpenNormalSubgroup G)ᵒᵖ)
    (a : (finiteQuotientDiagram G (Multiplicative M)).obj U) :
    (finiteQuotientDiagramAdditiveIso G M).hom.app U a =
      quotientAdditiveEquiv U.unop.toSubgroup a :=
  (rfl)

/-- The inverse component of `finiteQuotientDiagramAdditiveIso` at a level `U` is the inverse
of `quotientAdditiveEquiv`. -/
theorem finiteQuotientDiagramAdditiveIso_inv_app_apply (U : (OpenNormalSubgroup G)ᵒᵖ)
    (a : (ContCohomology.explicitFiniteQuotientSystem1 G M ⋙ forget AddCommGrpCat).obj U) :
    (finiteQuotientDiagramAdditiveIso G M).inv.app U a =
      (quotientAdditiveEquiv U.unop.toSubgroup).symm a :=
  (rfl)

variable [ContinuousSMul G M]

/-- Under `finiteQuotientDiagramAdditiveIso`, the nonabelian inflation cocone of
`Multiplicative M` is the cocone of underlying sets of the additive inflation cocone
`ContCohomology.explicitFiniteQuotientCocone1`, the apexes being identified by `additiveEquiv`. -/
noncomputable def finiteQuotientCoconeAdditiveIso :
    finiteQuotientCocone G (Multiplicative M) ≅
      (Cocone.precompose (finiteQuotientDiagramAdditiveIso G M).hom).obj
        ((forget AddCommGrpCat).mapCocone (ContCohomology.explicitFiniteQuotientCocone1 G M)) :=
  Cocone.ext (additiveEquiv G M).toIso fun ⟨U⟩ ↦ by
    ext a
    simp only [Cocone.precompose_obj_ι, NatTrans.comp_app, Functor.mapCocone_ι_app,
      ContCohomology.explicitFiniteQuotientCocone1_ι,
      ContCohomology.explicitFiniteQuotientComparison1_app]
    exact additiveEquiv_infl U.toSubgroup a

/-- For compact `G` and discrete `M`, `H¹(G, M)` is the colimit **of sets** of the finite levels
`H¹(G ⧸ U, Mᵁ)` along the additive inflation maps. Unlike
`ContCohomology.explicitFiniteQuotientColimit1`, no total disconnectedness of `G` is assumed. -/
noncomputable def isColimitForgetExplicitFiniteQuotientCocone1 [CompactSpace G] :
    IsColimit
      ((forget AddCommGrpCat).mapCocone (ContCohomology.explicitFiniteQuotientCocone1 G M)) :=
  IsColimit.precomposeHomEquiv (finiteQuotientDiagramAdditiveIso G M) _
    ((finiteQuotientIsColimit G (Multiplicative M)).ofIsoColimit
      (finiteQuotientCoconeAdditiveIso G M))

end FiniteQuotient

end TauCeti.NonabelianH1
