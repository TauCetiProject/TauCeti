/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Ext
public import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
public import TauCeti.RepresentationTheory.Smooth.Invariants.Level
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.Group.Quotient.Compact
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Finiteness
import TauCeti.RepresentationTheory.Smooth.Induction.Exact

/-!
# `Ext` groups out of `A[G ⧸ U]` and group cohomology

Let `G` be a topological group, `A` a commutative ring and `U` an open subgroup of
`G`. For a smooth representation `V` of `G`, a morphism `A[G ⧸ U] ⟶ V` is a `U`-invariant vector of
`V`. This file computes the higher `Ext` groups, in the category of smooth representations, when `U`
has a discrete quotient by a small subgroup.

Let `φ : U → Q` be an open quotient map onto a discrete group whose kernel is compact and has
invertible pro-order in `A`. The invariants `V^{ker φ}` are a representation of `Q`
(`TauCeti.SmoothRep.levelInvariantsFunctor`), exact in `V`, and

`Extⁿ(A[G ⧸ U], V) ≅ Hⁿ(Q, V^{ker φ})` (`TauCeti.SmoothRep.extCosetEquiv`).

The isomorphism applies the functor `V ↦ V^{ker φ}` to a class and restricts it to the identity
coset `U ∈ A[G ⧸ U]`, which is a `Q`-invariant vector. It is bijective because `V ↦ V^{ker φ}` has
an exact left adjoint, inflation to `U` followed by compact induction to `G`, which sends the
trivial representation to `A[G ⧸ U]` (`TauCeti.SmoothRep.levelInvariantsAdjunctionTrivialIso`). The
functor and its adjunction are the subject of
`TauCeti.RepresentationTheory.Smooth.Invariants.Level`.

For a compact open subgroup `U` and an open normal subgroup `N` of `U` of invertible pro-order, the
right side is the cohomology `Hⁿ(U ⧸ N, V^N)` of a finite group. It need not vanish in positive
degrees if `U` does not have invertible pro-order itself. If moreover `G` has cofinal invertible
pro-order in `A`, `V` is admissible and `A` is noetherian, then `Extⁿ(A[G ⧸ U], V)` is a finitely
generated `A`-module (`TauCeti.SmoothRep.moduleFinite_ext_coset`).

The effect of a change of `U` is the subject of
`TauCeti.RepresentationTheory.Smooth.Invariants.Ext.Level`.

For compact open `U` and discrete `A`, the comparison with continuous cohomology
`Hⁿ(U, V)` is in `TauCeti.RepresentationTheory.Smooth.Invariants.Ext.ContinuousCohomology`.

## Main definitions

* `TauCeti.SmoothRep.cosetInvariant`: the identity coset, as an invariant vector.
* `TauCeti.SmoothRep.extCosetEquiv`: the isomorphism `Extⁿ(A[G ⧸ U], V) ≅ Hⁿ(Q, V^{ker φ})`.
* `TauCeti.SmoothRep.extCosetQuotientEquiv`: the isomorphism `Extⁿ(A[G ⧸ U], V) ≅ Hⁿ(U ⧸ N, V^N)`.

## Main results

* `TauCeti.SmoothRep.levelInvariantsAdjunction_homEquiv_trivialIso_hom`: the identity coset is the
  adjunct of the isomorphism of `A[G ⧸ U]` with the left adjoint's value on the trivial
  representation.
* `TauCeti.SmoothRep.extCosetEquiv_comp_mk₀`: the isomorphism is natural in `V`.
* `TauCeti.SmoothRep.moduleFinite_ext_coset`: finiteness for compact open `U` and admissible `V`,
  if `A` is noetherian and `G` has cofinal invertible pro-order in `A`.

## References

* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.5, for the case
  `n = 0`.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter III.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Representation

universe w u

namespace TauCeti.SmoothRep

variable (A : Type u) [CommRing A] {G : Type u} [Group G] [TopologicalSpace G]
  {U : OpenSubgroup G} {Q : Type u} [Group Q] [TopologicalSpace Q]
  (φ : (U : Subgroup G) →ₜ* Q) (hφ : IsOpenQuotientMap φ)

/-- The identity coset `U`, a `U`-invariant vector of `A[G ⧸ U]`, as an invariant vector of `Q`. -/
noncomputable def cosetInvariant [SeparatelyContinuousMul G] :
    Rep.trivial A Q A ⟶ (levelInvariantsFunctor A φ hφ).obj
      (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) :=
  levelInvariantsHom A φ hφ (V := of (ofMulAction A G (G ⧸ (U : Subgroup G))))
    (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) (1 : A))
      (le_stabilizer_ofMulAction_single_one A (U : Subgroup G))

/-- The invariant vector `cosetInvariant` is the identity coset. -/
@[simp]
theorem coe_cosetInvariant_hom_one [SeparatelyContinuousMul G] :
    (Subtype.val ((cosetInvariant A φ hφ).hom 1) : MonoidAlgebra A (G ⧸ (U : Subgroup G))) =
      MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) (1 : A) :=
  coe_levelInvariantsHom_hom_one A φ hφ _ _

/-- A morphism `g : A[G ⧸ U] ⟶ V` sends the invariant vector `cosetInvariant` to the value of `g`
at the coset `U`. -/
theorem coe_cosetInvariant_comp_map_hom_one [SeparatelyContinuousMul G] {V : SmoothRep.{u} A G}
    (g : of (ofMulAction A G (G ⧸ (U : Subgroup G))) ⟶ V) :
    (Subtype.val ((cosetInvariant A φ hφ ≫ (levelInvariantsFunctor A φ hφ).map g).hom 1) : V.obj) =
      g.hom.hom (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) (1 : A)) := by
  rw [Rep.hom_comp, IntertwiningMap.comp_apply, coe_levelInvariantsFunctor_map_hom_apply,
    coe_cosetInvariant_hom_one]

section Equiv

variable {A φ}

/-- The adjunct of the isomorphism `levelInvariantsAdjunctionTrivialIso` is the identity coset. -/
theorem levelInvariantsAdjunction_homEquiv_trivialIso_hom [SeparatelyContinuousMul G]
    [DiscreteTopology Q] :
    (levelInvariantsAdjunction hφ).homEquiv _ _
      (levelInvariantsAdjunctionTrivialIso (A := A) (φ := φ)).hom = cosetInvariant A φ hφ :=
  trivial_hom_levelInvariantsFunctor_ext
    ((coe_levelInvariantsAdjunction_homEquiv_trivialIso_hom_hom_one hφ).trans
      (coe_cosetInvariant_hom_one A φ hφ).symm)

variable [SeparatelyContinuousMul G] [DiscreteTopology Q]
  [CompactSpace (φ : (U : Subgroup G) →* Q).ker] [HasExt.{w} (SmoothRep.{u} A G)]

/-- Evaluation of `Ext` classes at the identity coset is bijective. -/
private theorem extToGroupCohomology_cosetInvariant_bijective
    (hN : HasUnitProOrder A (φ : (U : Subgroup G) →* Q).ker) (V : SmoothRep.{u} A G) (n : ℕ) :
    have := preservesFiniteColimits_levelInvariantsFunctor hφ hN
    Function.Bijective
      ((levelInvariantsFunctor A φ hφ).extToGroupCohomology (cosetInvariant A φ hφ) V n) := by
  have := preservesFiniteColimits_levelInvariantsFunctor hφ hN
  have := preservesHomology_cIndFunctor_of_isOpen.{u, u, u} (A := A) U.isOpen
  have := (cIndFunctor.{u, u, u} A (U : Subgroup G)).preservesFiniteLimits_of_preservesHomology
  exact Functor.extToGroupCohomology_bijective _ (levelInvariantsAdjunction hφ)
    levelInvariantsAdjunctionTrivialIso (levelInvariantsAdjunction_homEquiv_trivialIso_hom hφ) V n

/-- **`Ext` groups out of `A[G ⧸ U]` are group cohomology.** Let `φ : U → Q` be an open quotient map
from an open subgroup `U` of `G` onto a discrete group, whose kernel is compact and has invertible
pro-order in `A`. For every smooth representation `V` of `G`, evaluation at the identity coset is an
isomorphism `Extⁿ(A[G ⧸ U], V) ≅ Hⁿ(Q, V^{ker φ})`. -/
noncomputable def extCosetEquiv (hN : HasUnitProOrder A (φ : (U : Subgroup G) →* Q).ker)
    (V : SmoothRep.{u} A G) (n : ℕ) :
    Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n ≃ₗ[A]
      groupCohomology ((levelInvariantsFunctor A φ hφ).obj V) n :=
  have := preservesFiniteColimits_levelInvariantsFunctor hφ hN
  .ofBijective ((levelInvariantsFunctor A φ hφ).extToGroupCohomology (cosetInvariant A φ hφ) V n)
    (extToGroupCohomology_cosetInvariant_bijective hφ hN V n)

/-- The isomorphism `extCosetEquiv` is evaluation at the identity coset. -/
theorem extCosetEquiv_apply (hN : HasUnitProOrder A (φ : (U : Subgroup G) →* Q).ker)
    {V : SmoothRep.{u} A G} {n : ℕ}
    (e : Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n) :
    have := preservesFiniteColimits_levelInvariantsFunctor hφ hN
    extCosetEquiv hφ hN V n e =
      (levelInvariantsFunctor A φ hφ).extToGroupCohomology (cosetInvariant A φ hφ) V n e :=
  (rfl)

/-- The isomorphism `extCosetEquiv` is natural in the representation `V`. -/
theorem extCosetEquiv_comp_mk₀ (hN : HasUnitProOrder A (φ : (U : Subgroup G) →* Q).ker)
    {V W : SmoothRep.{u} A G} {n : ℕ}
    (e : Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n) (g : V ⟶ W) :
    extCosetEquiv hφ hN W n (e.comp (Ext.mk₀ g) (add_zero n)) =
      groupCohomology.map (MonoidHom.id Q) ((levelInvariantsFunctor A φ hφ).map g) n
        (extCosetEquiv hφ hN V n e) :=
  have := preservesFiniteColimits_levelInvariantsFunctor hφ hN
  (levelInvariantsFunctor A φ hφ).extToGroupCohomology_comp_mk₀ _ e g

end Equiv

/-! ### Compact open subgroups -/

section Quotient

variable {A}

variable [SeparatelyContinuousMul G] [HasExt.{w} (SmoothRep.{u} A G)]
  [CompactSpace (U : Subgroup G)]
  (N : OpenNormalSubgroup (U : Subgroup G)) (hN : HasUnitProOrder A N.toSubgroup)

/-- **`Ext` groups out of `A[G ⧸ U]` for a compact open subgroup `U`.** If `N` is an open normal
subgroup of `U` of invertible pro-order in `A`, then `Extⁿ(A[G ⧸ U], V)` is the cohomology
`Hⁿ(U ⧸ N, V^N)` of the finite group `U ⧸ N`. -/
noncomputable def extCosetQuotientEquiv (V : SmoothRep.{u} A G) (n : ℕ) :
    Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n ≃ₗ[A]
      groupCohomology ((levelInvariantsFunctor A (QuotientTopGroup.mk N.toSubgroup)
        QuotientGroup.isOpenQuotientMap_mk).obj V) n :=
  have := QuotientTopGroup.compactSpace_ker_mk N.toOpenSubgroup.isClosed
  have := QuotientGroup.discreteTopology N.isOpen
  extCosetEquiv QuotientGroup.isOpenQuotientMap_mk (by rwa [QuotientTopGroup.ker_mk]) V n

/-- The isomorphism `extCosetQuotientEquiv` is `extCosetEquiv` for the projection `U → U ⧸ N`. With
`extCosetEquiv_apply`, it is evaluation at the identity coset. -/
theorem extCosetQuotientEquiv_apply {V : SmoothRep.{u} A G} {n : ℕ}
    (e : Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n) :
    have := QuotientTopGroup.compactSpace_ker_mk N.toOpenSubgroup.isClosed
    have := QuotientGroup.discreteTopology N.isOpen
    extCosetQuotientEquiv N hN V n e =
      extCosetEquiv QuotientGroup.isOpenQuotientMap_mk (by rwa [QuotientTopGroup.ker_mk]) V n e :=
  (rfl)

/-- The isomorphism `extCosetQuotientEquiv` is natural in the representation `V`. -/
theorem extCosetQuotientEquiv_comp_mk₀ {V W : SmoothRep.{u} A G} {n : ℕ}
    (e : Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n) (g : V ⟶ W) :
    extCosetQuotientEquiv N hN W n (e.comp (Ext.mk₀ g) (add_zero n)) =
      groupCohomology.map (MonoidHom.id ((U : Subgroup G) ⧸ N.toSubgroup))
        ((levelInvariantsFunctor A (QuotientTopGroup.mk N.toSubgroup)
          QuotientGroup.isOpenQuotientMap_mk).map g) n (extCosetQuotientEquiv N hN V n e) :=
  have := QuotientTopGroup.compactSpace_ker_mk N.toOpenSubgroup.isClosed
  have := QuotientGroup.discreteTopology N.isOpen
  extCosetEquiv_comp_mk₀ QuotientGroup.isOpenQuotientMap_mk (by rwa [QuotientTopGroup.ker_mk]) e g

end Quotient

/-- **`Ext` groups out of `A[G ⧸ U]` into an admissible representation are finitely generated**, for
a compact open subgroup `U`, a noetherian ring `A` and a group `G` whose compact open subgroups of
invertible pro-order in `A` form a neighbourhood basis of `1`. -/
theorem moduleFinite_ext_coset [IsNoetherianRing A] [SeparatelyContinuousMul G]
    [HasExt.{w} (SmoothRep.{u} A G)] (hG : HasCofinalUnitProOrder A G)
    (hU : IsCompact (U : Set G)) (V : SmoothRep.{u} A G) [IsAdmissible V.obj.ρ] (n : ℕ) :
    Module.Finite A (Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n) := by
  have : CompactSpace (U : Subgroup G) := isCompact_iff_compactSpace.1 hU
  obtain ⟨N, hN⟩ := hG.exists_openNormalSubgroup hU
  have := QuotientTopGroup.compactSpace_ker_mk N.toOpenSubgroup.isClosed
  have := QuotientGroup.discreteTopology N.isOpen
  have : Finite ((U : Subgroup G) ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := moduleFinite_levelInvariantsFunctor_obj A (QuotientTopGroup.mk N.toSubgroup)
    QuotientGroup.isOpenQuotientMap_mk V
  exact Module.Finite.equiv (extCosetQuotientEquiv N hN V n).symm

end TauCeti.SmoothRep
