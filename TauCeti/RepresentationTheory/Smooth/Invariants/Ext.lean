/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Ext
public import TauCeti.RepresentationTheory.OfMulAction.Coset.Transfer
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.Invariants.Inflation
public import TauCeti.RepresentationTheory.Smooth.Res.Exact
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Finiteness
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Trivial
import TauCeti.RepresentationTheory.Smooth.Induction.Exact

/-!
# `Ext` groups out of `A[G ⧸ U]` and group cohomology

Let `G` be a nonarchimedean topological group, `A` a commutative ring and `U` an open subgroup of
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
trivial representation to `A[G ⧸ U]`.

For a compact open subgroup `U` and an open normal subgroup `N` of `U` of invertible pro-order, the
right side is the cohomology `Hⁿ(U ⧸ N, V^N)` of a finite group. It need not vanish in positive
degrees if `U` does not have invertible pro-order itself. If `V` is admissible and `A` is
noetherian, it is a finitely generated `A`-module.

The effect of a change of `U` is the subject of
`TauCeti.RepresentationTheory.Smooth.Invariants.Ext.Level`.

## Main definitions

* `TauCeti.SmoothRep.levelInvariantsFunctor`: the functor `V ↦ V^{ker φ}` from smooth
  representations of `G` to representations of `Q`.
* `TauCeti.SmoothRep.levelInvariantsAdjunction`: its left adjoint.
* `TauCeti.SmoothRep.cosetInvariant`: the identity coset, as an invariant vector.
* `TauCeti.SmoothRep.extCosetEquiv`: the isomorphism `Extⁿ(A[G ⧸ U], V) ≅ Hⁿ(Q, V^{ker φ})`.
* `TauCeti.SmoothRep.extCosetQuotientEquiv`: the isomorphism `Extⁿ(A[G ⧸ U], V) ≅ Hⁿ(U ⧸ N, V^N)`.

## Main results

* `TauCeti.SmoothRep.extCosetEquiv_comp_mk₀`: the isomorphism is natural in `V`.
* `TauCeti.SmoothRep.moduleFinite_ext_coset`: finiteness for admissible `V`.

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

/-- **The invariants under the kernel of a quotient of an open subgroup.** For an open quotient map
`φ : U → Q` on an open subgroup `U` of `G`, this is the functor that sends a smooth representation
`V` of `G` to the representation `V^{ker φ}` of `Q`, on which `φ x` acts as `x`. -/
-- The definition is exposed because a vector of `(levelInvariantsFunctor A φ hφ).obj V` has the
-- type of an invariant vector of `V` only after unfolding.
@[expose] noncomputable def levelInvariantsFunctor : SmoothRep.{u} A G ⥤ Rep.{u} A Q :=
  resFunctor A (⟨(U : Subgroup G).subtype, continuous_subtypeVal⟩ : (U : Subgroup G) →ₜ* G) ⋙
    kerInvariantsFunctor A φ hφ ⋙ ι A Q

/-- On invariant vectors, `levelInvariantsFunctor` applies the underlying map of `f`. -/
@[simp]
theorem coe_levelInvariantsFunctor_map_hom_apply {V W : SmoothRep.{u} A G} (f : V ⟶ W)
    (v : (levelInvariantsFunctor A φ hφ).obj V) :
    Subtype.val (((levelInvariantsFunctor A φ hφ).map f).hom v) = f.hom.hom (Subtype.val v) :=
  (rfl)

/-- The element `φ x` of `Q` acts on `V^{ker φ}` as `x` acts on `V`. -/
theorem coe_levelInvariantsFunctor_obj_ρ_apply (V : SmoothRep.{u} A G) (x : (U : Subgroup G))
    (v : (levelInvariantsFunctor A φ hφ).obj V) :
    Subtype.val (((levelInvariantsFunctor A φ hφ).obj V).ρ (φ x) v) =
      V.obj.ρ (x : G) (Subtype.val v) :=
  Rep.coe_kerInvariants_ρ_apply (φ : (U : Subgroup G) →* Q) hφ.surjective _ x v

/-- Taking invariants under the kernel is additive. -/
instance additive_levelInvariantsFunctor : (levelInvariantsFunctor A φ hφ).Additive :=
  inferInstanceAs (_ ⋙ kerInvariantsFunctor A φ hφ ⋙ ι A Q).Additive

/-- Taking invariants under the kernel is `A`-linear. -/
instance linear_levelInvariantsFunctor : (levelInvariantsFunctor A φ hφ).Linear A :=
  inferInstanceAs ((_ ⋙ kerInvariantsFunctor A φ hφ ⋙ ι A Q).Linear A)

/-- Invariants under the kernel are left exact. -/
instance preservesFiniteLimits_levelInvariantsFunctor :
    PreservesFiniteLimits (levelInvariantsFunctor A φ hφ) :=
  inferInstanceAs (PreservesFiniteLimits (_ ⋙ kerInvariantsFunctor A φ hφ ⋙ ι A Q))

variable {A φ} in
/-- Invariants under the kernel are right exact, if the kernel is compact and has invertible
pro-order in `A`. -/
theorem preservesFiniteColimits_levelInvariantsFunctor [SeparatelyContinuousMul G]
    [SeparatelyContinuousMul Q] [CompactSpace (φ : (U : Subgroup G) →* Q).ker]
    (hN : HasUnitProOrder A (φ : (U : Subgroup G) →* Q).ker) :
    PreservesFiniteColimits (levelInvariantsFunctor A φ hφ) :=
  have := preservesFiniteColimits_kerInvariantsFunctor.{u} hφ hN
  inferInstanceAs (PreservesFiniteColimits (_ ⋙ kerInvariantsFunctor A φ hφ ⋙ ι A Q))

variable {A φ hφ} in
/-- Vectors of `V^{ker φ}` are equal if they are equal in `V`. -/
theorem levelInvariantsFunctor_obj_ext {V : SmoothRep.{u} A G}
    {v w : (levelInvariantsFunctor A φ hφ).obj V} (h : (Subtype.val v : V.obj) = Subtype.val w) :
    v = w :=
  Subtype.ext h

/-- A linear map `f : M → V` from a representation `M` of `Q` that intertwines the actions of
`x ∈ U` on `V` and of `φ x` on `M` takes values in `V^{ker φ}`, and is a map of representations of
`Q` into it. -/
-- The definition is exposed, like `kerInvariantsFunctor`, so that maps between these
-- representations that agree on vectors agree by definition.
@[expose] noncomputable def levelInvariantsLift {M : Rep.{u} A Q} {V : SmoothRep.{u} A G}
    (f : M →ₗ[A] V.obj) (hf : ∀ (x : (U : Subgroup G)) (m : M), f (M.ρ (φ x) m) = V.obj.ρ x (f m)) :
    M ⟶ (levelInvariantsFunctor A φ hφ).obj V :=
  let f' : M →ₗ[A] (levelInvariantsFunctor A φ hφ).obj V :=
    f.codRestrict (invariants ((V.obj.ρ.comp (U : Subgroup G).subtype).comp
      (φ : (U : Subgroup G) →* Q).ker.subtype)) fun m x ↦ by
        have hx : φ (x : (U : Subgroup G)) = 1 := x.property
        exact (hf x m).symm.trans (by rw [hx, map_one, one_apply_eq_self])
  Rep.ofHom (σ := ((levelInvariantsFunctor A φ hφ).obj V).ρ) ⟨f', fun q ↦ by
    obtain ⟨x, rfl⟩ := hφ.surjective q
    refine LinearMap.ext fun m ↦ levelInvariantsFunctor_obj_ext (V := V) ?_
    exact (hf x m).trans
      (coe_levelInvariantsFunctor_obj_ρ_apply A φ hφ V x (f' m)).symm⟩

/-- The lift `levelInvariantsLift` of `f` has the same values as `f`. -/
@[simp]
theorem coe_levelInvariantsLift_hom_apply {M : Rep.{u} A Q} {V : SmoothRep.{u} A G}
    (f : M →ₗ[A] V.obj) (hf : ∀ (x : (U : Subgroup G)) (m : M), f (M.ρ (φ x) m) = V.obj.ρ x (f m))
    (m : M) : Subtype.val ((levelInvariantsLift A φ hφ f hf).hom m) = f m :=
  (rfl)

/-- A `U`-invariant vector `v` of `V`, as the morphism from the trivial representation of `Q` to
`V^{ker φ}` that sends `1` to `v`. -/
noncomputable def levelInvariantsHom {V : SmoothRep.{u} A G} (v : V.obj)
    (hv : (U : Subgroup G) ≤ V.obj.ρ.stabilizer v) :
    Rep.trivial A Q A ⟶ (levelInvariantsFunctor A φ hφ).obj V :=
  levelInvariantsLift A φ hφ (LinearMap.toSpanSingleton A V.obj v) fun x a ↦ by
    have hx : V.obj.ρ (x : G) v = v := mem_stabilizer.1 (hv x.property)
    simp [hx]

/-- The morphism `levelInvariantsHom` attached to `v` sends `1` to `v`. -/
theorem coe_levelInvariantsHom_hom_one {V : SmoothRep.{u} A G} (v : V.obj)
    (hv : (U : Subgroup G) ≤ V.obj.ρ.stabilizer v) :
    Subtype.val ((levelInvariantsHom A φ hφ v hv).hom 1) = v :=
  (coe_levelInvariantsLift_hom_apply A φ hφ _ _ _).trans (one_smul A v)

variable {A φ hφ} in
/-- Morphisms from the trivial representation of `Q` to `V^{ker φ}` are equal if their values at `1`
are equal in `V`. -/
theorem trivial_hom_levelInvariantsFunctor_ext {V : SmoothRep.{u} A G}
    {f g : Rep.trivial A Q A ⟶ (levelInvariantsFunctor A φ hφ).obj V}
    (h : (Subtype.val (f.hom 1) : V.obj) = Subtype.val (g.hom 1)) : f = g := by
  refine (Rep.trivialHomEquivInvariants _).injective (Subtype.ext ?_)
  rw [Rep.coe_trivialHomEquivInvariants_apply, Rep.coe_trivialHomEquivInvariants_apply]
  exact levelInvariantsFunctor_obj_ext h

/-- The identity coset `U`, a `U`-invariant vector of `A[G ⧸ U]`, as an invariant vector of `Q`. -/
noncomputable def cosetInvariant [SeparatelyContinuousMul G] :
    Rep.trivial A Q A ⟶ (levelInvariantsFunctor A φ hφ).obj
      (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) :=
  levelInvariantsHom A φ hφ (V := of (ofMulAction A G (G ⧸ (U : Subgroup G))))
    (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) (1 : A))
      (le_stabilizer_ofMulAction_single_one A (U : Subgroup G))

/-- The invariant vector `cosetInvariant` is the identity coset. -/
theorem coe_cosetInvariant_hom_one [SeparatelyContinuousMul G] :
    (Subtype.val ((cosetInvariant A φ hφ).hom 1) : MonoidAlgebra A (G ⧸ (U : Subgroup G))) =
      MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) (1 : A) :=
  coe_levelInvariantsHom_hom_one A φ hφ _ _

/-- A morphism `g : A[G ⧸ U] ⟶ V` sends the invariant vector `cosetInvariant` to the value of `g`
at the coset `U`. -/
theorem coe_cosetInvariant_comp_map_hom_one [SeparatelyContinuousMul G] {V : SmoothRep.{u} A G}
    (g : of (ofMulAction A G (G ⧸ (U : Subgroup G))) ⟶ V) :
    (Subtype.val ((cosetInvariant A φ hφ ≫ (levelInvariantsFunctor A φ hφ).map g).hom 1) : V.obj) =
      g.hom.hom (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) (1 : A)) :=
  congrArg g.hom.hom (coe_cosetInvariant_hom_one A φ hφ)

section Equiv

variable {A φ}

/-- **The left adjoint of the invariants under `ker φ`** for a discrete quotient `Q`: inflation from
`Q` to `U`, followed by compact induction from `U` to `G`. Every representation of `Q` is smooth, so
the inverse of the inclusion `ι A Q` regards it as one. -/
noncomputable def levelInvariantsAdjunction [SeparatelyContinuousMul G] [DiscreteTopology Q] :
    (ι.{u} A Q).inv ⋙ resFunctor.{u} A φ ⋙ cIndFunctor.{u, u, u} A (U : Subgroup G) ⊣
      levelInvariantsFunctor A φ hφ :=
  (ι.{u} A Q).asEquivalence.symm.toAdjunction.comp
    ((resKerInvariantsAdjunction A φ hφ).comp (cIndResAdjunction U.isOpen))

/-- The left adjoint sends the trivial representation to the permutation representation, and the
adjunct of this isomorphism is the identity coset. -/
private theorem exists_iso_levelInvariantsAdjunction_homEquiv_eq [SeparatelyContinuousMul G]
    [DiscreteTopology Q] :
    ∃ i : ((ι.{u} A Q).inv ⋙ resFunctor.{u} A φ ⋙ cIndFunctor.{u, u, u} A (U : Subgroup G)).obj
        (Rep.trivial A Q A) ≅ of (ofMulAction A G (G ⧸ (U : Subgroup G))),
      (levelInvariantsAdjunction hφ).homEquiv _ _ i.hom = cosetInvariant A φ hφ := by
  let E := (ι.{u} A Q).asEquivalence
  let I := resFunctor.{u} A φ
  let L := cIndFunctor.{u, u, u} A (U : Subgroup G)
  let M : SmoothRep.{u} A Q := of (trivial A Q A)
  let N : SmoothRep.{u} A (U : Subgroup G) := of (trivial A (U : Subgroup G) A)
  -- The inflation of the trivial representation is trivial.
  let j : I.obj M ≅ N := mkIso (LinearEquiv.refl A A) fun _ ↦ rfl
  let e' : L.obj N ≅ of (ofMulAction A G (G ⧸ (U : Subgroup G))) :=
    mkIso (compactInductionTrivialEquiv U (LinearEquiv.refl A A)).toLinearEquiv
      (compactInductionTrivialEquiv U (LinearEquiv.refl A A)).isIntertwining'
  let e := L.mapIso j ≪≫ e'
  -- The adjunct of the isomorphism is the adjunct of `e` for the two reciprocities.
  let f' := (cIndResAdjunction U.isOpen).homEquiv (I.obj M) _ e.hom
  let f := (resKerInvariantsAdjunction A φ hφ).homEquiv M _ f'
  have hf : (levelInvariantsAdjunction hφ).homEquiv _ _
      ((I ⋙ L).map (E.unitIso.app M).inv ≫ e.hom) = (ι A Q).map f := by
    calc
      _ = E.counitInv.app (E.functor.obj M) ≫ E.functor.map
          ((resKerInvariantsAdjunction A φ hφ).homEquiv _ _
            ((cIndResAdjunction U.isOpen).homEquiv _ _
              (L.map (I.map (E.unitInv.app M)) ≫ e.hom))) := by
        -- By definition, the adjunction is a composite of three adjunctions.
        rfl
      _ = E.counitInv.app (E.functor.obj M) ≫ E.functor.map (E.unitInv.app M ≫ f) := by
        rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left]
        rfl
      _ = _ := by
        rw [Functor.map_comp, Equivalence.counitInv_functor_comp_assoc]
        rfl
  refine ⟨(I ⋙ L).mapIso (E.unitIso.app M).symm ≪≫ e, trivial_hom_levelInvariantsFunctor_ext ?_⟩
  refine Eq.trans ?_ (coe_levelInvariantsHom_hom_one A φ hφ
    (V := of (ofMulAction A G (G ⧸ (U : Subgroup G)))) _ _).symm
  refine (congrArg (fun g ↦ Subtype.val (g.hom (1 : A))) hf).trans
    ((coe_resKerInvariantsAdjunction_homEquiv_apply_hom_hom_apply A φ hφ (M := M) f' (1 : A)).trans
      ?_)
  have hf' : f' = j.hom ≫ cIndUnit U.isOpen N ≫ (resFunctor A _).map e'.hom :=
    ((cIndResAdjunction U.isOpen).homEquiv_naturality_left j.hom e'.hom).trans
      (congrArg (j.hom ≫ ·) (cIndResAdjunction_homEquiv_apply U.isOpen e'.hom))
  rw [hf']
  refine (congrArg e'.hom.hom.hom (cIndUnit_hom_hom_apply U.isOpen N (1 : A))).trans ?_
  refine (mkIso_hom_hom_hom_apply _ _ _).trans ?_
  rw [Equiv.toLinearEquiv_apply, Equiv.coe_toIntertwiningMap]
  exact compactInductionTrivialEquiv_compactInductionUnit U (LinearEquiv.refl A A) 1

/-- The kernel of a discrete quotient `φ : U → Q` of an open subgroup `U` of `G`, if it is compact,
is a compact open subgroup of `G`. -/
private theorem exists_openSubgroup_eq_map_ker [DiscreteTopology Q] (φ : (U : Subgroup G) →ₜ* Q)
    [CompactSpace (φ : (U : Subgroup G) →* Q).ker] :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧
      (K : Subgroup G) = (φ : (U : Subgroup G) →* Q).ker.map (U : Subgroup G).subtype :=
  ⟨⟨(φ : (U : Subgroup G) →* Q).ker.map (U : Subgroup G).subtype,
      U.isOpen.isOpenMap_subtypeVal _ ((isOpen_discrete {(1 : Q)}).preimage φ.continuous)⟩,
    (isCompact_iff_compactSpace.2 ‹CompactSpace (φ : (U : Subgroup G) →* Q).ker›).image
      continuous_subtypeVal, rfl⟩

variable [NonarchimedeanGroup G] [DiscreteTopology Q]
  [CompactSpace (φ : (U : Subgroup G) →* Q).ker] [HasExt.{w} (SmoothRep.{u} A G)]

/-- Evaluation of `Ext` classes at the identity coset is bijective. -/
private theorem extToGroupCohomology_cosetInvariant_bijective
    (hN : HasUnitProOrder A (φ : (U : Subgroup G) →* Q).ker) (V : SmoothRep.{u} A G) (n : ℕ) :
    have := preservesFiniteColimits_levelInvariantsFunctor hφ hN
    Function.Bijective
      ((levelInvariantsFunctor A φ hφ).extToGroupCohomology (cosetInvariant A φ hφ) V n) := by
  have := preservesFiniteColimits_levelInvariantsFunctor hφ hN
  obtain ⟨K, hK, -⟩ := exists_openSubgroup_eq_map_ker φ
  have := hK.locallyCompactSpace_of_mem_nhds_of_group K.mem_nhds_one
  let L := cIndFunctor.{u, u, u} A (U : Subgroup G)
  have := L.preservesFiniteLimits_of_preservesHomology
  have := L.preservesFiniteColimits_of_preservesHomology
  have : (ι.{u} A Q).inv.Additive := (ι.{u} A Q).inv.additive_of_preserves_binary_products
  obtain ⟨i, hi⟩ := exists_iso_levelInvariantsAdjunction_homEquiv_eq (A := A) hφ
  exact Functor.extToGroupCohomology_bijective _ (levelInvariantsAdjunction hφ) i hi V n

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

/-! ### Trivial coefficients -/

section Trivial

variable (W : Type u) [AddCommGroup W] [Module A W]

/-- For the trivial representation of `G` on `W`, all of `W` is invariant under `ker φ`, and `Q`
acts trivially on it. -/
noncomputable def levelInvariantsTrivialIso :
    Rep.trivial A Q W ≅ (levelInvariantsFunctor A φ hφ).obj (of (trivial A G W)) where
  hom := levelInvariantsLift A φ hφ (V := of (trivial A G W)) (LinearMap.id : W →ₗ[A] W)
    fun _ _ ↦ rfl
  inv := Rep.ofHom (ρ := ((levelInvariantsFunctor A φ hφ).obj (of (trivial A G W))).ρ)
    ⟨(invariants (((trivial A G W).comp (U : Subgroup G).subtype).comp
      (φ : (U : Subgroup G) →* Q).ker.subtype)).subtype, fun q ↦ by
        obtain ⟨x, rfl⟩ := hφ.surjective q
        exact LinearMap.ext fun v ↦
          coe_levelInvariantsFunctor_obj_ρ_apply A φ hφ (of (trivial A G W)) x v⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

end Trivial

/-! ### Compact open subgroups -/

section Quotient

variable {A}

/-- The kernel of the projection from a compact group onto the quotient by an open normal subgroup
is compact. -/
private theorem compactSpace_ker_mk {K : Type u} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] (N : OpenNormalSubgroup K) :
    CompactSpace (QuotientTopGroup.mk N.toSubgroup : K →* K ⧸ N.toSubgroup).ker := by
  have hker : (QuotientTopGroup.mk N.toSubgroup : K →* K ⧸ N.toSubgroup).ker = N.toSubgroup :=
    QuotientGroup.ker_mk' _
  rw [hker]
  exact isCompact_iff_compactSpace.1 N.toOpenSubgroup.isClosed.isCompact

/-- **`Ext` groups out of `A[G ⧸ U]` for a compact open subgroup `U`.** If `N` is an open normal
subgroup of `U` of invertible pro-order in `A`, then `Extⁿ(A[G ⧸ U], V)` is the cohomology
`Hⁿ(U ⧸ N, V^N)` of the finite group `U ⧸ N`. -/
noncomputable def extCosetQuotientEquiv [NonarchimedeanGroup G] [HasExt.{w} (SmoothRep.{u} A G)]
    [CompactSpace (U : Subgroup G)] (N : OpenNormalSubgroup (U : Subgroup G))
    (hN : HasUnitProOrder A N.toSubgroup) (V : SmoothRep.{u} A G) (n : ℕ) :
    Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n ≃ₗ[A]
      groupCohomology ((levelInvariantsFunctor A (QuotientTopGroup.mk N.toSubgroup)
        QuotientGroup.isOpenQuotientMap_mk).obj V) n :=
  have := compactSpace_ker_mk N
  have := QuotientGroup.discreteTopology N.isOpen
  extCosetEquiv QuotientGroup.isOpenQuotientMap_mk
    ((QuotientGroup.ker_mk' N.toSubgroup).symm ▸ hN) V n

end Quotient

/-- If `V` is admissible, then `V^{ker φ}` is finitely generated, for a discrete `Q`: it consists of
the vectors fixed by a compact open subgroup of `G`. -/
theorem moduleFinite_levelInvariantsFunctor_obj [DiscreteTopology Q]
    [CompactSpace (φ : (U : Subgroup G) →* Q).ker] (V : SmoothRep.{u} A G)
    [IsAdmissible V.obj.ρ] : Module.Finite A ((levelInvariantsFunctor A φ hφ).obj V) := by
  obtain ⟨K, hK, hKφ⟩ := exists_openSubgroup_eq_map_ker φ
  have hf := IsAdmissible.finite_invariants (ρ := V.obj.ρ) K hK
  have h : invariants (V.obj.ρ.comp (K : Subgroup G).subtype) =
      invariants ((V.obj.ρ.comp (U : Subgroup G).subtype).comp
        (φ : (U : Subgroup G) →* Q).ker.subtype) := by
    rw [hKφ]
    ext v
    refine ⟨fun hv x ↦ hv ⟨x, Subgroup.mem_map_of_mem _ x.property⟩, ?_⟩
    rintro hv ⟨_, x, hx, rfl⟩
    exact hv ⟨x, hx⟩
  rw [h] at hf
  exact hf

/-- **`Ext` groups out of `A[G ⧸ U]` into an admissible representation are finitely generated**, for
a compact open subgroup `U`, a noetherian ring `A` and a group `G` whose compact open subgroups of
invertible pro-order in `A` form a neighbourhood basis of `1`. -/
theorem moduleFinite_ext_coset [IsNoetherianRing A] [IsTopologicalGroup G]
    [HasExt.{w} (SmoothRep.{u} A G)] (hG : HasCofinalUnitProOrder A G)
    (hU : IsCompact (U : Set G)) (V : SmoothRep.{u} A G) [IsAdmissible V.obj.ρ] (n : ℕ) :
    Module.Finite A (Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n) := by
  have := hG.nonarchimedeanGroup
  have : CompactSpace (U : Subgroup G) := isCompact_iff_compactSpace.1 hU
  obtain ⟨N, hN⟩ := hG.exists_openNormalSubgroup hU
  have := compactSpace_ker_mk N
  have := QuotientGroup.discreteTopology N.isOpen
  have : Finite ((U : Subgroup G) ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := moduleFinite_levelInvariantsFunctor_obj A (QuotientTopGroup.mk N.toSubgroup)
    QuotientGroup.isOpenQuotientMap_mk V
  exact Module.Finite.equiv (extCosetQuotientEquiv N hN V n).symm

end TauCeti.SmoothRep
