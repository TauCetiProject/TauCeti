/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopPair
public import TauCeti.Topology.Category.TopPair.Quotient
public import TauCeti.Topology.KTheory.Relative.Exact
public import TauCeti.Topology.KTheory.Relative.Pullback

import TauCeti.CategoryTheory.GrothendieckGroup.Relative.Excision
import TauCeti.Data.Set.Function
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.ClosedExtension
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.IdempotentComplete
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Patching

/-!
# Excision for relative `K⁰` and the reduced group of `X/Y`

Let `f : (X, Y) → (X', Y')` be a map of compact Hausdorff pairs, with `Y'` closed, that is a
bijection from `X ∖ Y` onto `X' ∖ Y'`. This file proves that, for real or complex bundles, pullback
`K(X', Y') → K(X, Y)` is an isomorphism
(`TauCeti.RelativeTopologicalKZero.pullback_bijective_of_bijOn`). There are two main cases.

* If `X = Z ∪ Y` for closed subspaces `Z` and `Y`, then `K(X, Y) ≅ K(Z, Z ∩ Y)`
  (`TauCeti.RelativeTopologicalKZero.pullback_subtypeVal_bijective`).
* Collapsing `Y` to a point gives `K(X, Y) ≅ K(X/Y, Y/Y)`, and the relative group of a based space
  is its reduced group, so `K(X, Y) ≅ Kred(X/Y)`
  (`TauCeti.RelativeTopologicalKZero.addEquivReducedQuotient`).

In the second case `X/Y` is the pointed quotient `TopPair.ordinaryPairQuotient`. For empty `Y` it is
`X` with a disjoint basepoint, which is the usual convention. The comparison is also stated for any
compact Hausdorff based space `(Z, z₀)` with a map `X → Z` that sends `Y` to `z₀` and `X ∖ Y`
bijectively onto `Z ∖ {z₀}` (`TauCeti.RelativeTopologicalKZero.addEquivReducedOfBijOn`). It turns
the difference map `K(X, Y) → K⁰(X)` into pullback along `X → X/Y`, so exactness at `K⁰(X)` takes
the classical form `Kred(X/Y) → K⁰(X) → K⁰(Y)`.

The proof has an algebraic part, the excision theorem for the relative group of a functor
(`TauCeti.RelativeK0.map_injective_of_fullyFaithful_patchingFunctor`,
`TauCeti.RelativeK0.map_surjective_of_fullyFaithful_patchingFunctor`), and a topological
part, which supplies its hypotheses: morphisms of bundles patch along `f`, morphisms extend from a
closed subspace, and idempotents split. It remains to pass to homotopy classes. As homotopic
isomorphisms over `Y` differ by an automorphism over `X`, the homotopy relations hold already in the
relative group of the restriction functor
(`TauCeti.RelativeTopologicalKZero.homotopySubgroup_eq_bot`).

## Main definitions

* `TauCeti.RelativeTopologicalKZero.excisionAddEquiv`: the isomorphism `K(X', Y') ≃+ K(X, Y)`.
* `TauCeti.RelativeTopologicalKZero.addEquivReducedOfBijOn`,
  `TauCeti.RelativeTopologicalKZero.addEquivReducedQuotient`: the comparison of `K(X, Y)` with the
  reduced group of the quotient.

## Main results

* `TauCeti.RelativeTopologicalKZero.homotopySubgroup_eq_bot`,
  `TauCeti.RelativeTopologicalKZero.mk_injective`: for a closed subspace of a paracompact R₁ space,
  homotopy imposes no further relation.
* `TauCeti.RelativeTopologicalKZero.pullback_bijective_of_bijOn`: excision.
* `TauCeti.RelativeTopologicalKZero.exact_reduced_topologicalKZeroPullback`,
  `TauCeti.RelativeTopologicalKZero.exact_reduced_topologicalKZeroPullback_ordinaryPairQuotient`:
  exactness of `Kred(X/Y) → K⁰(X) → K⁰(Y)`.
* `TauCeti.RelativeTopologicalKZero.exists_pullback_singleton_eq`: every class of `K(X, Y)` is
  pulled back from a compact Hausdorff space relative to a point.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), Proposition 2.9, for the exact
  sequence of the quotient.
* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), II.2.35, for the
  comparison of the relative group through triples with the reduced group of `X/Y`.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter II, §2.4.
-/

public section

open CategoryTheory Topology

namespace TauCeti.RelativeTopologicalKZero

open FiniteRankAtlas

universe u u' v

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] {Y : Set X}

/-! ### Homotopies do not change stable classes -/

/-- For a closed subspace `Y` of a paracompact R₁ space, the homotopy relations already hold in
the relative group of the restriction functor. -/
theorem homotopySubgroup_eq_bot [ParacompactSpace X] [R1Space X] (hY : IsClosed Y) :
    homotopySubgroup (𝕜 := 𝕜) Y = ⊥ := by
  refine eq_bot_iff.2 (homotopySubgroup_le_iff.2 fun A D σ₀ σ₁ h ↦ ?_)
  obtain ⟨γ, rfl⟩ := exists_mapIso_trans_eq_of_finiteRankAtlasHomotopic
    hY.isClosedEmbedding_subtypeVal h
  rw [AddSubgroup.mem_bot, RelativeK0.of_trans, RelativeK0.of_mapIso, zero_add, sub_self]

/-- For a closed subspace `Y` of a paracompact R₁ space, the relative group of the restriction
functor maps injectively to `K(X, Y)`. -/
theorem mk_injective [ParacompactSpace X] [R1Space X] (hY : IsClosed Y) :
    Function.Injective (mk : RelativeK0.{max u v} (restrictFunctor 𝕜 X Y) → _) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  rwa [mk_eq_zero_iff, homotopySubgroup_eq_bot hY, AddSubgroup.mem_bot] at hz

/-! ### Excision -/

variable [CompactSpace X]

section Excision

variable [R1Space X] {X' : Type u'} [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
  {Y' : Set X'}

/-- **Excision.** Let `f : (X, Y) → (X', Y')` be a map of compact pairs, with `X` an R₁ space, `X'`
Hausdorff and `Y'` closed, that is a bijection from `X ∖ Y` onto `X' ∖ Y'`. Then pullback
`K(X', Y') → K(X, Y)` is bijective. -/
theorem pullback_bijective_of_bijOn (f : C(X, X')) (hf : Set.MapsTo f Y Y') (hY' : IsClosed Y')
    (hbij : Set.BijOn f Yᶜ Y'ᶜ) : Function.Bijective (pullback 𝕜 f hf) := by
  have hY : IsClosed Y := by
    rw [← hf.preimage_eq_of_mapsTo_compl hbij.mapsTo]
    exact hY'.preimage f.continuous
  have hq : IsQuotientMap (Sum.elim f (Subtype.val : Y' → X')) := by
    refine (f.continuous.isClosedMap.sumElim hY'.isClosedMap_subtypeVal).isQuotientMap
      (f.continuous.sumElim continuous_subtypeVal) fun x ↦ ?_
    by_cases hx : x ∈ Y'
    · exact ⟨.inr ⟨x, hx⟩, rfl⟩
    · obtain ⟨y, -, rfl⟩ := hbij.surjOn hx
      exact ⟨.inl y, rfl⟩
  let h := fullyFaithfulPatchingFunctor 𝕜 f hf hbij hq
  have := full_pullbackFunctor_of_isClosedEmbedding (𝕜 := 𝕜) (i := .subtypeVal Y)
    hY.isClosedEmbedding_subtypeVal
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
    obtain ⟨z, rfl⟩ := mk_surjective z
    rw [pullback_mk, ← map_zero mk] at hz
    rw [(injective_iff_map_eq_zero _).1
      (RelativeK0.map_injective_of_fullyFaithful_patchingFunctor h) z (mk_injective hY hz),
      map_zero]
  · intro z
    obtain ⟨z, rfl⟩ := mk_surjective z
    obtain ⟨z, rfl⟩ := RelativeK0.map_surjective_of_fullyFaithful_patchingFunctor h z
    exact ⟨mk z, pullback_mk f hf z⟩

variable (𝕜) in
/-- The excision isomorphism `K(X', Y') ≃+ K(X, Y)`, given by pullback along a map of compact pairs
`f : (X, Y) → (X', Y')`, with `X` an R₁ space, `X'` Hausdorff and `Y'` closed, that is a bijection
from `X ∖ Y` onto `X' ∖ Y'`. -/
noncomputable def excisionAddEquiv (f : C(X, X')) (hf : Set.MapsTo f Y Y') (hY' : IsClosed Y')
    (hbij : Set.BijOn f Yᶜ Y'ᶜ) :
    RelativeTopologicalKZero 𝕜 X' Y' ≃+ RelativeTopologicalKZero 𝕜 X Y :=
  .ofBijective (pullback 𝕜 f hf) (pullback_bijective_of_bijOn f hf hY' hbij)

@[simp]
theorem excisionAddEquiv_apply (f : C(X, X')) (hf : Set.MapsTo f Y Y') (hY' : IsClosed Y')
    (hbij : Set.BijOn f Yᶜ Y'ᶜ) (z : RelativeTopologicalKZero 𝕜 X' Y') :
    excisionAddEquiv 𝕜 f hf hY' hbij z = pullback 𝕜 f hf z := (rfl)

@[simp]
theorem excisionAddEquiv_symm_pullback (f : C(X, X')) (hf : Set.MapsTo f Y Y') (hY' : IsClosed Y')
    (hbij : Set.BijOn f Yᶜ Y'ᶜ) (z : RelativeTopologicalKZero 𝕜 X' Y') :
    (excisionAddEquiv 𝕜 f hf hY' hbij).symm (pullback 𝕜 f hf z) = z :=
  (excisionAddEquiv 𝕜 f hf hY' hbij).symm_apply_apply z

/-- Pulling back the image of a class under the inverse of the excision isomorphism returns the
class. -/
@[simp]
theorem pullback_excisionAddEquiv_symm (f : C(X, X')) (hf : Set.MapsTo f Y Y') (hY' : IsClosed Y')
    (hbij : Set.BijOn f Yᶜ Y'ᶜ) (z : RelativeTopologicalKZero 𝕜 X Y) :
    pullback 𝕜 f hf ((excisionAddEquiv 𝕜 f hf hY' hbij).symm z) = z :=
  (excisionAddEquiv 𝕜 f hf hY' hbij).apply_symm_apply z

end Excision

/-- **Excision for closed subspaces.** If a compact Hausdorff space `X` is the union of closed
subspaces `Z` and `Y`, then restriction `K(X, Y) → K(Z, Z ∩ Y)` is bijective. -/
theorem pullback_subtypeVal_bijective [T2Space X] {Z : Set X} (hZ : IsClosed Z) (hY : IsClosed Y)
    (h : Z ∪ Y = Set.univ) :
    Function.Bijective (pullback 𝕜 (.subtypeVal Z) (Set.mapsTo_preimage Subtype.val Y)) := by
  have := isCompact_iff_compactSpace.1 hZ.isCompact
  refine pullback_bijective_of_bijOn _ _ hY ⟨fun _ hx ↦ hx, Subtype.val_injective.injOn, ?_⟩
  intro x hx
  exact ⟨⟨x, (h.superset (Set.mem_univ x)).resolve_right hx⟩, hx, rfl⟩

/-! ### Comparison with the reduced group of the quotient -/

section Quotient

variable [R1Space X] {Z : Type u'} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {z₀ : Z}

variable (𝕜) in
/-- **Comparison with the reduced group of a quotient.** Let `p : X → Z` be a map from a compact
R₁ space to a compact Hausdorff space that collapses `Y` to the point `z₀` and is a bijection from
`X ∖ Y` onto `Z ∖ {z₀}`. Then `K(X, Y)` is the reduced `K⁰` of `Z` at `z₀`: pullback along `p`
identifies `K(Z, {z₀})` with `K(X, Y)`, and `K(Z, {z₀})` is the reduced group. For a nonempty `Y`
such a `Z` is the quotient `X/Y`. -/
noncomputable def addEquivReducedOfBijOn (p : C(X, Z)) (hp : Set.MapsTo p Y {z₀})
    (hbij : Set.BijOn p Yᶜ {z₀}ᶜ) :
    RelativeTopologicalKZero 𝕜 X Y ≃+ TopologicalKZero.reduced 𝕜 z₀ :=
  (excisionAddEquiv 𝕜 p hp isClosed_singleton hbij).symm.trans (addEquivReduced 𝕜 z₀)

/-- On classes pulled back from `(Z, {z₀})` the comparison is the one for the based space `Z`. -/
@[simp]
theorem addEquivReducedOfBijOn_pullback (p : C(X, Z)) (hp : Set.MapsTo p Y {z₀})
    (hbij : Set.BijOn p Yᶜ {z₀}ᶜ) (z : RelativeTopologicalKZero 𝕜 Z {z₀}) :
    addEquivReducedOfBijOn 𝕜 p hp hbij (pullback 𝕜 p hp z) = addEquivReduced 𝕜 z₀ z :=
  congrArg (addEquivReduced 𝕜 z₀) (excisionAddEquiv_symm_pullback p hp isClosed_singleton hbij z)

/-- The inverse of the comparison is pullback of pairs along the collapse map. -/
@[simp]
theorem addEquivReducedOfBijOn_symm_apply (p : C(X, Z)) (hp : Set.MapsTo p Y {z₀})
    (hbij : Set.BijOn p Yᶜ {z₀}ᶜ) (a : TopologicalKZero.reduced 𝕜 z₀) :
    (addEquivReducedOfBijOn 𝕜 p hp hbij).symm a =
      pullback 𝕜 p hp ((addEquivReduced 𝕜 z₀).symm a) := (rfl)

/-- Under the comparison, the difference map `K(X, Y) → K⁰(X)` is pullback along the collapse
map. -/
@[simp]
theorem topologicalKZeroPullback_addEquivReducedOfBijOn (p : C(X, Z)) (hp : Set.MapsTo p Y {z₀})
    (hbij : Set.BijOn p Yᶜ {z₀}ᶜ) (z : RelativeTopologicalKZero 𝕜 X Y) :
    TopologicalKZero.pullback 𝕜 p (addEquivReducedOfBijOn 𝕜 p hp hbij z) =
      toTopologicalKZero 𝕜 X Y z := by
  obtain ⟨z, rfl⟩ := (pullback_bijective_of_bijOn p hp isClosed_singleton hbij).2 z
  rw [addEquivReducedOfBijOn_pullback, coe_addEquivReduced, toTopologicalKZero_pullback]

/-- **Naturality of the comparison.** Let `p : X → Z` and `p' : X' → Z'` collapse `Y` and `Y'` to
the points `z₀` and `z₀'`, and let `f : (X, Y) → (X', Y')` and `g : (Z, z₀) → (Z', z₀')` satisfy
`g ∘ p = p' ∘ f`. Then the comparisons turn pullback along `f` into pullback along `g`. -/
theorem addEquivReducedOfBijOn_naturality {X' : Type*} [TopologicalSpace X'] [CompactSpace X']
    [R1Space X'] {Y' : Set X'} {Z' : Type*} [TopologicalSpace Z'] [CompactSpace Z'] [T2Space Z']
    {z₀' : Z'} {p : C(X, Z)} (hp : Set.MapsTo p Y {z₀}) (hbij : Set.BijOn p Yᶜ {z₀}ᶜ)
    {p' : C(X', Z')} (hp' : Set.MapsTo p' Y' {z₀'}) (hbij' : Set.BijOn p' Y'ᶜ {z₀'}ᶜ)
    {f : C(X, X')} (hf : Set.MapsTo f Y Y') {g : C(Z, Z')} (hg : g z₀ = z₀')
    (h : g.comp p = p'.comp f) (z : RelativeTopologicalKZero 𝕜 X' Y') :
    (addEquivReducedOfBijOn 𝕜 p hp hbij (pullback 𝕜 f hf z) : TopologicalKZero 𝕜 Z) =
      TopologicalKZero.pullback 𝕜 g (addEquivReducedOfBijOn 𝕜 p' hp' hbij' z) := by
  obtain ⟨w, rfl⟩ := (pullback_bijective_of_bijOn p' hp' isClosed_singleton hbij').2 z
  have hw : pullback 𝕜 f hf (pullback 𝕜 p' hp' w) =
      pullback 𝕜 p hp (pullback 𝕜 g (Set.mapsTo_singleton.2 hg) w) := by
    simp only [pullback_pullback, h]
  rw [hw, addEquivReducedOfBijOn_pullback, addEquivReducedOfBijOn_pullback, coe_addEquivReduced,
    coe_addEquivReduced, toTopologicalKZero_pullback]

/-- **The exact sequence of a quotient.** Let `p : X → Z` be a map from a compact R₁ space to a
compact Hausdorff space that collapses `Y` to the point `z₀` and is a bijection from `X ∖ Y` onto
`Z ∖ {z₀}`. Then `Kred(Z) → K⁰(X) → K⁰(Y)` is exact at `K⁰(X)`. -/
theorem exact_reduced_topologicalKZeroPullback (p : C(X, Z)) (hp : Set.MapsTo p Y {z₀})
    (hbij : Set.BijOn p Yᶜ {z₀}ᶜ) :
    Function.Exact (fun a : TopologicalKZero.reduced 𝕜 z₀ ↦ TopologicalKZero.pullback 𝕜 p a)
      (TopologicalKZero.pullback 𝕜 (.subtypeVal Y)) := by
  have hY : IsClosed Y := by
    rw [← hp.preimage_eq_of_mapsTo_compl hbij.mapsTo]
    exact isClosed_singleton.preimage p.continuous
  have := isCompact_iff_compactSpace.1 hY.isCompact
  intro a
  rw [exact_toTopologicalKZero_topologicalKZeroPullback a]
  refine ((addEquivReducedOfBijOn 𝕜 p hp hbij).surjective.exists.trans ?_).symm
  simp

end Quotient

/-! ### The pointed quotient of a pair -/

section PairQuotient

open TopPair

variable [T2Space X]

-- The ambient space of the pair `ofSubset (X := TopCat.of X) Y` is `X` only after unfolding
-- `ofSubset` and `TopCat.of`, so the proofs below give `X` explicitly, for unification and instance
-- search to work with `X`.

variable (𝕜) in
/-- **`K(X, Y)` is the reduced group of the quotient `X/Y`.** For a closed subspace `Y` of a compact
Hausdorff space `X`, pullback along the collapse `X → X/Y` identifies `K(X, Y)` with the reduced
`K⁰` of the pointed quotient, based at the image of `Y`. For `Y = ∅` the quotient is `X` with a
disjoint basepoint. -/
noncomputable def addEquivReducedQuotient (hY : IsClosed Y) :
    RelativeTopologicalKZero 𝕜 X Y ≃+
      TopologicalKZero.reduced 𝕜 (ofSubset (X := TopCat.of X) Y).ordinaryPairQuotientBasepoint :=
  have := hY.t2Space_ordinaryPairQuotient
  addEquivReducedOfBijOn 𝕜 (ofSubset (X := TopCat.of X) Y).ordinaryPairQuotientπ.hom
    (mapsTo_ordinaryPairQuotientπ_ofSubset _) (bijOn_ordinaryPairQuotientπ_ofSubset (X := .of X) Y)

/-- On classes pulled back from `(X/Y, Y/Y)` the comparison is the one for the based space
`X/Y`. -/
@[simp]
theorem addEquivReducedQuotient_pullback (hY : IsClosed Y)
    (z : RelativeTopologicalKZero 𝕜 (ofSubset (X := TopCat.of X) Y).ordinaryPairQuotient
      {(ofSubset (X := TopCat.of X) Y).ordinaryPairQuotientBasepoint}) :
    addEquivReducedQuotient 𝕜 hY
      (pullback 𝕜 (ofSubset (X := TopCat.of X) Y).ordinaryPairQuotientπ.hom
        (mapsTo_ordinaryPairQuotientπ_ofSubset (X := .of X) Y) z) = addEquivReduced 𝕜 _ z :=
  have := hY.t2Space_ordinaryPairQuotient
  addEquivReducedOfBijOn_pullback (X := X)
    (ofSubset (X := TopCat.of X) Y).ordinaryPairQuotientπ.hom _
    (bijOn_ordinaryPairQuotientπ_ofSubset (X := .of X) Y) z

/-- The inverse of the comparison is pullback of pairs along the collapse map. -/
@[simp]
theorem addEquivReducedQuotient_symm_apply (hY : IsClosed Y)
    (a : TopologicalKZero.reduced 𝕜
      (ofSubset (X := TopCat.of X) Y).ordinaryPairQuotientBasepoint) :
    (addEquivReducedQuotient 𝕜 hY).symm a =
      pullback 𝕜 (ofSubset (X := TopCat.of X) Y).ordinaryPairQuotientπ.hom
        (mapsTo_ordinaryPairQuotientπ_ofSubset (X := .of X) Y) ((addEquivReduced 𝕜 _).symm a) :=
  (rfl)

/-- Under the comparison, the difference map `K(X, Y) → K⁰(X)` is pullback along the collapse
map. -/
@[simp]
theorem topologicalKZeroPullback_addEquivReducedQuotient (hY : IsClosed Y)
    (z : RelativeTopologicalKZero 𝕜 X Y) :
    TopologicalKZero.pullback 𝕜 (ofSubset (X := TopCat.of X) Y).ordinaryPairQuotientπ.hom
      (addEquivReducedQuotient 𝕜 hY z) = toTopologicalKZero 𝕜 X Y z :=
  have := hY.t2Space_ordinaryPairQuotient
  topologicalKZeroPullback_addEquivReducedOfBijOn (X := X)
    (ofSubset (X := TopCat.of X) Y).ordinaryPairQuotientπ.hom _
    (bijOn_ordinaryPairQuotientπ_ofSubset (X := .of X) Y) z

/-- For a closed subspace `Y` of a compact Hausdorff space `X`, every class of `K(X, Y)` is pulled
back from a compact Hausdorff space `A` relative to a point `a₀`. -/
theorem exists_pullback_singleton_eq (hY : IsClosed Y) (a : RelativeTopologicalKZero 𝕜 X Y) :
    ∃ (A : Type u) (_ : TopologicalSpace A) (_ : CompactSpace A) (_ : T2Space A) (a₀ : A)
      (f : C(X, A)) (hf : Set.MapsTo f Y {a₀}) (α : RelativeTopologicalKZero 𝕜 A {a₀}),
        pullback 𝕜 f hf α = a :=
  ⟨_, _, inferInstance, hY.t2Space_ordinaryPairQuotient, _, _, _, _,
    (addEquivReducedQuotient_symm_apply hY _).symm.trans
      ((addEquivReducedQuotient 𝕜 hY).symm_apply_apply a)⟩

/-- **Naturality of the comparison.** For a map `f : (X, Y) → (X', Y')` of compact Hausdorff pairs
with closed subspaces, the comparisons turn pullback along `f` into pullback along the induced map
`X/Y → X'/Y'`. -/
@[simp]
theorem addEquivReducedQuotient_pullback_ofSubsetMap (hY : IsClosed Y) {X' : Type u}
    [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] {Y' : Set X'} (hY' : IsClosed Y')
    (f : C(X, X')) (hf : Set.MapsTo f Y Y') (z : RelativeTopologicalKZero 𝕜 X' Y') :
    (addEquivReducedQuotient 𝕜 hY (pullback 𝕜 f hf z) :
      TopologicalKZero 𝕜 (ofSubset (X := TopCat.of X) Y).ordinaryPairQuotient) =
      TopologicalKZero.pullback 𝕜
        (ordinaryPairQuotientMap (ofSubsetMap (TopCat.ofHom f) hf)).hom
        (addEquivReducedQuotient 𝕜 hY' z) :=
  have := hY.t2Space_ordinaryPairQuotient
  have := hY'.t2Space_ordinaryPairQuotient
  addEquivReducedOfBijOn_naturality (X := X) (X' := X')
    (p := (ofSubset (X := TopCat.of X) Y).ordinaryPairQuotientπ.hom)
    (p' := (ofSubset (X := TopCat.of X') Y').ordinaryPairQuotientπ.hom)
    _ (bijOn_ordinaryPairQuotientπ_ofSubset (X := .of X) Y)
    _ (bijOn_ordinaryPairQuotientπ_ofSubset (X := .of X') Y') hf
    (ordinaryPairQuotientMap_basepoint _)
    (congrArg TopCat.Hom.hom ((ordinaryPairQuotientπ_naturality _).trans
      (congrArg (· ≫ _) (ofSubsetMap_fst _ hf)))) z

/-- **The exact sequence `Kred(X/Y) → K⁰(X) → K⁰(Y)`** of a closed subspace `Y` of a compact
Hausdorff space `X`. -/
theorem exact_reduced_topologicalKZeroPullback_ordinaryPairQuotient (hY : IsClosed Y) :
    Function.Exact
      (fun a : TopologicalKZero.reduced 𝕜
          (ofSubset (X := TopCat.of X) Y).ordinaryPairQuotientBasepoint ↦
        TopologicalKZero.pullback 𝕜 (ofSubset (X := TopCat.of X) Y).ordinaryPairQuotientπ.hom a)
      (TopologicalKZero.pullback 𝕜 (.subtypeVal Y)) :=
  have := hY.t2Space_ordinaryPairQuotient
  exact_reduced_topologicalKZeroPullback (X := X)
    (ofSubset (X := TopCat.of X) Y).ordinaryPairQuotientπ.hom
    (mapsTo_ordinaryPairQuotientπ_ofSubset _) (bijOn_ordinaryPairQuotientπ_ofSubset (X := .of X) Y)

end PairQuotient

end TauCeti.RelativeTopologicalKZero
