/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.Collapse
public import TauCeti.Topology.KTheory.Relative.Exact
public import TauCeti.Topology.KTheory.Relative.Pullback

import TauCeti.CategoryTheory.GrothendieckGroup.Relative.Excision
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.ClosedExtension
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.IdempotentComplete
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Patching

/-!
# Excision for relative `K⁰` and the reduced group of `X/Y`

Let `f : (X, Y) → (X', Y')` be a map of compact Hausdorff pairs, with `Y'` closed, that is a
bijection from `X ∖ Y` onto `X' ∖ Y'`. This file proves that, for real or complex bundles, pullback
`K(X', Y') → K(X, Y)` is an isomorphism
(`TauCeti.RelativeTopologicalKZero.bijective_pullback_of_bijOn`). There are two main cases.

* If `X = Z ∪ Y` for closed subspaces `Z` and `Y`, then `K(X, Y) ≅ K(Z, Z ∩ Y)`
  (`TauCeti.RelativeTopologicalKZero.bijective_pullback_subtypeVal`).
* Collapsing `Y` to a point gives `K(X, Y) ≅ K(X/Y, Y/Y)`, and the relative group of a based space
  is its reduced group, so `K(X, Y) ≅ Kred(X/Y)`
  (`TauCeti.RelativeTopologicalKZero.addEquivReducedQuotient`).

In the second case `X/Y` is the one-point compactification of `X ∖ Y`, based at `∞`. For a nonempty
`Y` this is the topological quotient (`TauCeti.isQuotientMap_collapseClosed`), and for empty `Y` it
is `X` with a disjoint basepoint, which is the usual convention. The comparison is also stated for
any compact Hausdorff based space `(Z, z₀)` with a map `X → Z` that sends `Y` to `z₀` and `X ∖ Y`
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
  `TauCeti.RelativeTopologicalKZero.mk_injective`: for a closed subspace of a compact Hausdorff
  space, homotopy imposes no further relation.
* `TauCeti.RelativeTopologicalKZero.bijective_pullback_of_bijOn`: excision.
* `TauCeti.RelativeTopologicalKZero.exact_reduced_topologicalKZeroPullback`,
  `TauCeti.RelativeTopologicalKZero.exact_topologicalKZeroPullback_collapseClosed`: exactness of
  `Kred(X/Y) → K⁰(X) → K⁰(Y)`.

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

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {Y : Set X}

/-! ### Homotopies do not change stable classes -/

/-- For a closed subspace `Y` of a compact Hausdorff space, the homotopy relations already hold in
the relative group of the restriction functor. -/
theorem homotopySubgroup_eq_bot (hY : IsClosed Y) : homotopySubgroup (𝕜 := 𝕜) Y = ⊥ := by
  refine eq_bot_iff.2 (homotopySubgroup_le_iff.2 fun A D σ₀ σ₁ h ↦ ?_)
  obtain ⟨γ, rfl⟩ := exists_mapIso_trans_eq_of_finiteRankAtlasHomotopic hY h
  rw [AddSubgroup.mem_bot, RelativeK0.of_trans, RelativeK0.of_mapIso, zero_add, sub_self]

/-- For a closed subspace `Y` of a compact Hausdorff space, the relative group of the restriction
functor maps injectively to `K(X, Y)`. -/
theorem mk_injective (hY : IsClosed Y) :
    Function.Injective (mk : RelativeK0.{max u v} (restrictFunctor 𝕜 X Y) → _) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  rwa [mk_eq_zero_iff, homotopySubgroup_eq_bot hY, AddSubgroup.mem_bot] at hz

/-! ### Excision -/

section Excision

variable {X' : Type u'} [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] {Y' : Set X'}

/-- **Excision.** Let `f : (X, Y) → (X', Y')` be a map of compact Hausdorff pairs, with `Y'` closed,
that is a bijection from `X ∖ Y` onto `X' ∖ Y'`. Then pullback `K(X', Y') → K(X, Y)` is
bijective. -/
theorem bijective_pullback_of_bijOn (f : C(X, X')) (hf : Set.MapsTo f Y Y') (hY' : IsClosed Y')
    (hbij : Set.BijOn f Yᶜ Y'ᶜ) : Function.Bijective (pullback 𝕜 f hf) := by
  have hY : IsClosed Y :=
    (Set.ext fun _ ↦ hf.mem_iff hbij.mapsTo : f ⁻¹' Y' = Y) ▸ hY'.preimage f.continuous
  have hq : IsQuotientMap (Sum.elim f (Subtype.val : Y' → X')) := by
    refine (f.continuous.isClosedMap.sumElim hY'.isClosedMap_subtypeVal).isQuotientMap
      (f.continuous.sumElim continuous_subtypeVal) fun x ↦ ?_
    by_cases hx : x ∈ Y'
    · exact ⟨.inr ⟨x, hx⟩, rfl⟩
    · obtain ⟨y, -, rfl⟩ := hbij.surjOn hx
      exact ⟨.inl y, rfl⟩
  obtain ⟨h⟩ := nonempty_fullyFaithful_patchingFunctor (𝕜 := 𝕜) f hf hbij hq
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
/-- The excision isomorphism `K(X', Y') ≃+ K(X, Y)`, given by pullback along a map of compact
Hausdorff pairs `f : (X, Y) → (X', Y')`, with `Y'` closed, that is a bijection from `X ∖ Y` onto
`X' ∖ Y'`. -/
noncomputable def excisionAddEquiv (f : C(X, X')) (hf : Set.MapsTo f Y Y') (hY' : IsClosed Y')
    (hbij : Set.BijOn f Yᶜ Y'ᶜ) :
    RelativeTopologicalKZero 𝕜 X' Y' ≃+ RelativeTopologicalKZero 𝕜 X Y :=
  .ofBijective (pullback 𝕜 f hf) (bijective_pullback_of_bijOn f hf hY' hbij)

@[simp]
theorem excisionAddEquiv_apply (f : C(X, X')) (hf : Set.MapsTo f Y Y') (hY' : IsClosed Y')
    (hbij : Set.BijOn f Yᶜ Y'ᶜ) (z : RelativeTopologicalKZero 𝕜 X' Y') :
    excisionAddEquiv 𝕜 f hf hY' hbij z = pullback 𝕜 f hf z := (rfl)

@[simp]
theorem excisionAddEquiv_symm_pullback (f : C(X, X')) (hf : Set.MapsTo f Y Y') (hY' : IsClosed Y')
    (hbij : Set.BijOn f Yᶜ Y'ᶜ) (z : RelativeTopologicalKZero 𝕜 X' Y') :
    (excisionAddEquiv 𝕜 f hf hY' hbij).symm (pullback 𝕜 f hf z) = z :=
  (excisionAddEquiv 𝕜 f hf hY' hbij).symm_apply_apply z

end Excision

/-- **Excision for closed subspaces.** If a compact Hausdorff space `X` is the union of closed
subspaces `Z` and `Y`, then restriction `K(X, Y) → K(Z, Z ∩ Y)` is bijective. -/
theorem bijective_pullback_subtypeVal {Z : Set X} (hZ : IsClosed Z) (hY : IsClosed Y)
    (h : Z ∪ Y = Set.univ) :
    Function.Bijective (pullback 𝕜 (.subtypeVal Z) (Set.mapsTo_preimage Subtype.val Y)) := by
  have := isCompact_iff_compactSpace.1 hZ.isCompact
  refine bijective_pullback_of_bijOn _ _ hY ⟨fun _ hx ↦ hx, Subtype.val_injective.injOn, ?_⟩
  intro x hx
  exact ⟨⟨x, (h.superset (Set.mem_univ x)).resolve_right hx⟩, hx, rfl⟩

/-! ### Comparison with the reduced group of the quotient -/

section Quotient

variable {Z : Type u'} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {z₀ : Z}

variable (𝕜) in
/-- **Comparison with the reduced group of a quotient.** Let `p : X → Z` be a map of compact
Hausdorff spaces that collapses `Y` to the point `z₀` and is a bijection from `X ∖ Y` onto
`Z ∖ {z₀}`. Then `K(X, Y)` is the reduced `K⁰` of `Z` at `z₀`: pullback along `p` identifies
`K(Z, {z₀})` with `K(X, Y)`, and `K(Z, {z₀})` is the reduced group. For a nonempty `Y` such a `Z` is
the quotient `X/Y`. -/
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
  obtain ⟨z, rfl⟩ := (bijective_pullback_of_bijOn p hp isClosed_singleton hbij).2 z
  rw [addEquivReducedOfBijOn_pullback, coe_addEquivReduced, toTopologicalKZero_pullback]

/-- **The exact sequence of a quotient.** Let `p : X → Z` be a map of compact Hausdorff spaces that
collapses `Y` to the point `z₀` and is a bijection from `X ∖ Y` onto `Z ∖ {z₀}`. Then
`Kred(Z) → K⁰(X) → K⁰(Y)` is exact at `K⁰(X)`. -/
theorem exact_reduced_topologicalKZeroPullback (p : C(X, Z)) (hp : Set.MapsTo p Y {z₀})
    (hbij : Set.BijOn p Yᶜ {z₀}ᶜ) :
    Function.Exact (fun a : TopologicalKZero.reduced 𝕜 z₀ ↦ TopologicalKZero.pullback 𝕜 p a)
      (TopologicalKZero.pullback 𝕜 (.subtypeVal Y)) := by
  have hY : IsClosed Y :=
    (Set.ext fun _ ↦ hp.mem_iff hbij.mapsTo : p ⁻¹' {z₀} = Y) ▸
      isClosed_singleton.preimage p.continuous
  have := isCompact_iff_compactSpace.1 hY.isCompact
  intro a
  rw [exact_toTopologicalKZero_topologicalKZeroPullback a]
  refine ((addEquivReducedOfBijOn 𝕜 p hp hbij).surjective.exists.trans ?_).symm
  simp

end Quotient

/-! ### The quotient as a one-point compactification -/

section OnePoint

open OnePoint

variable (𝕜) in
/-- **`K(X, Y)` is the reduced group of the quotient `X/Y`.** For a closed subspace `Y` of a compact
Hausdorff space `X`, pullback along the collapse `X → X/Y` identifies `K(X, Y)` with the reduced
`K⁰` of the quotient, based at the image of `Y`. The quotient is taken in the form of the one-point
compactification of `X ∖ Y`, so that for `Y = ∅` it is `X` with a disjoint basepoint. -/
noncomputable def addEquivReducedQuotient (hY : IsClosed Y) :
    RelativeTopologicalKZero 𝕜 X Y ≃+ TopologicalKZero.reduced 𝕜 (∞ : OnePoint ↥Yᶜ) :=
  have := hY.t2Space_onePoint_compl
  addEquivReducedOfBijOn 𝕜 (collapseClosed hY) (mapsTo_collapseClosed hY)
    (bijOn_collapseClosed hY)

/-- On classes pulled back from `(X/Y, ∞)` the comparison is the one for the based space `X/Y`. -/
@[simp]
theorem addEquivReducedQuotient_pullback (hY : IsClosed Y)
    (z : RelativeTopologicalKZero 𝕜 (OnePoint ↥Yᶜ) {∞}) :
    addEquivReducedQuotient 𝕜 hY
      (pullback 𝕜 (collapseClosed hY) (mapsTo_collapseClosed hY) z) = addEquivReduced 𝕜 ∞ z :=
  have := hY.t2Space_onePoint_compl
  addEquivReducedOfBijOn_pullback _ _ (bijOn_collapseClosed hY) z

/-- The inverse of the comparison is pullback of pairs along the collapse map. -/
@[simp]
theorem addEquivReducedQuotient_symm_apply (hY : IsClosed Y)
    (a : TopologicalKZero.reduced 𝕜 (∞ : OnePoint ↥Yᶜ)) :
    (addEquivReducedQuotient 𝕜 hY).symm a = pullback 𝕜 (collapseClosed hY)
      (mapsTo_collapseClosed hY) ((addEquivReduced 𝕜 ∞).symm a) := (rfl)

/-- Under the comparison, the difference map `K(X, Y) → K⁰(X)` is pullback along the collapse
map. -/
@[simp]
theorem topologicalKZeroPullback_addEquivReducedQuotient (hY : IsClosed Y)
    (z : RelativeTopologicalKZero 𝕜 X Y) :
    TopologicalKZero.pullback 𝕜 (collapseClosed hY) (addEquivReducedQuotient 𝕜 hY z) =
      toTopologicalKZero 𝕜 X Y z :=
  have := hY.t2Space_onePoint_compl
  topologicalKZeroPullback_addEquivReducedOfBijOn _ _ (bijOn_collapseClosed hY) z

/-- **The exact sequence `Kred(X/Y) → K⁰(X) → K⁰(Y)`** of a closed subspace `Y` of a compact
Hausdorff space `X`, with the quotient in the form of the one-point compactification of `X ∖ Y`. -/
theorem exact_topologicalKZeroPullback_collapseClosed (hY : IsClosed Y) :
    Function.Exact (fun a : TopologicalKZero.reduced 𝕜 (∞ : OnePoint ↥Yᶜ) ↦
      TopologicalKZero.pullback 𝕜 (collapseClosed hY) a)
        (TopologicalKZero.pullback 𝕜 (.subtypeVal Y)) :=
  have := hY.t2Space_onePoint_compl
  exact_reduced_topologicalKZeroPullback _ (mapsTo_collapseClosed hY) (bijOn_collapseClosed hY)

end OnePoint

end TauCeti.RelativeTopologicalKZero
