/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.Relative.Pullback
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Complement

import TauCeti.CategoryTheory.GrothendieckGroup.Relative.StableIso
import TauCeti.Topology.KTheory.Relative.Excision
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.ClosedExtension

/-!
# The exact sequence of a triple in relative topological `K⁰`

For subsets `Z ⊆ Y` of a space `X`, with `Z` closed in `X` and `Y` compact Hausdorff, or more
generally paracompact and R₁ such that every bundle over `Y` is a direct summand of the restriction
of a bundle over `X`, the sequence

```text
K(X, Y) ──▶ K(X, Z) ──▶ K(Y, Z)
```

of restriction maps is exact for real and complex bundles
(`TauCeti.RelativeTopologicalKZero.exact_mapOfSubset_pullback_subtypeVal`). For `Z = ∅` it is,
up to the isomorphisms `TauCeti.RelativeTopologicalKZero.toTopologicalKZeroEquivOfIsEmpty`, the
sequence `K(X, Y) → K⁰(X) → K⁰(Y)` of
`TauCeti.RelativeTopologicalKZero.exact_toTopologicalKZero_topologicalKZeroPullback`.

The proof represents a class in the kernel of pullback along a map of pairs
`f : (X, Y) → (X', Y')`. After adding an identity triple, such a class is given by a triple
`(E, F, σ)` over `(X', Y')` for which the pullback of `σ` to `Y` extends to an isomorphism
`f* E ≅ f* F` over `X`
(`TauCeti.RelativeTopologicalKZero.exists_eq_of_and_fiberMap_eq_of_pullback_eq_zero`). For the
inclusion `(Y, Z) → (X, Z)` this extension is an isomorphism over `Y`, that is a triple over
`(X, Y)`.

## Main results

* `TauCeti.RelativeTopologicalKZero.exists_eq_of_and_fiberMap_eq_of_pullback_eq_zero`:
  representatives of the kernel of a pullback map.
* `TauCeti.RelativeTopologicalKZero.exact_mapOfSubset_pullback_subtypeVal`: the exact sequence of a
  triple.
* `TauCeti.RelativeTopologicalKZero.exact_mapOfSubset_pullback_of_bijOn`: the same sequence with
  `(Y, Z)` replaced by a compact R₁ pair that maps to it by a relative bijection, for `Y` compact
  Hausdorff.
* `TauCeti.RelativeTopologicalKZero.exists_toTopologicalKZero_union_eq`: a class of `K⁰(X)` that
  vanishes on the compact subspaces `Y` and `Z` comes from `K(X, Y ∪ Z)`, if
  `K(Z, Y ∩ Z) → K⁰(Z)` is injective.
* `TauCeti.RelativeTopologicalKZero.exists_toTopologicalKZero_union_eq_of_retraction`: the same if
  `Y` is a retract of `X` by a retraction that preserves `Z`.

## References

* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), Chapter II, §§2–4.
* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), Proposition 2.9.
-/

public section

open CategoryTheory

namespace TauCeti.RelativeTopologicalKZero

open FiniteRankAtlas

universe u u' v

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X]

/-- **Representatives of the kernel of a pullback map.** Let `f : (X, Y) → (X', Y')` be a map of
pairs with `X` paracompact and R₁ and `Y` closed, such that every bundle over `X` is a direct
summand of a pullback along `f`; for a compact R₁ space `X` this holds by an instance. A class in
`K(X', Y')` whose pullback to `K(X, Y)` vanishes is represented by a triple `(E, F, σ)` for which
the pullback of `σ` to `Y` is the restriction of an isomorphism `f* E ≅ f* F` over `X`. -/
theorem exists_eq_of_and_fiberMap_eq_of_pullback_eq_zero [ParacompactSpace X] [R1Space X]
    {Y : Set X} (hY : IsClosed Y) {X' : Type u'} [TopologicalSpace X'] {Y' : Set X'} (f : C(X, X'))
    (hf : Set.MapsTo f Y Y') [(pullbackFunctor 𝕜 f).IsSummandDense]
    {z : RelativeTopologicalKZero 𝕜 X' Y'} (hz : pullback 𝕜 f hf z = 0) :
    ∃ (A D : FiniteRankAtlas 𝕜 X')
      (σ : (restrictFunctor 𝕜 X' Y').obj A ≅ (restrictFunctor 𝕜 X' Y').obj D)
      (γ : A.pullback f ≅ D.pullback f), z = of ⟨A, D, σ⟩ ∧
        ∀ y : Y, γ.hom.fiberMap y = σ.hom.fiberMap ⟨f y, hf y.property⟩ := by
  obtain ⟨z, rfl⟩ := mk_surjective z
  rw [pullback_mk, ← map_zero mk] at hz
  have := full_pullbackFunctor_of_isClosedEmbedding (𝕜 := 𝕜) (i := .subtypeVal Y)
    hY.isClosedEmbedding_subtypeVal
  obtain ⟨⟨A, D, σ⟩, γ, rfl, h⟩ :=
    RelativeK0.exists_eq_of_and_mapIso_eq_of_map_eq_zero (mk_injective hY hz)
  refine ⟨A, D, σ, γ, mk_of _, fun y ↦ ?_⟩
  -- Pulling back along `f` and restricting to `Y` is literally restricting to `Y'` and pulling back
  -- along `Y → Y'` (`FiniteRankAtlas.pullback_comp`), so the lemmas on fibre maps are applied by
  -- unification.
  exact (fiberMap_pullbackMap (.subtypeVal Y) γ.hom y).symm.trans <|
    (congrArg (fun k ↦ Hom.fiberMap k.hom y)
      (h.trans (tripleMap_pullbackFunctor_obj_iso f hf σ))).trans <|
      fiberMap_pullbackMap ⟨hf.restrict f Y Y', f.continuous.restrict hf⟩ σ.hom y

/-- **The exact sequence of a triple.** For `Z ⊆ Y ⊆ X` with `Z` closed in `X` and `Y` paracompact
and R₁, such that every bundle over `Y` is a direct summand of the restriction of a bundle over `X`,
the sequence `K(X, Y) → K(X, Z) → K(Y, Z)` is exact at `K(X, Z)`. The hypotheses on `Y` hold by
instances when `Y` is a compact R₁ space, in particular for closed subspaces of a compact Hausdorff
space. -/
theorem exact_mapOfSubset_pullback_subtypeVal {Y Z : Set X} [ParacompactSpace Y] [R1Space Y]
    [(restrictFunctor 𝕜 X Y).IsSummandDense] (hZ : IsClosed Z) (hZY : Z ⊆ Y) :
    Function.Exact (mapOfSubset 𝕜 hZY)
      (pullback 𝕜 (.subtypeVal Y) (Set.mapsTo_preimage Subtype.val Z)) := by
  refine fun z ↦ ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨A, D, σ, γ, rfl, h⟩ := exists_eq_of_and_fiberMap_eq_of_pullback_eq_zero
      (hZ.preimage continuous_subtypeVal) (.subtypeVal Y) (Set.mapsTo_preimage _ Z) hz
    -- Restriction to `Y` is by definition pullback along the inclusion, so `γ` is a triple over
    -- `(X, Y)`. The fibres of all restrictions over `x` are literally those of `A` and `D`.
    refine ⟨of ⟨A, D, γ⟩, (mapOfSubset_of hZY γ).trans ?_⟩
    refine congrArg (fun τ ↦ of ⟨A, D, τ⟩) (Iso.ext (FiniteRankAtlas.hom_ext fun x ↦ ?_))
    exact (fiberMap_pullbackMap (.inclusion hZY) γ.hom x).trans
      (h ⟨⟨x, hZY x.property⟩, x.property⟩)
  · rintro ⟨z, rfl⟩
    refine (pullback_mapOfSubset hZY _ _ z).trans ?_
    rw [pullback_eq_zero_of_mapsTo_univ _ _ fun x _ ↦ x.property, zero_apply]

/-- **The exact sequence of a triple, up to excision.** Let `Z ⊆ Y ⊆ X` with `Z` closed in `X` and
`Y` compact Hausdorff, and let `k : (W, V) → (Y, Z)` be a map from a compact R₁ pair that is a
bijection from `W ∖ V` onto `Y ∖ Z`. Then `K(X, Y) → K(X, Z) → K(W, V)` is exact at `K(X, Z)`. -/
theorem exact_mapOfSubset_pullback_of_bijOn {W : Type u'} [TopologicalSpace W] [CompactSpace W]
    [R1Space W] {V : Set W} {Y Z : Set X} [CompactSpace Y] [T2Space Y] (hZ : IsClosed Z)
    (hZY : Z ⊆ Y) (k : C(W, X)) (hk : Set.MapsTo k V Z)
    (hbij : Set.BijOn k Vᶜ (Y \ Z)) :
    Function.Exact (mapOfSubset 𝕜 hZY) (pullback 𝕜 k hk) := by
  have hkY (w : W) : k w ∈ Y := by
    by_cases h : w ∈ V
    exacts [hZY (hk h), (hbij.mapsTo h).1]
  let k' : C(W, Y) := ⟨fun w ↦ ⟨k w, hkY w⟩, by fun_prop⟩
  have hk' : Set.MapsTo k' V (Subtype.val ⁻¹' Z) := fun _ h ↦ hk h
  have hb : Function.Bijective (pullback 𝕜 k' hk') := by
    refine pullback_bijective_of_bijOn k' hk' (hZ.preimage continuous_subtypeVal)
      ⟨fun w hw ↦ (hbij.mapsTo hw).2, fun w hw w' hw' h ↦
        hbij.injOn hw hw' (congrArg Subtype.val h), fun y hy ↦ ?_⟩
    obtain ⟨w, hw, h⟩ := hbij.surjOn ⟨y.property, hy⟩
    exact ⟨w, hw, Subtype.ext h⟩
  have hc : (ContinuousMap.subtypeVal Y).comp k' = k := ContinuousMap.ext fun _ ↦ rfl
  intro z
  rw [← exact_mapOfSubset_pullback_subtypeVal hZ hZY z, ← map_eq_zero_iff _ hb.1]
  exact Iff.of_eq <| congrArg (· = 0) <|
    ((pullback_pullback (.subtypeVal Y) (Set.mapsTo_preimage _ Z) k' hk' z).trans
      (DFunLike.congr_fun (pullback_congr hc _ hk) z)).symm

/-- Let `Y` and `Z` be compact subspaces of a Hausdorff space `X` such that classes of
`K(Z, Y ∩ Z)` are determined by their difference class in `K⁰(Z)`. Then a class of `K⁰(X)` that
restricts to zero on `Y` and on `Z` is the difference class of an element of `K(X, Y ∪ Z)`. -/
theorem exists_toTopologicalKZero_union_eq [T2Space X] {Y Z : Set X} (hY : IsCompact Y)
    (hZ : IsCompact Z)
    (h : Function.Injective (toTopologicalKZero 𝕜 Z (Subtype.val ⁻¹' Y))) {a : TopologicalKZero 𝕜 X}
    (haY : TopologicalKZero.pullback 𝕜 (.subtypeVal Y) a = 0)
    (haZ : TopologicalKZero.pullback 𝕜 (.subtypeVal Z) a = 0) :
    ∃ z, toTopologicalKZero 𝕜 X (Y ∪ Z) z = a := by
  have := isCompact_iff_compactSpace.1 hY
  have := isCompact_iff_compactSpace.1 hZ
  have := isCompact_iff_compactSpace.1 (hY.union hZ)
  obtain ⟨b, rfl⟩ := (exact_toTopologicalKZero_topologicalKZeroPullback a).1 haY
  have hk : Set.MapsTo (ContinuousMap.subtypeVal Z) (Subtype.val ⁻¹' Y) Y := Set.mapsTo_preimage _ Y
  have hb : pullback 𝕜 (.subtypeVal Z) hk b = 0 := by
    refine (injective_iff_map_eq_zero _).1 h _ ?_
    rw [toTopologicalKZero_pullback, haZ]
  obtain ⟨z, rfl⟩ := (exact_mapOfSubset_pullback_of_bijOn hY.isClosed
    (Set.subset_union_left : Y ⊆ Y ∪ Z) (.subtypeVal Z) hk
    ⟨fun z hz ↦ ⟨.inr z.property, hz⟩, Subtype.val_injective.injOn,
      fun x hx ↦ ⟨⟨x, hx.1.resolve_left hx.2⟩, hx.2, rfl⟩⟩ b).1 hb
  exact ⟨z, (toTopologicalKZero_mapOfSubset _ z).symm⟩

/-- Let `Y` and `Z` be compact subspaces of a Hausdorff space `X`, and `s : X → Y` a retraction with
`s(Z) ⊆ Z`. Then a class of `K⁰(X)` that restricts to zero on `Y` and on `Z` is the difference class
of an element of `K(X, Y ∪ Z)`. -/
theorem exists_toTopologicalKZero_union_eq_of_retraction [T2Space X] {Y Z : Set X}
    (hY : IsCompact Y) (hZ : IsCompact Z) (s : C(X, Y)) (hs : s.comp (.subtypeVal Y) = .id Y)
    (hsZ : ∀ z ∈ Z, (s z : X) ∈ Z) {a : TopologicalKZero 𝕜 X}
    (haY : TopologicalKZero.pullback 𝕜 (.subtypeVal Y) a = 0)
    (haZ : TopologicalKZero.pullback 𝕜 (.subtypeVal Z) a = 0) :
    ∃ z, toTopologicalKZero 𝕜 X (Y ∪ Z) z = a := by
  -- The retraction `s` restricts to a retraction of `Z` onto `Y ∩ Z`.
  let t : C(Z, (Subtype.val ⁻¹' Y : Set Z)) :=
    ⟨fun z ↦ ⟨⟨s z, hsZ z z.property⟩, (s z).property⟩, by fun_prop⟩
  have ht : t.comp (.subtypeVal _) = .id _ := by
    have hsY (y : Y) : s y = y := DFunLike.congr_fun hs y
    ext z
    simp only [t, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.subtypeVal_apply,
      ContinuousMap.id_apply]
    rw [hsY ⟨z, z.property⟩]
  exact exists_toTopologicalKZero_union_eq hY hZ (toTopologicalKZero_injective_of_retraction t ht)
    haY haZ

end TauCeti.RelativeTopologicalKZero
