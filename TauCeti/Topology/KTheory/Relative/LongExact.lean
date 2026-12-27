/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Cube.Relative
public import TauCeti.Topology.KTheory.Relative.Connecting

import TauCeti.Topology.KTheory.Relative.Excision

/-!
# The long exact sequence of a pair in topological `K`-theory, in nonpositive degrees

For a pair `(X, Y)` the group `K⁻ⁿ(X, Y)` is the relative group
`K(X × [0, 1]ⁿ, Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ)`. When `X` is compact Hausdorff and `Y` is closed, the
comparison `TauCeti.RelativeTopologicalKZero.addEquivReducedQuotient` identifies it with the reduced
group of the quotient of `X × [0, 1]ⁿ` by this subspace. The absolute group `K⁻ⁿ(X)` is the case
`Y = ∅`.

For closed subspaces `Z ⊆ Y` of a compact Hausdorff space `X`, this file constructs connecting maps
`δ : K⁻⁽ⁿ⁺¹⁾(Y, Z) → K⁻ⁿ(X, Y)` for real and complex bundles, natural in `(X, Y, Z)`, and proves
that the sequence

```text
⋯ ──▶ K⁻⁽ⁿ⁺¹⁾(X, Z) ──▶ K⁻⁽ⁿ⁺¹⁾(Y, Z) ──δ──▶ K⁻ⁿ(X, Y) ──▶ K⁻ⁿ(X, Z) ──▶ K⁻ⁿ(Y, Z)
```

is exact at its three middle terms for every `n`. This is the long exact sequence of the triple
`(X, Y, Z)`; for `Z = ∅` it is the long exact sequence of the pair `(X, Y)`. In degree `0` the
groups are the relative groups `K(X, Y)`, by `TauCeti.RelativeTopologicalKNeg.zeroEquiv`.

The coordinate that `K⁻⁽ⁿ⁺¹⁾` adds to `K⁻ⁿ` is the last one. It is the cone parameter of `δ`, which
is `TauCeti.RelativeTopologicalKZero.connecting` for the subspaces `Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ` and
`Z × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ` of `X × [0, 1]ⁿ`. So the end `1` of that coordinate contributes to `δ`
with sign `+` and the end `0` with sign `−`. The source of `δ` is identified with `K⁻⁽ⁿ⁺¹⁾(Y, Z)` by
excision.

## Main definitions

* `TauCeti.RelativeTopologicalKNeg`: the group `K⁻ⁿ(X, Y)`, defined with the subspace
  `TauCeti.relativeCubeBoundary` of `X × [0, 1]ⁿ`, with functoriality
  `TauCeti.RelativeTopologicalKNeg.pullback`.
* `TauCeti.RelativeTopologicalKNeg.connecting`: the connecting map.

## Main results

* `TauCeti.RelativeTopologicalKNeg.exact_mapOfSubset_pullback`,
  `TauCeti.RelativeTopologicalKNeg.exact_connecting_mapOfSubset`,
  `TauCeti.RelativeTopologicalKNeg.exact_pullback_connecting`: the long exact sequence.
* `TauCeti.RelativeTopologicalKNeg.connecting_naturality`: naturality of the connecting map.
* `TauCeti.RelativeTopologicalKNeg.connecting_pullback_cubeReverseLast`: reversing the last
  coordinate negates the connecting map.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), Proposition 2.9 and Lemma 2.10.
* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), Chapter II, §4.
-/

public section

open CategoryTheory Topology

namespace TauCeti

universe u u' u'' v

/-- The relative topological `K`-group `K⁻ⁿ(X, Y) = K(X × [0, 1]ⁿ, Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ)` in
the nonpositive degree `-n`. -/
abbrev RelativeTopologicalKNeg (𝕜 : Type v) [NontriviallyNormedField 𝕜] (n : ℕ) (X : Type u)
    [TopologicalSpace X] (Y : Set X) : Type (max u v) :=
  RelativeTopologicalKZero 𝕜 (X × (Fin n → unitInterval)) (relativeCubeBoundary n Y)

namespace RelativeTopologicalKNeg

open RelativeTopologicalKZero

section Functoriality

variable (𝕜 : Type v) [NontriviallyNormedField 𝕜] (n : ℕ) {X : Type u} [TopologicalSpace X]
  {X' : Type u'} [TopologicalSpace X'] {X'' : Type u''} [TopologicalSpace X'']
  {Y Z : Set X} {Y' : Set X'} {Y'' : Set X''}

/-- The homomorphism `K⁻ⁿ(X', Y') → K⁻ⁿ(X, Y)` induced by a map of pairs `(X, Y) → (X', Y')`:
pullback along its product with the identity of the cube. -/
noncomputable def pullback (f : C(X, X')) (hf : Set.MapsTo f Y Y') :
    RelativeTopologicalKNeg 𝕜 n X' Y' →+ RelativeTopologicalKNeg 𝕜 n X Y :=
  RelativeTopologicalKZero.pullback 𝕜 (f.prodMap (.id _)) (mapsTo_prodMap_relativeCubeBoundary hf)

/-- The defining formula of `TauCeti.RelativeTopologicalKNeg.pullback`. -/
theorem pullback_def (f : C(X, X')) (hf : Set.MapsTo f Y Y') :
    pullback 𝕜 n f hf =
      RelativeTopologicalKZero.pullback 𝕜 (f.prodMap (.id _))
        (mapsTo_prodMap_relativeCubeBoundary hf) :=
  (rfl)

@[simp]
theorem pullback_id : pullback 𝕜 n (.id X) (Set.mapsTo_id Y) = AddMonoidHom.id _ :=
  RelativeTopologicalKZero.pullback_id 𝕜 _ _

@[simp]
theorem pullback_pullback (g : C(X', X'')) (hg : Set.MapsTo g Y' Y'') (f : C(X, X'))
    (hf : Set.MapsTo f Y Y') (z : RelativeTopologicalKNeg 𝕜 n X'' Y'') :
    pullback 𝕜 n f hf (pullback 𝕜 n g hg z) = pullback 𝕜 n (g.comp f) (hg.comp hf) z :=
  RelativeTopologicalKZero.pullback_pullback _ _ _ _ z

variable (Y) in
/-- In degree `0` the group `K⁻⁰(X, Y)` is `K(X, Y)`, by pullback along `x ↦ (x, default)`. -/
noncomputable def zeroEquiv :
    RelativeTopologicalKNeg 𝕜 0 X Y ≃+ RelativeTopologicalKZero 𝕜 X Y :=
  pullbackAddEquiv 𝕜 (Homeomorph.prodUnique X (Fin 0 → unitInterval)).symm
    fun _ ↦ prodUnique_symm_mem_relativeCubeBoundary_iff

/-- The identification `K⁻⁰(X, Y) ≃ K(X, Y)` is pullback along `x ↦ (x, default)`. -/
theorem zeroEquiv_apply (z : RelativeTopologicalKNeg 𝕜 0 X Y) :
    zeroEquiv 𝕜 Y z = RelativeTopologicalKZero.pullback 𝕜
      (Homeomorph.prodUnique X (Fin 0 → unitInterval)).symm.toContinuousMap
      mapsTo_prodUnique_symm_relativeCubeBoundary z :=
  pullbackAddEquiv_apply _ _ z

/-- The identification `K⁻⁰(X, Y) ≃ K(X, Y)` is natural for maps of pairs. -/
@[simp]
theorem zeroEquiv_pullback (f : C(X, X')) (hf : Set.MapsTo f Y Y')
    (z : RelativeTopologicalKNeg 𝕜 0 X' Y') :
    zeroEquiv 𝕜 Y (pullback 𝕜 0 f hf z) =
      RelativeTopologicalKZero.pullback 𝕜 f hf (zeroEquiv 𝕜 Y' z) := by
  rw [zeroEquiv_apply, zeroEquiv_apply, pullback_def]
  -- Both composites `X → X' × [0, 1]⁰` are `x ↦ (f x, default)`.
  exact (RelativeTopologicalKZero.pullback_pullback _ _ _ _ z).trans
    (RelativeTopologicalKZero.pullback_pullback _ mapsTo_prodUnique_symm_relativeCubeBoundary f hf
      z).symm

/-- The identification `K⁻⁰(X, Y) ≃ K(X, Y)` is compatible with passing to a smaller subset. -/
@[simp]
theorem zeroEquiv_mapOfSubset (h : Z ⊆ Y) (z : RelativeTopologicalKNeg 𝕜 0 X Y) :
    zeroEquiv 𝕜 Z (mapOfSubset 𝕜 (relativeCubeBoundary_mono h) z) =
      mapOfSubset 𝕜 h (zeroEquiv 𝕜 Y z) := by
  rw [zeroEquiv_apply, zeroEquiv_apply, pullback_mapOfSubset, mapOfSubset_pullback]

end Functoriality

section LongExact

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {Y Z : Set X}

/-- Exactness of the long exact sequence at `K⁻ⁿ(X, Z)`: for closed `Z ⊆ Y`, the sequence
`K⁻ⁿ(X, Y) → K⁻ⁿ(X, Z) → K⁻ⁿ(Y, Z)` is exact. -/
theorem exact_mapOfSubset_pullback (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) :
    Function.Exact (mapOfSubset 𝕜 (relativeCubeBoundary_mono hZY))
      (pullback 𝕜 n (.subtypeVal Y) (Set.mapsTo_preimage Subtype.val Z)) := by
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  have : CompactSpace (relativeCubeBoundary n Y) :=
    isCompact_iff_compactSpace.1 (isClosed_relativeCubeBoundary hY).isCompact
  -- By definition `TauCeti.RelativeTopologicalKNeg.pullback` is pullback along this product map.
  refine exact_mapOfSubset_pullback_of_bijOn (isClosed_relativeCubeBoundary hZ)
    (relativeCubeBoundary_mono hZY) ((ContinuousMap.subtypeVal Y).prodMap (.id _))
      (mapsTo_prodMap_relativeCubeBoundary (Set.mapsTo_preimage _ Z))
        (fun p ↦ mem_relativeCubeBoundary.2 (.inl p.1.property)) ⟨fun p hp ↦ ?_,
          (Subtype.val_injective.prodMap Function.injective_id).injOn, fun p hp ↦ ?_⟩
  · exact ⟨mem_relativeCubeBoundary.2 (.inl p.1.property), by simpa using hp⟩
  · have hpY : p.1 ∈ Y := (mem_relativeCubeBoundary.1 hp.1).resolve_right fun h ↦
      hp.2 (mem_relativeCubeBoundary.2 (.inr h))
    exact ⟨(⟨p.1, hpY⟩, p.2), by simpa using hp.2, rfl⟩

/-- Excision: for `B = Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ`, pullback along `Y × [0, 1]ⁿ⁺¹ → B × [0, 1]`
identifies the source of the connecting map of `X × [0, 1]ⁿ` with `K⁻⁽ⁿ⁺¹⁾(Y, Z)`. -/
theorem pullback_cubeSplitLastSubset_bijective (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z) :
    Function.Bijective (RelativeTopologicalKZero.pullback 𝕜 (cubeSplitLastSubset n Y)
      (mapsTo_cubeSplitLastSubset (Z := Z))) := by
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  have : CompactSpace (relativeCubeBoundary n Y) :=
    isCompact_iff_compactSpace.1 (isClosed_relativeCubeBoundary hY).isCompact
  refine pullback_bijective_of_bijOn _ _ (isClosed_relativeCylinderBoundary
    ((isClosed_relativeCubeBoundary hZ).preimage continuous_subtypeVal))
      bijOn_cubeSplitLastSubset

/-- The connecting map `δ : K⁻⁽ⁿ⁺¹⁾(Y, Z) → K⁻ⁿ(X, Y)` for closed subspaces `Z ⊆ Y` of a compact
Hausdorff space `X`. Its cone parameter is the last coordinate of the cube, and the ends `0` and `1`
of that coordinate contribute with signs `−` and `+`. It is characterized by
`TauCeti.RelativeTopologicalKNeg.connecting_pullback_cubeSplitLastSubset`. -/
noncomputable def connecting (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) :
    RelativeTopologicalKNeg 𝕜 (n + 1) Y (Subtype.val ⁻¹' Z) →+ RelativeTopologicalKNeg 𝕜 n X Y :=
  (RelativeTopologicalKZero.connecting (isClosed_relativeCubeBoundary hY)
    (isClosed_relativeCubeBoundary hZ) (relativeCubeBoundary_mono hZY)).comp (AddEquiv.ofBijective _
      (pullback_cubeSplitLastSubset_bijective n hY hZ)).symm.toAddMonoidHom

/-- Up to the excision isomorphism of
`TauCeti.RelativeTopologicalKNeg.pullback_cubeSplitLastSubset_bijective`, the connecting map in
degree `-n` is `TauCeti.RelativeTopologicalKZero.connecting` for the space `X × [0, 1]ⁿ`. -/
@[simp]
theorem connecting_pullback_cubeSplitLastSubset (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z)
    (hZY : Z ⊆ Y) (w : RelativeTopologicalKZero 𝕜 (relativeCubeBoundary n Y × unitInterval)
      (relativeCylinderBoundary (Subtype.val ⁻¹' relativeCubeBoundary n Z))) :
    connecting n hY hZ hZY (RelativeTopologicalKZero.pullback 𝕜 (cubeSplitLastSubset n Y)
      mapsTo_cubeSplitLastSubset w) =
      RelativeTopologicalKZero.connecting (isClosed_relativeCubeBoundary hY)
        (isClosed_relativeCubeBoundary hZ) (relativeCubeBoundary_mono hZY) w :=
  congrArg (RelativeTopologicalKZero.connecting _ _ _) ((AddEquiv.ofBijective _
    (pullback_cubeSplitLastSubset_bijective n hY hZ)).symm_apply_apply w)

/-- Exactness of the long exact sequence at `K⁻ⁿ(X, Y)`: the sequence
`K⁻⁽ⁿ⁺¹⁾(Y, Z) → K⁻ⁿ(X, Y) → K⁻ⁿ(X, Z)` is exact. -/
theorem exact_connecting_mapOfSubset (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) :
    Function.Exact (connecting (𝕜 := 𝕜) n hY hZ hZY)
      (mapOfSubset 𝕜 (relativeCubeBoundary_mono hZY)) := by
  intro a
  rw [RelativeTopologicalKZero.exact_connecting_mapOfSubset
    (isClosed_relativeCubeBoundary hY) (isClosed_relativeCubeBoundary hZ)
    (relativeCubeBoundary_mono hZY) a,
    ← (pullback_cubeSplitLastSubset_bijective n hY hZ).2.range_comp]
  simp only [Function.comp_def, connecting_pullback_cubeSplitLastSubset]

/-- Exactness of the long exact sequence at `K⁻⁽ⁿ⁺¹⁾(Y, Z)`: the sequence
`K⁻⁽ⁿ⁺¹⁾(X, Z) → K⁻⁽ⁿ⁺¹⁾(Y, Z) → K⁻ⁿ(X, Y)` is exact. -/
theorem exact_pullback_connecting (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) :
    Function.Exact (pullback 𝕜 (n + 1) (.subtypeVal Y) (Set.mapsTo_preimage Subtype.val Z))
      (connecting (𝕜 := 𝕜) n hY hZ hZY) := by
  have he (p) : cubeSplitLast X n p ∈ relativeCylinderBoundary (relativeCubeBoundary n Z) ↔
      p ∈ relativeCubeBoundary (n + 1) Z := by
    rw [cubeSplitLast_apply, mem_relativeCubeBoundary_succ]
  let e₁ := pullbackAddEquiv 𝕜 (cubeSplitLast X n)
    (Y := relativeCubeBoundary (n + 1) Z)
    (Y' := relativeCylinderBoundary (relativeCubeBoundary n Z)) he
  let e₂ := AddEquiv.ofBijective _ (pullback_cubeSplitLastSubset_bijective (𝕜 := 𝕜) n hY hZ)
  refine (Function.Exact.iff_of_ladder_addEquiv e₁ e₂ (.refl _) ?_ ?_).2
    (exact_pullback_cylinderInclusion_connecting (isClosed_relativeCubeBoundary hY)
      (isClosed_relativeCubeBoundary hZ) (relativeCubeBoundary_mono hZY))
  · -- Both composites `Y × [0, 1]ⁿ⁺¹ → (X × [0, 1]ⁿ) × [0, 1]` split off the last coordinate. By
    -- definition `TauCeti.RelativeTopologicalKNeg.pullback` is a pullback, so the composites of
    -- pullbacks are combined by unification.
    refine AddMonoidHom.ext fun z ↦ (congrArg (pullback 𝕜 (n + 1) _ _)
      (pullbackAddEquiv_apply _ he z)).trans ?_
    exact (RelativeTopologicalKZero.pullback_pullback _ _ _ _ z).trans <|
      (DFunLike.congr_fun
        (pullback_congr (cylinderInclusion_comp_cubeSplitLastSubset n Y).symm _ _) z).trans <|
          (RelativeTopologicalKZero.pullback_pullback (cylinderInclusion (relativeCubeBoundary n Y))
            (mapsTo_cylinderInclusion_coneBoundary.mono_right
              coneBoundary_subset_relativeCylinderBoundary) _
              mapsTo_cubeSplitLastSubset z).symm
  · exact AddMonoidHom.ext fun w ↦ connecting_pullback_cubeSplitLastSubset n hY hZ hZY w

/-- The connecting map is natural for maps of triples `(X, Y, Z) → (X', Y', Z')`. -/
theorem connecting_naturality (n : ℕ) {X' : Type u'} [TopologicalSpace X'] [CompactSpace X']
    [T2Space X'] {Y' Z' : Set X'} (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y)
    (hY' : IsClosed Y') (hZ' : IsClosed Z') (hZY' : Z' ⊆ Y') (f : C(X, X'))
    (hfY : Set.MapsTo f Y Y') (hfZ : Set.MapsTo f Z Z')
    (w : RelativeTopologicalKNeg 𝕜 (n + 1) Y' (Subtype.val ⁻¹' Z')) :
    connecting n hY hZ hZY (pullback 𝕜 (n + 1)
        ⟨hfY.restrict f Y Y', f.continuous.restrict hfY⟩ (fun _ h ↦ hfZ h) w) =
      pullback 𝕜 n f hfY (connecting n hY' hZ' hZY' w) := by
  obtain ⟨w, rfl⟩ := (pullback_cubeSplitLastSubset_bijective n hY' hZ').2 w
  rw [connecting_pullback_cubeSplitLastSubset]
  let fY : C(Y, Y') := ⟨hfY.restrict f Y Y', f.continuous.restrict hfY⟩
  have hfZ' : Set.MapsTo fY (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' Z') := fun _ h ↦ hfZ h
  have hf := mapsTo_prodMap_relativeCubeBoundary (n := n) hfY
  let g : C(relativeCubeBoundary n Y, relativeCubeBoundary n Y') :=
    ⟨hf.restrict _ _ _, (ContinuousMap.continuous _).restrict hf⟩
  have hg : Set.MapsTo g (Subtype.val ⁻¹' relativeCubeBoundary n Z)
      (Subtype.val ⁻¹' relativeCubeBoundary n Z') :=
    fun _ h ↦ mapsTo_prodMap_relativeCubeBoundary hfZ h
  -- Both composites are `(y, c) ↦ ((f y, Fin.init c), c (Fin.last n))`.
  have h : (cubeSplitLastSubset n Y').comp (fY.prodMap (.id _)) =
      (g.prodMap (.id _)).comp (cubeSplitLastSubset n Y) :=
    ContinuousMap.ext fun p ↦ by
      simp only [ContinuousMap.comp_apply, ContinuousMap.prodMap_apply, cubeSplitLastSubset_apply]
      rfl
  have key : pullback 𝕜 (n + 1) fY hfZ' (RelativeTopologicalKZero.pullback 𝕜
      (cubeSplitLastSubset n Y') mapsTo_cubeSplitLastSubset w) =
        RelativeTopologicalKZero.pullback 𝕜 (cubeSplitLastSubset n Y) mapsTo_cubeSplitLastSubset
          (RelativeTopologicalKZero.pullback 𝕜 (g.prodMap (.id _))
            (mapsTo_prodMap_relativeCylinderBoundary hg) w) := by
    rw [pullback_def, RelativeTopologicalKZero.pullback_pullback,
      RelativeTopologicalKZero.pullback_pullback]
    exact DFunLike.congr_fun (pullback_congr h _ _) w
  rw [key, connecting_pullback_cubeSplitLastSubset]
  exact RelativeTopologicalKZero.connecting_naturality _ _ _ _ _ _ _ _
    (mapsTo_prodMap_relativeCubeBoundary hfZ) w

/-- Reversing the last coordinate of the cube, which is the cone parameter, negates the connecting
map. -/
theorem connecting_pullback_cubeReverseLast (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z)
    (hZY : Z ⊆ Y) (w : RelativeTopologicalKNeg 𝕜 (n + 1) Y (Subtype.val ⁻¹' Z)) :
    connecting n hY hZ hZY (RelativeTopologicalKZero.pullback 𝕜 (cubeReverseLast Y n)
      mapsTo_cubeReverseLast w) = -connecting n hY hZ hZY w := by
  obtain ⟨w, rfl⟩ := (pullback_cubeSplitLastSubset_bijective n hY hZ).2 w
  rw [connecting_pullback_cubeSplitLastSubset, ← connecting_pullback_prodMap_symm,
    ← connecting_pullback_cubeSplitLastSubset, RelativeTopologicalKZero.pullback_pullback,
    RelativeTopologicalKZero.pullback_pullback,
    pullback_congr cubeSplitLastSubset_comp_cubeReverseLast]

end LongExact

end RelativeTopologicalKNeg

end TauCeti
