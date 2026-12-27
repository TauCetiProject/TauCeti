/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.Relative.Connecting
public import TauCeti.Topology.KTheory.Relative.Cube

import TauCeti.Data.Set.Function
import TauCeti.Topology.KTheory.Relative.Excision

/-!
# The long exact sequence of a pair in topological `K`-theory, in nonpositive degrees

For a pair `(X, Y)` the group `K⁻ⁿ(X, Y)` is the relative group
`K(X × [0, 1]ⁿ, Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ)` (`TauCeti.RelativeTopologicalKNeg`). The absolute group
`K⁻ⁿ(X)` is the case `Y = ∅`.

For closed subspaces `Z ⊆ Y` of a compact Hausdorff space `X`, this file constructs connecting maps
`δ : K⁻⁽ⁿ⁺¹⁾(Y, Z) → K⁻ⁿ(X, Y)` for real and complex bundles, natural in `(X, Y, Z)`, and proves
that the sequence

```text
⋯ ──▶ K⁻⁽ⁿ⁺¹⁾(X, Z) ──▶ K⁻⁽ⁿ⁺¹⁾(Y, Z) ──δ──▶ K⁻ⁿ(X, Y) ──▶ K⁻ⁿ(X, Z) ──▶ K⁻ⁿ(Y, Z)
```

is exact at its three middle terms for every `n`. This is the long exact sequence of the triple
`(X, Y, Z)`; for `Z = ∅` it is the long exact sequence of the pair `(X, Y)`. In degree `0` the
groups are identified with the relative groups `K(X, Y)` by
`TauCeti.RelativeTopologicalKNeg.zeroEquiv`.

The coordinate that `K⁻⁽ⁿ⁺¹⁾` adds to `K⁻ⁿ` is the last one. It is the cone parameter of `δ`, which
is `TauCeti.RelativeTopologicalKZero.connecting` for the subspaces `Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ` and
`Z × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ` of `X × [0, 1]ⁿ`. So the end `1` of that coordinate contributes to `δ`
with sign `+` and the end `0` with sign `−`. The source of `δ` is identified with `K⁻⁽ⁿ⁺¹⁾(Y, Z)` by
excision.

## Main definitions

* `TauCeti.RelativeTopologicalKNeg.cubeSplitLastSubsetAddEquiv`: the excision isomorphism that
  identifies the source of the connecting map with `K⁻⁽ⁿ⁺¹⁾(Y, Z)`.
* `TauCeti.RelativeTopologicalKNeg.connecting`: the connecting map.

## Main results

* `TauCeti.RelativeTopologicalKNeg.exact_mapOfSubset_pullback`,
  `TauCeti.RelativeTopologicalKNeg.exact_connecting_mapOfSubset`,
  `TauCeti.RelativeTopologicalKNeg.exact_pullback_connecting`: the long exact sequence.
* `TauCeti.RelativeTopologicalKNeg.zeroEquiv_connecting`: in degree `0` the connecting map is
  `TauCeti.RelativeTopologicalKZero.connecting`.
* `TauCeti.RelativeTopologicalKNeg.connecting_naturality`: naturality of the connecting map.
* `TauCeti.RelativeTopologicalKNeg.connecting_pullback_cubeSymmAt_last`: reversing the last
  coordinate negates the connecting map.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), Proposition 2.9 and Lemma 2.10.
* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), Chapter II, §4.
-/

public section

open CategoryTheory Topology

namespace TauCeti

universe u u' v

namespace RelativeTopologicalKNeg

open RelativeTopologicalKZero

section LongExact

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {Y Z : Set X}

/-- Exactness of the long exact sequence at `K⁻ⁿ(X, Z)`: for closed `Z ⊆ Y`, the sequence
`K⁻ⁿ(X, Y) → K⁻ⁿ(X, Z) → K⁻ⁿ(Y, Z)` is exact. -/
theorem exact_mapOfSubset_pullback (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) :
    Function.Exact (mapOfSubset 𝕜 (relativeCubeBoundary_mono hZY))
      (pullback 𝕜 n (.subtypeVal Y) (Set.mapsTo_preimage Subtype.val Z)) := by
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  have := compactSpace_relativeCubeBoundary (n := n) hY
  rw [pullback_def 𝕜 n (.subtypeVal Y) (Set.mapsTo_preimage Subtype.val Z)]
  refine exact_mapOfSubset_pullback_of_bijOn (isClosed_relativeCubeBoundary hZ)
    (relativeCubeBoundary_mono hZY) ((ContinuousMap.subtypeVal Y).prodMap (.id _))
      (mapsTo_prodMap_relativeCubeBoundary (Set.mapsTo_preimage _ Z)) ?_
  have hpre : (ContinuousMap.subtypeVal Y).prodMap (.id (Fin n → unitInterval)) ⁻¹'
      (relativeCubeBoundary n Y \ relativeCubeBoundary n Z) =
        (relativeCubeBoundary n (ContinuousMap.subtypeVal Y ⁻¹' Z))ᶜ := by
    ext p
    simp
  rw [← hpre, Set.bijOn_preimage_iff]
  refine ⟨(Subtype.val_injective.prodMap Function.injective_id).injOn, fun p hp ↦ ?_⟩
  have hpY : p.1 ∈ Y := (mem_relativeCubeBoundary.1 hp.1).resolve_right fun h ↦
    hp.2 (mem_relativeCubeBoundary.2 (.inr h))
  exact ⟨(⟨p.1, hpY⟩, p.2), rfl⟩

variable (𝕜) in
/-- Excision: for `B = Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ`, pullback along `Y × [0, 1]ⁿ⁺¹ → B × [0, 1]`
identifies the source of the connecting map of `X × [0, 1]ⁿ` with `K⁻⁽ⁿ⁺¹⁾(Y, Z)`. -/
noncomputable def cubeSplitLastSubsetAddEquiv (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z) :
    RelativeTopologicalKZero 𝕜 (relativeCubeBoundary n Y × unitInterval)
        (relativeCylinderBoundary (Subtype.val ⁻¹' relativeCubeBoundary n Z)) ≃+
      RelativeTopologicalKNeg 𝕜 (n + 1) Y (Subtype.val ⁻¹' Z) :=
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  have := compactSpace_relativeCubeBoundary (n := n) hY
  excisionAddEquiv 𝕜 (cubeSplitLastSubset n Y) mapsTo_cubeSplitLastSubset
    (isClosed_relativeCylinderBoundary
      ((isClosed_relativeCubeBoundary hZ).preimage continuous_subtypeVal))
    bijOn_cubeSplitLastSubset

@[simp]
theorem cubeSplitLastSubsetAddEquiv_apply (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z)
    (w : RelativeTopologicalKZero 𝕜 (relativeCubeBoundary n Y × unitInterval)
      (relativeCylinderBoundary (Subtype.val ⁻¹' relativeCubeBoundary n Z))) :
    cubeSplitLastSubsetAddEquiv 𝕜 n hY hZ w = RelativeTopologicalKZero.pullback 𝕜
      (cubeSplitLastSubset n Y) mapsTo_cubeSplitLastSubset w := by
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  have := compactSpace_relativeCubeBoundary (n := n) hY
  unfold cubeSplitLastSubsetAddEquiv
  exact excisionAddEquiv_apply _ _ _ _ w

@[simp]
theorem cubeSplitLastSubsetAddEquiv_symm_pullback (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z)
    (w : RelativeTopologicalKZero 𝕜 (relativeCubeBoundary n Y × unitInterval)
      (relativeCylinderBoundary (Subtype.val ⁻¹' relativeCubeBoundary n Z))) :
    (cubeSplitLastSubsetAddEquiv 𝕜 n hY hZ).symm (RelativeTopologicalKZero.pullback 𝕜
      (cubeSplitLastSubset n Y) mapsTo_cubeSplitLastSubset w) = w := by
  rw [← cubeSplitLastSubsetAddEquiv_apply n hY hZ, AddEquiv.symm_apply_apply]

@[simp]
theorem pullback_cubeSplitLastSubsetAddEquiv_symm (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z)
    (z : RelativeTopologicalKNeg 𝕜 (n + 1) Y (Subtype.val ⁻¹' Z)) :
    RelativeTopologicalKZero.pullback 𝕜 (cubeSplitLastSubset n Y) mapsTo_cubeSplitLastSubset
      ((cubeSplitLastSubsetAddEquiv 𝕜 n hY hZ).symm z) = z := by
  rw [← cubeSplitLastSubsetAddEquiv_apply n hY hZ, AddEquiv.apply_symm_apply]

/-- The connecting map `δ : K⁻⁽ⁿ⁺¹⁾(Y, Z) → K⁻ⁿ(X, Y)` for closed subspaces `Z ⊆ Y` of a compact
Hausdorff space `X`. Its cone parameter is the last coordinate of the cube, and the ends `0` and `1`
of that coordinate contribute with signs `−` and `+`. It is characterized by
`TauCeti.RelativeTopologicalKNeg.connecting_pullback_cubeSplitLastSubset`. -/
noncomputable def connecting (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) :
    RelativeTopologicalKNeg 𝕜 (n + 1) Y (Subtype.val ⁻¹' Z) →+ RelativeTopologicalKNeg 𝕜 n X Y :=
  (RelativeTopologicalKZero.connecting (isClosed_relativeCubeBoundary hY)
    (isClosed_relativeCubeBoundary hZ) (relativeCubeBoundary_mono hZY)).comp
      (cubeSplitLastSubsetAddEquiv 𝕜 n hY hZ).symm.toAddMonoidHom

/-- Up to the excision isomorphism
`TauCeti.RelativeTopologicalKNeg.cubeSplitLastSubsetAddEquiv`, the connecting map in degree `-n` is
`TauCeti.RelativeTopologicalKZero.connecting` for the space `X × [0, 1]ⁿ`. -/
@[simp]
theorem connecting_pullback_cubeSplitLastSubset (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z)
    (hZY : Z ⊆ Y) (w : RelativeTopologicalKZero 𝕜 (relativeCubeBoundary n Y × unitInterval)
      (relativeCylinderBoundary (Subtype.val ⁻¹' relativeCubeBoundary n Z))) :
    connecting n hY hZ hZY (RelativeTopologicalKZero.pullback 𝕜 (cubeSplitLastSubset n Y)
      mapsTo_cubeSplitLastSubset w) =
      RelativeTopologicalKZero.connecting (isClosed_relativeCubeBoundary hY)
        (isClosed_relativeCubeBoundary hZ) (relativeCubeBoundary_mono hZY) w :=
  congrArg (RelativeTopologicalKZero.connecting _ _ _)
    (cubeSplitLastSubsetAddEquiv_symm_pullback n hY hZ w)

/-- In degree `0` the connecting map is `TauCeti.RelativeTopologicalKZero.connecting`, once the
relative `1`-cube over `(Y, Z)` is written as a relative cylinder and `K⁻⁰(X, Y)` as `K(X, Y)`. -/
theorem zeroEquiv_connecting (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y)
    (w : RelativeTopologicalKNeg 𝕜 1 Y (Subtype.val ⁻¹' Z)) :
    zeroEquiv 𝕜 Y (connecting 0 hY hZ hZY w) =
      RelativeTopologicalKZero.connecting hY hZ hZY (RelativeTopologicalKZero.pullback 𝕜 _
        mapsTo_prodMap_funUnique_symm_relativeCylinderBoundary w) := by
  obtain ⟨w, rfl⟩ := (cubeSplitLastSubsetAddEquiv 𝕜 0 hY hZ).surjective w
  rw [cubeSplitLastSubsetAddEquiv_apply, connecting_pullback_cubeSplitLastSubset, zeroEquiv_apply,
    ← RelativeTopologicalKZero.connecting_naturality hY hZ hZY _ _ _ _ _
      mapsTo_prodUnique_symm_relativeCubeBoundary, RelativeTopologicalKZero.pullback_pullback]
  -- Both maps from `Y × [0, 1]` are `(y, t) ↦ ((y, default), t)`.
  refine congrArg _ (DFunLike.congr_fun (pullback_congr (ContinuousMap.ext fun p ↦ ?_) _ _) w)
  rw [ContinuousMap.comp_apply, cubeSplitLastSubset_apply]
  exact Prod.ext (Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))) rfl

/-- Exactness of the long exact sequence at `K⁻ⁿ(X, Y)`: the sequence
`K⁻⁽ⁿ⁺¹⁾(Y, Z) → K⁻ⁿ(X, Y) → K⁻ⁿ(X, Z)` is exact. -/
theorem exact_connecting_mapOfSubset (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) :
    Function.Exact (connecting (𝕜 := 𝕜) n hY hZ hZY)
      (mapOfSubset 𝕜 (relativeCubeBoundary_mono hZY)) := by
  intro a
  rw [RelativeTopologicalKZero.exact_connecting_mapOfSubset
    (isClosed_relativeCubeBoundary hY) (isClosed_relativeCubeBoundary hZ)
    (relativeCubeBoundary_mono hZY) a,
    ← (cubeSplitLastSubsetAddEquiv 𝕜 n hY hZ).surjective.range_comp]
  simp only [Function.comp_def, cubeSplitLastSubsetAddEquiv_apply,
    connecting_pullback_cubeSplitLastSubset]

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
  rw [pullback_def 𝕜 (n + 1) (.subtypeVal Y) (Set.mapsTo_preimage Subtype.val Z)]
  refine (Function.Exact.iff_of_ladder_addEquiv e₁ (cubeSplitLastSubsetAddEquiv 𝕜 n hY hZ)
    (.refl _) ?_ ?_).2
    (exact_pullback_subsetCylinderInclusion_connecting (isClosed_relativeCubeBoundary hY)
      (isClosed_relativeCubeBoundary hZ) (relativeCubeBoundary_mono hZY))
  · -- Both composites `Y × [0, 1]ⁿ⁺¹ → (X × [0, 1]ⁿ) × [0, 1]` split off the last coordinate.
    refine AddMonoidHom.ext fun z ↦ (congrArg (RelativeTopologicalKZero.pullback 𝕜 _ _)
      (pullbackAddEquiv_apply _ he z)).trans ?_
    refine Eq.trans ?_ (cubeSplitLastSubsetAddEquiv_apply n hY hZ _).symm
    exact (RelativeTopologicalKZero.pullback_pullback _ _ _ _ z).trans <|
      (DFunLike.congr_fun
        (pullback_congr (subsetCylinderInclusion_comp_cubeSplitLastSubset n Y).symm _ _) z).trans <|
          (RelativeTopologicalKZero.pullback_pullback
            (subsetCylinderInclusion (relativeCubeBoundary n Y))
            (mapsTo_subsetCylinderInclusion_coneBoundary.mono_right
              coneBoundary_subset_relativeCylinderBoundary) _
              mapsTo_cubeSplitLastSubset z).symm
  · exact AddMonoidHom.ext fun w ↦ (congrArg (connecting n hY hZ hZY)
      (cubeSplitLastSubsetAddEquiv_apply n hY hZ w)).trans
        (connecting_pullback_cubeSplitLastSubset n hY hZ hZY w)

/-- The connecting map is natural for maps of triples `(X, Y, Z) → (X', Y', Z')`. -/
theorem connecting_naturality (n : ℕ) {X' : Type u'} [TopologicalSpace X'] [CompactSpace X']
    [T2Space X'] {Y' Z' : Set X'} (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y)
    (hY' : IsClosed Y') (hZ' : IsClosed Z') (hZY' : Z' ⊆ Y') (f : C(X, X'))
    (hfY : Set.MapsTo f Y Y') (hfZ : Set.MapsTo f Z Z')
    (w : RelativeTopologicalKNeg 𝕜 (n + 1) Y' (Subtype.val ⁻¹' Z')) :
    connecting n hY hZ hZY (pullback 𝕜 (n + 1)
        ⟨hfY.restrict f Y Y', f.continuous.restrict hfY⟩ (fun _ h ↦ hfZ h) w) =
      pullback 𝕜 n f hfY (connecting n hY' hZ' hZY' w) := by
  obtain ⟨w, rfl⟩ := (cubeSplitLastSubsetAddEquiv 𝕜 n hY' hZ').surjective w
  rw [cubeSplitLastSubsetAddEquiv_apply, connecting_pullback_cubeSplitLastSubset]
  let fY : C(Y, Y') := ⟨hfY.restrict f Y Y', f.continuous.restrict hfY⟩
  have hfZ' : Set.MapsTo fY (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' Z') := fun _ h ↦ hfZ h
  have hf := mapsTo_prodMap_relativeCubeBoundary (n := n) hfY
  let g : C(relativeCubeBoundary n Y, relativeCubeBoundary n Y') :=
    ⟨hf.restrict _ _ _, (ContinuousMap.continuous _).restrict hf⟩
  have hg : Set.MapsTo g (Subtype.val ⁻¹' relativeCubeBoundary n Z)
      (Subtype.val ⁻¹' relativeCubeBoundary n Z') :=
    fun _ h ↦ mapsTo_prodMap_relativeCubeBoundary hfZ h
  -- Both composites are `(y, c) ↦ ((f y, Fin.init c), c (Fin.last n))`, by definition once
  -- `TauCeti.cubeSplitLastSubset` is evaluated.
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
  rw [key, connecting_pullback_cubeSplitLastSubset, pullback_def]
  exact RelativeTopologicalKZero.connecting_naturality _ _ _ _ _ _ _ _
    (mapsTo_prodMap_relativeCubeBoundary hfZ) w

/-- Reversing the last coordinate of the cube, which is the cone parameter, negates the connecting
map. -/
theorem connecting_pullback_cubeSymmAt_last (n : ℕ) (hY : IsClosed Y) (hZ : IsClosed Z)
    (hZY : Z ⊆ Y) (w : RelativeTopologicalKNeg 𝕜 (n + 1) Y (Subtype.val ⁻¹' Z)) :
    connecting n hY hZ hZY (RelativeTopologicalKZero.pullback 𝕜
      (cubeSymmAt (Fin.last n) (.id _)) (mapsTo_cubeSymmAt_relativeCubeBoundary _) w) =
        -connecting n hY hZ hZY w := by
  obtain ⟨w, rfl⟩ := (cubeSplitLastSubsetAddEquiv 𝕜 n hY hZ).surjective w
  rw [cubeSplitLastSubsetAddEquiv_apply, connecting_pullback_cubeSplitLastSubset,
    ← connecting_pullback_prodMap_symm, ← connecting_pullback_cubeSplitLastSubset,
    RelativeTopologicalKZero.pullback_pullback, RelativeTopologicalKZero.pullback_pullback,
    pullback_congr cubeSplitLastSubset_comp_cubeSymmAt_last]

end LongExact

end RelativeTopologicalKNeg

end TauCeti
