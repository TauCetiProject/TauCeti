/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Cube.Relative
public import TauCeti.Topology.KTheory.Relative.Pullback

/-!
# Relative topological `K`-groups in nonpositive degrees

For a pair `(X, Y)` the group `K⁻ⁿ(X, Y)` is the relative group
`K(X × [0, 1]ⁿ, Y × [0, 1]ⁿ ∪ X × ∂[0, 1]ⁿ)` of the relative cube, see
`TauCeti.relativeCubeBoundary`. When `X` is compact Hausdorff, `Y` is closed and the scalars are
real or complex, the comparison `TauCeti.RelativeTopologicalKZero.addEquivReducedQuotient`
identifies it with the reduced group of the quotient of `X × [0, 1]ⁿ` by this subspace. The absolute
group `K⁻ⁿ(X)` is the case `Y = ∅`.

The coordinate that `K⁻⁽ⁿ⁺¹⁾` adds to `K⁻ⁿ` is the last one. In degree `0` the groups are identified
with the relative groups `K(X, Y)` by `TauCeti.RelativeTopologicalKNeg.zeroEquiv`.

## Main definitions

* `TauCeti.RelativeTopologicalKNeg`: the group `K⁻ⁿ(X, Y)`.
* `TauCeti.RelativeTopologicalKNeg.pullback`: functoriality for maps of pairs.
* `TauCeti.RelativeTopologicalKNeg.zeroEquiv`: the identification of `K⁻⁰(X, Y)` with `K(X, Y)`.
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
  (pullback_def 𝕜 n _ _).trans <|
    (pullback_congr (ContinuousMap.ext fun _ ↦ rfl) _ (Set.mapsTo_id _)).trans
      (RelativeTopologicalKZero.pullback_id 𝕜 _ _)

@[simp]
theorem pullback_pullback (g : C(X', X'')) (hg : Set.MapsTo g Y' Y'') (f : C(X, X'))
    (hf : Set.MapsTo f Y Y') (z : RelativeTopologicalKNeg 𝕜 n X'' Y'') :
    pullback 𝕜 n f hf (pullback 𝕜 n g hg z) = pullback 𝕜 n (g.comp f) (hg.comp hf) z := by
  simp only [pullback_def, RelativeTopologicalKZero.pullback_pullback]
  exact DFunLike.congr_fun (pullback_congr (ContinuousMap.ext fun _ ↦ rfl) _ _) z

/-- Pulling back after passing to a smaller subset. -/
@[simp]
theorem pullback_mapOfSubset {W : Set X'} (h : W ⊆ Y') (f : C(X, X')) (hf : Set.MapsTo f Y W)
    (z : RelativeTopologicalKNeg 𝕜 n X' Y') :
    pullback 𝕜 n f hf (mapOfSubset 𝕜 (relativeCubeBoundary_mono h) z) =
      pullback 𝕜 n f (hf.mono_right h) z := by
  simp only [pullback_def, RelativeTopologicalKZero.pullback_mapOfSubset]

/-- Passing to a smaller subset after pulling back. -/
@[simp]
theorem mapOfSubset_pullback (h : Z ⊆ Y) (f : C(X, X')) (hf : Set.MapsTo f Y Y')
    (z : RelativeTopologicalKNeg 𝕜 n X' Y') :
    mapOfSubset 𝕜 (relativeCubeBoundary_mono h) (pullback 𝕜 n f hf z) =
      pullback 𝕜 n f (hf.mono_left h) z := by
  simp only [pullback_def, RelativeTopologicalKZero.mapOfSubset_pullback]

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

/-- The inverse `K(X, Y) ≃ K⁻⁰(X, Y)` is pullback along the projection `(x, c) ↦ x`. -/
theorem zeroEquiv_symm_apply (z : RelativeTopologicalKZero 𝕜 X Y) :
    (zeroEquiv 𝕜 Y).symm z = RelativeTopologicalKZero.pullback 𝕜
      (Homeomorph.prodUnique X (Fin 0 → unitInterval)).toContinuousMap
      mapsTo_prodUnique_relativeCubeBoundary z :=
  pullbackAddEquiv_symm_apply _ _ z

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
  rw [zeroEquiv_apply, zeroEquiv_apply, RelativeTopologicalKZero.pullback_mapOfSubset,
    RelativeTopologicalKZero.mapOfSubset_pullback]

end Functoriality

end RelativeTopologicalKNeg

end TauCeti
