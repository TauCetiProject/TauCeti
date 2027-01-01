/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Cube.Relative
public import TauCeti.Topology.KTheory.Relative.Pullback

import TauCeti.Topology.KTheory.Relative.Excision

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

Excision holds in every degree `-n`, for real and complex bundles: pullback along a map of compact
pairs `(X, Y) → (X', Y')`, with `X` an R₁ space, `X'` Hausdorff and `Y'` closed, that is a bijection
from `X ∖ Y` onto `X' ∖ Y'` is an isomorphism.

## Main definitions

* `TauCeti.RelativeTopologicalKNeg`: the group `K⁻ⁿ(X, Y)`.
* `TauCeti.RelativeTopologicalKNeg.pullback`: functoriality for maps of pairs.
* `TauCeti.RelativeTopologicalKNeg.zeroEquiv`: the identification of `K⁻⁰(X, Y)` with `K(X, Y)`.
* `TauCeti.RelativeTopologicalKNeg.excisionAddEquiv`: the excision isomorphism
  `K⁻ⁿ(X', Y') ≃+ K⁻ⁿ(X, Y)`.

## Main results

* `TauCeti.RelativeTopologicalKNeg.pullback_bijective_of_bijOn`: excision.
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

/-- Equal maps of pairs induce the same homomorphism, whatever the proofs that they are maps of
pairs. -/
theorem pullback_congr {f g : C(X, X')} (h : f = g) (hf : Set.MapsTo f Y Y')
    (hg : Set.MapsTo g Y Y') : pullback 𝕜 n f hf = pullback 𝕜 n g hg := by
  subst h
  rfl

@[simp]
theorem pullback_id : pullback 𝕜 n (.id X) (Set.mapsTo_id Y) = AddMonoidHom.id _ :=
  (pullback_def 𝕜 n _ _).trans <|
    (RelativeTopologicalKZero.pullback_congr (ContinuousMap.ext fun _ ↦ rfl) _
      (Set.mapsTo_id _)).trans (RelativeTopologicalKZero.pullback_id 𝕜 _ _)

@[simp]
theorem pullback_pullback (g : C(X', X'')) (hg : Set.MapsTo g Y' Y'') (f : C(X, X'))
    (hf : Set.MapsTo f Y Y') (z : RelativeTopologicalKNeg 𝕜 n X'' Y'') :
    pullback 𝕜 n f hf (pullback 𝕜 n g hg z) = pullback 𝕜 n (g.comp f) (hg.comp hf) z := by
  simp only [pullback_def, RelativeTopologicalKZero.pullback_pullback]
  exact DFunLike.congr_fun
    (RelativeTopologicalKZero.pullback_congr (ContinuousMap.ext fun _ ↦ rfl) _ _) z

/-- A commutative square of maps of pairs induces a commutative square of the groups `K⁻ⁿ`. -/
theorem pullback_pullback_congr {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {Y₁ : Set X₁} {Y₂ : Set X₂} {g₁ : C(X₁, X'')} (hg₁ : Set.MapsTo g₁ Y₁ Y'') {f₁ : C(X, X₁)}
    (hf₁ : Set.MapsTo f₁ Y Y₁) {g₂ : C(X₂, X'')} (hg₂ : Set.MapsTo g₂ Y₂ Y'') {f₂ : C(X, X₂)}
    (hf₂ : Set.MapsTo f₂ Y Y₂) (h : ∀ x, g₁ (f₁ x) = g₂ (f₂ x))
    (z : RelativeTopologicalKNeg 𝕜 n X'' Y'') :
    pullback 𝕜 n f₁ hf₁ (pullback 𝕜 n g₁ hg₁ z) = pullback 𝕜 n f₂ hf₂ (pullback 𝕜 n g₂ hg₂ z) := by
  rw [pullback_pullback, pullback_pullback,
    pullback_congr 𝕜 n (show g₁.comp f₁ = g₂.comp f₂ from ContinuousMap.ext h)]

/-- Pullback along a map of pairs `(X, Y) → (X', Y')` that sends all of `X` into `Y'` is zero. -/
theorem pullback_eq_zero_of_mapsTo_univ (f : C(X, X')) (hf : Set.MapsTo f Y Y')
    (h : Set.MapsTo f Set.univ Y') : pullback 𝕜 n f hf = 0 :=
  RelativeTopologicalKZero.pullback_eq_zero_of_mapsTo_univ _ _
    fun p _ ↦ mem_relativeCubeBoundary.2 (.inl (h (Set.mem_univ p.1)))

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

variable (X) in
/-- Over all of `X` the relative groups vanish: `K⁻ⁿ(X, X) = 0`. -/
instance instSubsingletonUniv : Subsingleton (RelativeTopologicalKNeg 𝕜 n X Set.univ) := by
  unfold RelativeTopologicalKNeg
  rw [relativeCubeBoundary_univ]
  infer_instance

end Functoriality

section Excision

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] [CompactSpace X] [R1Space X]
  {X' : Type u'} [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] {Y : Set X} {Y' : Set X'}

/-- **Excision** in degree `-n`. Let `f : (X, Y) → (X', Y')` be a map of compact pairs, with `X` an
R₁ space, `X'` Hausdorff and `Y'` closed, that is a bijection from `X ∖ Y` onto `X' ∖ Y'`. Then
pullback `K⁻ⁿ(X', Y') → K⁻ⁿ(X, Y)` is bijective. -/
theorem pullback_bijective_of_bijOn (n : ℕ) (f : C(X, X')) (hf : Set.MapsTo f Y Y')
    (hY' : IsClosed Y') (hbij : Set.BijOn f Yᶜ Y'ᶜ) : Function.Bijective (pullback 𝕜 n f hf) := by
  rw [Set.compl_eq_univ_sdiff Y'] at hbij
  refine RelativeTopologicalKZero.pullback_bijective_of_bijOn _ _
    (isClosed_relativeCubeBoundary hY') ?_
  simpa [Set.compl_eq_univ_sdiff] using bijOn_prodMap_relativeCubeBoundary (n := n) hbij

variable (𝕜) in
/-- The excision isomorphism `K⁻ⁿ(X', Y') ≃+ K⁻ⁿ(X, Y)`, given by pullback along a map of compact
pairs `f : (X, Y) → (X', Y')`, with `X` an R₁ space, `X'` Hausdorff and `Y'` closed, that is a
bijection from `X ∖ Y` onto `X' ∖ Y'`. -/
noncomputable def excisionAddEquiv (n : ℕ) (f : C(X, X')) (hf : Set.MapsTo f Y Y')
    (hY' : IsClosed Y') (hbij : Set.BijOn f Yᶜ Y'ᶜ) :
    RelativeTopologicalKNeg 𝕜 n X' Y' ≃+ RelativeTopologicalKNeg 𝕜 n X Y :=
  .ofBijective (pullback 𝕜 n f hf) (pullback_bijective_of_bijOn n f hf hY' hbij)

@[simp]
theorem excisionAddEquiv_apply (n : ℕ) (f : C(X, X')) (hf : Set.MapsTo f Y Y')
    (hY' : IsClosed Y') (hbij : Set.BijOn f Yᶜ Y'ᶜ) (z : RelativeTopologicalKNeg 𝕜 n X' Y') :
    excisionAddEquiv 𝕜 n f hf hY' hbij z = pullback 𝕜 n f hf z := (rfl)

@[simp]
theorem excisionAddEquiv_symm_pullback (n : ℕ) (f : C(X, X')) (hf : Set.MapsTo f Y Y')
    (hY' : IsClosed Y') (hbij : Set.BijOn f Yᶜ Y'ᶜ) (z : RelativeTopologicalKNeg 𝕜 n X' Y') :
    (excisionAddEquiv 𝕜 n f hf hY' hbij).symm (pullback 𝕜 n f hf z) = z :=
  (excisionAddEquiv 𝕜 n f hf hY' hbij).symm_apply_apply z

/-- Pulling back the image of a class under the inverse of the excision isomorphism returns the
class. -/
@[simp]
theorem pullback_excisionAddEquiv_symm (n : ℕ) (f : C(X, X')) (hf : Set.MapsTo f Y Y')
    (hY' : IsClosed Y') (hbij : Set.BijOn f Yᶜ Y'ᶜ) (z : RelativeTopologicalKNeg 𝕜 n X Y) :
    pullback 𝕜 n f hf ((excisionAddEquiv 𝕜 n f hf hY' hbij).symm z) = z :=
  (excisionAddEquiv 𝕜 n f hf hY' hbij).apply_symm_apply z

end Excision

end RelativeTopologicalKNeg

end TauCeti
