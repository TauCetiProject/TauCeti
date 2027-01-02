/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.Pullback
public import TauCeti.Topology.KTheory.Relative.Basic

/-!
# Pullback of relative topological `K⁰` classes along maps of pairs

A map of pairs `f : (X, Y) → (X', Y')`, a continuous map `f : X → X'` with `f(Y) ⊆ Y'`, pulls a
relative triple `(E, F, σ)` over `(X', Y')` back to the triple `(f* E, f* F, (f|_Y)* σ)` over
`(X, Y)`. Pullback preserves direct sums, compositions and homotopies of isomorphisms, so it
induces a homomorphism `TauCeti.RelativeTopologicalKZero.pullback 𝕜 f hf : K(X', Y') → K(X, Y)`.
It is functorial, and the difference maps `K(X, Y) → K⁰(X)` are natural for it. No hypothesis on
the spaces is needed.

## Main definitions

* `TauCeti.RelativeTopologicalKZero.pullback`: the homomorphism `K(X', Y') →+ K(X, Y)` induced by a
  map of pairs.
* `TauCeti.RelativeTopologicalKZero.pullbackAddEquiv`: the isomorphism `K(X', Y') ≃+ K(X, Y)`
  induced by a homeomorphism of pairs.
* `TauCeti.RelativeTopologicalKZero.mapOfSubset`: the homomorphism `K(X, Y) →+ K(X, Z)` for
  `Z ⊆ Y`.

## Main results

* `TauCeti.RelativeTopologicalKZero.pullback_id`, `TauCeti.RelativeTopologicalKZero.pullback_comp`:
  functoriality.
* `TauCeti.RelativeTopologicalKZero.pullback_of`, `TauCeti.RelativeTopologicalKZero.pullback_mk`,
  `TauCeti.RelativeTopologicalKZero.pullback_ofHom`: the pullback of the class of a triple, of an
  element of the relative group of the restriction functor, and of the class of a bundle morphism.
* `TauCeti.RelativeTopologicalKZero.toTopologicalKZero_pullback`: naturality of the difference map.
* `TauCeti.RelativeTopologicalKZero.pullback_toTopologicalKZeroEquivOfIsEmpty_symm`: naturality of
  the isomorphism `K(X, ∅) ≃ K⁰(X)`.
* `TauCeti.RelativeTopologicalKZero.pullback_eq_zero_of_mapsTo_univ`: a map of pairs with image in
  the subset induces zero.
-/

public section

open CategoryTheory

namespace TauCeti

universe u u' u'' v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]
  {X' : Type u'} [TopologicalSpace X'] {X'' : Type u''} [TopologicalSpace X'']

open FiniteRankAtlas

namespace RelativeTopologicalKZero

variable {Y : Set X} {Y' : Set X'} {Y'' : Set X''}

/-- The functor on relative triples induced by a map of pairs `f : (X, Y) → (X', Y')` sends
`(E, F, σ)` to a triple whose isomorphism is `(f|_Y)* σ`. -/
theorem tripleMap_pullbackFunctor_obj_iso (f : C(X, X')) (hf : Set.MapsTo f Y Y')
    {A D : FiniteRankAtlas 𝕜 X'}
    (σ : (restrictFunctor 𝕜 X' Y').obj A ≅ (restrictFunctor 𝕜 X' Y').obj D) :
    ((RelativeK0.tripleMap (pullbackFunctor 𝕜 f) _ (restrictFunctorCompPullbackIso 𝕜 f hf)).obj
        ⟨A, D, σ⟩).iso =
      (pullbackFunctor 𝕜 ⟨hf.restrict f Y Y', f.continuous.restrict hf⟩).mapIso σ := by
  refine Iso.ext ?_
  -- The components of `restrictFunctorCompPullbackIso` are identities, between objects that are
  -- literally equal, so the identity laws are applied by unification.
  exact (congrArg₂ (fun a b ↦ a ≫ pullbackMap _ σ.hom ≫ b)
    (restrictFunctorCompPullbackIso_inv_app f hf A)
    (restrictFunctorCompPullbackIso_hom_app f hf D)).trans <|
      (Category.id_comp _).trans (Category.comp_id _)

/-- The class of the pulled-back triple, before passing to homotopy classes. -/
private theorem mk_map_of (f : C(X, X')) (hf : Set.MapsTo f Y Y')
    {A D : FiniteRankAtlas 𝕜 X'}
    (σ : (restrictFunctor 𝕜 X' Y').obj A ≅ (restrictFunctor 𝕜 X' Y').obj D) :
    (mk.comp (RelativeK0.map (pullbackFunctor 𝕜 f) _ (restrictFunctorCompPullbackIso 𝕜 f hf)))
        (RelativeK0.of ⟨A, D, σ⟩) =
      of ⟨A.pullback f, D.pullback f,
        (pullbackFunctor 𝕜 ⟨hf.restrict f Y Y', f.continuous.restrict hf⟩).mapIso σ⟩ := by
  rw [AddMonoidHom.comp_apply, RelativeK0.map_of, mk_of]
  exact congrArg (fun τ ↦ of ⟨A.pullback f, D.pullback f, τ⟩)
    (tripleMap_pullbackFunctor_obj_iso f hf σ)

variable (𝕜) in
/-- The homomorphism `K(X', Y') → K(X, Y)` induced by a map of pairs `f : (X, Y) → (X', Y')`,
sending `[E, F, σ]` to `[f* E, f* F, (f|_Y)* σ]`. -/
noncomputable def pullback (f : C(X, X')) (hf : Set.MapsTo f Y Y') :
    RelativeTopologicalKZero 𝕜 X' Y' →+ RelativeTopologicalKZero 𝕜 X Y :=
  lift (RelativeK0.lift.symm
    (mk.comp (RelativeK0.map (pullbackFunctor 𝕜 f) _ (restrictFunctorCompPullbackIso 𝕜 f hf))))
    fun A D σ₀ σ₁ h ↦ by
      rw [RelativeK0.lift_symm_apply_obj, RelativeK0.lift_symm_apply_obj,
        mk_map_of, mk_map_of]
      exact of_eq_of_finiteRankAtlasHomotopic (h.pullback _)

/-- The pullback of the class of a triple is the class of the pulled-back triple. -/
@[simp]
theorem pullback_of (f : C(X, X')) (hf : Set.MapsTo f Y Y') {A D : FiniteRankAtlas 𝕜 X'}
    (σ : (restrictFunctor 𝕜 X' Y').obj A ≅ (restrictFunctor 𝕜 X' Y').obj D) :
    pullback 𝕜 f hf (of ⟨A, D, σ⟩) = of ⟨A.pullback f, D.pullback f,
      (pullbackFunctor 𝕜 ⟨hf.restrict f Y Y', f.continuous.restrict hf⟩).mapIso σ⟩ := by
  rw [pullback, lift_of, RelativeK0.lift_symm_apply_obj, mk_map_of]

/-- Pullback is induced by the map `TauCeti.RelativeK0.map` of relative groups of restriction
functors. -/
@[simp]
theorem pullback_mk (f : C(X, X')) (hf : Set.MapsTo f Y Y')
    (z : RelativeK0.{max u' v} (restrictFunctor 𝕜 X' Y')) :
    pullback 𝕜 f hf (mk z) =
      mk (RelativeK0.map (pullbackFunctor 𝕜 f) _ (restrictFunctorCompPullbackIso 𝕜 f hf) z) := by
  rw [pullback, lift_mk, Equiv.apply_symm_apply, AddMonoidHom.comp_apply]

/-- The pullback of the class of a bundle morphism bijective over `Y'` is the class of the
pulled-back morphism. -/
@[simp]
theorem pullback_ofHom (f : C(X, X')) (hf : Set.MapsTo f Y Y') {A D : FiniteRankAtlas 𝕜 X'}
    (g : A ⟶ D) (hg : ∀ y ∈ Y', Function.Bijective (g.fiberMap y)) :
    pullback 𝕜 f hf (ofHom g hg) = ofHom (pullbackMap f g) fun y hy ↦
      (fiberMap_pullbackMap f g y).symm ▸ hg (f y) (hf hy) := by
  refine (congrArg (pullback 𝕜 f hf) (ofHom_def g hg)).trans <| (pullback_of f hf _).trans <|
    (congrArg (fun τ ↦ of ⟨A.pullback f, D.pullback f, τ⟩) (Iso.ext ?_)).trans (ofHom_def _ _).symm
  -- Both sides are the pullback of `g` along `Y → X'`, between objects that are literally equal
  -- (`FiniteRankAtlas.pullback_comp`), so the lemmas are applied by unification.
  exact (congrArg (pullbackMap _) (pullbackIsoOfBijective_hom _ g _)).trans <|
    (pullbackMap_pullbackMap _ _ g).trans <|
      (pullbackMap_pullbackMap (.subtypeVal Y) f g).symm.trans
        (pullbackIsoOfBijective_hom _ _ _).symm

/-- The difference map `K(X, Y) → K⁰(X)` is natural for maps of pairs. -/
@[simp]
theorem toTopologicalKZero_pullback (f : C(X, X')) (hf : Set.MapsTo f Y Y')
    (z : RelativeTopologicalKZero 𝕜 X' Y') :
    toTopologicalKZero 𝕜 X Y (pullback 𝕜 f hf z) =
      TopologicalKZero.pullback 𝕜 f (toTopologicalKZero 𝕜 X' Y' z) := by
  obtain ⟨⟨A, D, σ⟩, rfl⟩ := exists_eq_of z
  simp

/-- Under the isomorphisms `K(X, ∅) ≃ K⁰(X)`, pullback of relative classes is pullback of classes
of `K⁰`. -/
@[simp]
theorem pullback_toTopologicalKZeroEquivOfIsEmpty_symm [IsEmpty Y] [IsEmpty Y'] (f : C(X, X'))
    (hf : Set.MapsTo f Y Y') (k : TopologicalKZero 𝕜 X') :
    pullback 𝕜 f hf ((toTopologicalKZeroEquivOfIsEmpty 𝕜 X' Y').symm k) =
      (toTopologicalKZeroEquivOfIsEmpty 𝕜 X Y).symm (TopologicalKZero.pullback 𝕜 f k) := by
  rw [AddEquiv.eq_symm_apply, toTopologicalKZeroEquivOfIsEmpty_apply, toTopologicalKZero_pullback,
    ← toTopologicalKZeroEquivOfIsEmpty_apply, AddEquiv.apply_symm_apply]

/-- A triple whose bundles are pullbacks along the identity has the class of the triple of the
original bundles with the same fibre maps. -/
theorem of_eq_of_pullback_id {A D : FiniteRankAtlas 𝕜 X}
    {τ : (restrictFunctor 𝕜 X Y).obj (A.pullback (.id X)) ≅
      (restrictFunctor 𝕜 X Y).obj (D.pullback (.id X))}
    {σ : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj D}
    (hτ : ∀ y, τ.hom.fiberMap y = σ.hom.fiberMap y) :
    of ⟨A.pullback (.id X), D.pullback (.id X), τ⟩ = of ⟨A, D, σ⟩ := by
  refine of_congr (Limits.CategoricalPullback.mkIso (pullbackIdIso A) (pullbackIdIso D) ?_)
  refine FiniteRankAtlas.hom_ext fun y ↦ ?_
  -- On the fibre over `y` both composites are the fibre map of `σ`. The fibres of an atlas and of
  -- its pullback along the identity are literally equal, so the lemmas are applied by unification.
  have h (B : FiniteRankAtlas 𝕜 X) :
      (pullbackMap (.subtypeVal Y) (pullbackIdIso B).hom).fiberMap y = LinearMap.id :=
    (fiberMap_pullbackMap _ _ y).trans (fiberMap_pullbackIdIso_hom B y)
  refine (fiberMap_comp _ _ y).trans <| (congrArg (σ.hom.fiberMap y ∘ₗ ·) (h A)).trans ?_
  refine Eq.trans ?_ ((fiberMap_comp _ _ y).trans (congrArg (· ∘ₗ _) (h D))).symm
  exact (LinearMap.comp_id _).trans <| (hτ y).symm.trans (LinearMap.id_comp _).symm

variable (𝕜 X Y) in
/-- Pullback along the identity of a pair is the identity. -/
@[simp]
theorem pullback_id : pullback 𝕜 (.id X) (Set.mapsTo_id Y) = AddMonoidHom.id _ :=
  -- The restriction `Y → Y` of the identity literally fixes `y`.
  hom_ext fun ⟨_, _, σ⟩ ↦ (pullback_of _ _ σ).trans <|
    of_eq_of_pullback_id fun y ↦ fiberMap_pullbackMap _ σ.hom y

/-- Pullback along a composite of maps of pairs is the composite of the pullbacks, in the opposite
order. -/
theorem pullback_comp (g : C(X', X'')) (hg : Set.MapsTo g Y' Y'') (f : C(X, X'))
    (hf : Set.MapsTo f Y Y') :
    pullback 𝕜 (g.comp f) (hg.comp hf) = (pullback 𝕜 f hf).comp (pullback 𝕜 g hg) := by
  refine hom_ext fun ⟨A, D, σ⟩ ↦ (pullback_of _ _ σ).trans ?_
  rw [AddMonoidHom.comp_apply, pullback_of]
  refine Eq.trans ?_ (pullback_of f hf _).symm
  -- The iterated pullbacks of atlases are literally the pullbacks along the composites
  -- (`FiniteRankAtlas.pullback_comp`), so `congrArg` applies by unification.
  exact congrArg (fun τ ↦ of ⟨A.pullback (g.comp f), D.pullback (g.comp f), τ⟩)
    (Iso.ext (pullbackMap_pullbackMap ⟨hf.restrict f Y Y', f.continuous.restrict hf⟩
      ⟨hg.restrict g Y' Y'', g.continuous.restrict hg⟩ σ.hom).symm)

/-- Applied form of `TauCeti.RelativeTopologicalKZero.pullback_comp`. -/
@[simp]
theorem pullback_pullback (g : C(X', X'')) (hg : Set.MapsTo g Y' Y'') (f : C(X, X'))
    (hf : Set.MapsTo f Y Y') (z : RelativeTopologicalKZero 𝕜 X'' Y'') :
    pullback 𝕜 f hf (pullback 𝕜 g hg z) = pullback 𝕜 (g.comp f) (hg.comp hf) z := by
  rw [pullback_comp, AddMonoidHom.comp_apply]

/-- Equal maps of pairs induce the same homomorphism, whatever the proofs that they are maps of
pairs. -/
theorem pullback_congr {f g : C(X, X')} (h : f = g) (hf : Set.MapsTo f Y Y')
    (hg : Set.MapsTo g Y Y') : pullback 𝕜 f hf = pullback 𝕜 g hg := by
  subst h
  rfl

/-- A commutative square of maps of pairs induces a commutative square of relative groups. -/
theorem pullback_pullback_congr {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {Y₁ : Set X₁} {Y₂ : Set X₂} {g₁ : C(X₁, X'')} (hg₁ : Set.MapsTo g₁ Y₁ Y'') {f₁ : C(X, X₁)}
    (hf₁ : Set.MapsTo f₁ Y Y₁) {g₂ : C(X₂, X'')} (hg₂ : Set.MapsTo g₂ Y₂ Y'') {f₂ : C(X, X₂)}
    (hf₂ : Set.MapsTo f₂ Y Y₂) (h : ∀ x, g₁ (f₁ x) = g₂ (f₂ x))
    (z : RelativeTopologicalKZero 𝕜 X'' Y'') :
    pullback 𝕜 f₁ hf₁ (pullback 𝕜 g₁ hg₁ z) = pullback 𝕜 f₂ hf₂ (pullback 𝕜 g₂ hg₂ z) := by
  rw [pullback_pullback, pullback_pullback,
    pullback_congr (show g₁.comp f₁ = g₂.comp f₂ from ContinuousMap.ext h)]

variable (𝕜) in
/-- The isomorphism `K(X', Y') ≃+ K(X, Y)` induced by a homeomorphism of pairs
`(X, Y) ≃ (X', Y')`. -/
noncomputable def pullbackAddEquiv (e : X ≃ₜ X') (he : ∀ x, e x ∈ Y' ↔ x ∈ Y) :
    RelativeTopologicalKZero 𝕜 X' Y' ≃+ RelativeTopologicalKZero 𝕜 X Y :=
  have h : Set.MapsTo e.toContinuousMap Y Y' := fun x ↦ (he x).2
  have h' : Set.MapsTo e.symm.toContinuousMap Y' Y := fun x hx ↦
    (he _).1 ((e.apply_symm_apply x).symm ▸ hx)
  (pullback 𝕜 e.toContinuousMap h).toAddEquiv (pullback 𝕜 e.symm.toContinuousMap h')
    ((pullback_comp _ h _ h').symm.trans <|
      (pullback_congr e.toContinuousMap_comp_symm _ (Set.mapsTo_id Y')).trans (pullback_id 𝕜 _ _))
    ((pullback_comp _ h' _ h).symm.trans <|
      (pullback_congr e.symm_comp_toContinuousMap _ (Set.mapsTo_id Y)).trans (pullback_id 𝕜 _ _))

@[simp]
theorem pullbackAddEquiv_apply (e : X ≃ₜ X') (he : ∀ x, e x ∈ Y' ↔ x ∈ Y)
    (z : RelativeTopologicalKZero 𝕜 X' Y') :
    pullbackAddEquiv 𝕜 e he z = pullback 𝕜 e.toContinuousMap (fun x ↦ (he x).2) z := (rfl)

@[simp]
theorem pullbackAddEquiv_symm_apply (e : X ≃ₜ X') (he : ∀ x, e x ∈ Y' ↔ x ∈ Y)
    (z : RelativeTopologicalKZero 𝕜 X Y) :
    (pullbackAddEquiv 𝕜 e he).symm z = pullback 𝕜 e.symm.toContinuousMap
      (fun x hx ↦ (he _).1 ((e.apply_symm_apply x).symm ▸ hx)) z := (rfl)

/-- Pullback along a map of pairs `(X, Y) → (X', Y')` that sends all of `X` into `Y'` is zero. -/
theorem pullback_eq_zero_of_mapsTo_univ (f : C(X, X')) (hf : Set.MapsTo f Y Y')
    (h : Set.MapsTo f Set.univ Y') : pullback 𝕜 f hf = 0 :=
  (pullback_congr (ContinuousMap.comp_id f).symm hf
    (h.comp (Set.mapsTo_univ (ContinuousMap.id X) Y))).trans <| AddMonoidHom.ext fun z ↦ by
      rw [← pullback_pullback f h (.id X) (Set.mapsTo_univ _ Y) z,
        Subsingleton.elim (pullback 𝕜 f h z) 0, map_zero, zero_apply]

/-! ### Passing to a smaller subset -/

section OfSubset

variable {Z : Set X}

variable (𝕜) in
/-- For `Z ⊆ Y`, the homomorphism `K(X, Y) → K(X, Z)` that restricts the isomorphism of a triple
from `Y` to `Z`. It is pullback along the identity of `X`, as a map of pairs `(X, Z) → (X, Y)`. -/
noncomputable def mapOfSubset (h : Z ⊆ Y) :
    RelativeTopologicalKZero 𝕜 X Y →+ RelativeTopologicalKZero 𝕜 X Z :=
  pullback 𝕜 (.id X) h

/-- The defining formula of `TauCeti.RelativeTopologicalKZero.mapOfSubset`. -/
theorem mapOfSubset_def (h : Z ⊆ Y) : mapOfSubset 𝕜 h = pullback 𝕜 (.id X) h := (rfl)

@[simp]
theorem mapOfSubset_rfl : mapOfSubset 𝕜 (subset_rfl : Y ⊆ Y) = AddMonoidHom.id _ :=
  pullback_id 𝕜 X Y

/-- Restricting the isomorphism of a triple to a smaller subset. -/
@[simp]
theorem mapOfSubset_of (h : Z ⊆ Y) {A D : FiniteRankAtlas 𝕜 X}
    (σ : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj D) :
    mapOfSubset 𝕜 h (of ⟨A, D, σ⟩) =
      of ⟨A, D, (pullbackFunctor 𝕜 (.inclusion h)).mapIso σ⟩ :=
  -- The restriction `Z → Y` of the identity has literally the values of `.inclusion h`, and the
  -- iterated pullbacks of a bundle to `Z` are literally its restriction to `Z`
  -- (`FiniteRankAtlas.pullback_comp`). So both fibre maps over `z` are that of `σ` over `z`.
  (pullback_of (.id X) h σ).trans <| of_eq_of_pullback_id fun z ↦
    (fiberMap_pullbackMap _ σ.hom z).trans (fiberMap_pullbackMap (.inclusion h) σ.hom z).symm

/-- Pulling back after passing to a smaller subset. -/
@[simp]
theorem pullback_mapOfSubset {Z' : Set X'} (h : Z' ⊆ Y') (f : C(X, X')) (hf : Set.MapsTo f Y Z')
    (z : RelativeTopologicalKZero 𝕜 X' Y') :
    pullback 𝕜 f hf (mapOfSubset 𝕜 h z) = pullback 𝕜 f (hf.mono_right h) z := by
  rw [mapOfSubset_def, pullback_pullback (.id X') h f hf]
  exact DFunLike.congr_fun (pullback_congr (ContinuousMap.id_comp f) _ _) z

/-- Passing to a smaller subset after pulling back. -/
@[simp]
theorem mapOfSubset_pullback (h : Z ⊆ Y) (f : C(X, X')) (hf : Set.MapsTo f Y Y')
    (z : RelativeTopologicalKZero 𝕜 X' Y') :
    mapOfSubset 𝕜 h (pullback 𝕜 f hf z) = pullback 𝕜 f (hf.mono_left h) z := by
  rw [mapOfSubset_def, pullback_pullback f hf (.id X) h]
  exact DFunLike.congr_fun (pullback_congr (ContinuousMap.comp_id f) _ _) z

/-- Passing to smaller subsets twice. -/
@[simp]
theorem mapOfSubset_mapOfSubset {W : Set X} (h : Z ⊆ Y) (h' : W ⊆ Z)
    (z : RelativeTopologicalKZero 𝕜 X Y) :
    mapOfSubset 𝕜 h' (mapOfSubset 𝕜 h z) = mapOfSubset 𝕜 (h'.trans h) z := by
  rw [mapOfSubset_def h', pullback_mapOfSubset h (.id X) h', mapOfSubset_def]

/-- The difference map `K(X, Y) → K⁰(X)` factors through `K(X, Z)` for `Z ⊆ Y`. -/
@[simp]
theorem toTopologicalKZero_mapOfSubset (h : Z ⊆ Y) (z : RelativeTopologicalKZero 𝕜 X Y) :
    toTopologicalKZero 𝕜 X Z (mapOfSubset 𝕜 h z) = toTopologicalKZero 𝕜 X Y z := by
  obtain ⟨⟨A, D, σ⟩, rfl⟩ := exists_eq_of z
  simp

end OfSubset

end RelativeTopologicalKZero

end TauCeti
