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

## Main results

* `TauCeti.RelativeTopologicalKZero.pullback_id`, `TauCeti.RelativeTopologicalKZero.pullback_comp`:
  functoriality.
* `TauCeti.RelativeTopologicalKZero.pullback_of`, `TauCeti.RelativeTopologicalKZero.pullback_mk`,
  `TauCeti.RelativeTopologicalKZero.pullback_ofHom`: the pullback of the class of a triple, of an
  element of the relative group of the restriction functor, and of the class of a bundle morphism.
* `TauCeti.RelativeTopologicalKZero.toTopologicalKZero_pullback`: naturality of the difference map.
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

/-- The class of the pulled-back triple, before passing to homotopy classes. -/
private theorem mk_map_of (f : C(X, X')) (hf : Set.MapsTo f Y Y')
    {A D : FiniteRankAtlas 𝕜 X'}
    (σ : (restrictFunctor 𝕜 X' Y').obj A ≅ (restrictFunctor 𝕜 X' Y').obj D) :
    (mk.comp (RelativeK0.map (pullbackFunctor 𝕜 f) _ (restrictFunctorCompPullbackIso 𝕜 f hf)))
        (RelativeK0.of ⟨A, D, σ⟩) =
      of ⟨A.pullback f, D.pullback f,
        (pullbackFunctor 𝕜 ⟨hf.restrict f Y Y', f.continuous.restrict hf⟩).mapIso σ⟩ := by
  rw [AddMonoidHom.comp_apply, RelativeK0.map_of_mk, mk_of]
  refine congrArg (fun τ ↦ of ⟨A.pullback f, D.pullback f, τ⟩) (Iso.ext ?_)
  -- The components of `restrictFunctorCompPullbackIso` are identities, between objects that are
  -- literally equal, so the identity laws are applied by unification.
  exact (congrArg₂ (fun a b ↦ a ≫ pullbackMap _ σ.hom ≫ b)
    (restrictFunctorCompPullbackIso_inv_app f hf A)
    (restrictFunctorCompPullbackIso_hom_app f hf D)).trans <|
      (Category.id_comp _).trans (Category.comp_id _)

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

variable (𝕜 X Y) in
/-- Pullback along the identity of a pair is the identity. -/
@[simp]
theorem pullback_id : pullback 𝕜 (.id X) (Set.mapsTo_id Y) = AddMonoidHom.id _ := by
  refine hom_ext fun ⟨A, D, σ⟩ ↦ (pullback_of _ _ σ).trans <|
    of_congr (Limits.CategoricalPullback.mkIso (pullbackIdIso A) (pullbackIdIso D) ?_)
  refine FiniteRankAtlas.hom_ext fun y ↦ ?_
  -- On the fibre over `y` both composites are the fibre map of `σ`. The fibres of an atlas and of
  -- its pullback along the identity are literally equal, so the lemmas are applied by unification.
  have h (B : FiniteRankAtlas 𝕜 X) :
      (pullbackMap (.subtypeVal Y) (pullbackIdIso B).hom).fiberMap y = LinearMap.id :=
    (fiberMap_pullbackMap _ _ y).trans (fiberMap_pullbackIdIso_hom B y)
  refine (fiberMap_comp _ _ y).trans <| (congrArg (σ.hom.fiberMap y ∘ₗ ·) (h A)).trans ?_
  refine Eq.trans ?_ ((fiberMap_comp _ _ y).trans (congrArg (· ∘ₗ _) (h D))).symm
  exact (LinearMap.comp_id _).trans <|
    (fiberMap_pullbackMap ⟨(Set.mapsTo_id Y).restrict _ Y Y, continuous_id.restrict _⟩
      σ.hom y).symm.trans (LinearMap.id_comp _).symm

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

end RelativeTopologicalKZero

end TauCeti
