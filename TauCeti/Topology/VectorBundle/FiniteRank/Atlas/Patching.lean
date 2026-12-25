/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Relative.Excision
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Complement

/-!
# Patching bundle morphisms along a relative homeomorphism

Let `f : (X, Y) → (B, Y')` be a map of pairs that is a bijection from `X ∖ Y` onto `B ∖ Y'`, such
that `B` has the quotient topology from `X` and `Y'` together. This is the case for a relative
homeomorphism of compact Hausdorff pairs, for instance for the collapse `(X, Y) → (X/Y, Y/Y)`. For
`B` compact and normal, a morphism of real or complex bundles over `B` is the same thing as a
morphism of their pullbacks to `X` and a morphism of their restrictions to `Y'` that agree over `Y`
(`TauCeti.FiniteRankAtlas.exists_hom_pullbackMap_eq_of_bijOn`). In categorical terms, the functor
from bundles over `B` to patching data over `X` and `Y'` is fully faithful
(`TauCeti.FiniteRankAtlas.nonempty_fullyFaithful_patchingFunctor`), which is the main hypothesis of
the excision theorem for relative Grothendieck groups
(`TauCeti.RelativeK0.map_injective_of_fullyFaithful`,
`TauCeti.RelativeK0.map_surjective_of_fullyFaithful`).

The two morphisms determine a linear map on every fibre over `B`, and the point is that this family
is continuous. The bundles are retracts of trivial bundles, so continuity can be tested on a
matrix-valued function on `B`, and there it is the universal property of the quotient topology.

## Main results

* `TauCeti.FiniteRankAtlas.exists_hom_fiberMap_eq_of_isQuotientMap_sumElim`: a family of fibre maps
  over `B` is a bundle morphism if its pullbacks along two jointly quotient maps are.
* `TauCeti.FiniteRankAtlas.exists_hom_pullbackMap_eq_of_bijOn`: morphisms patch along a relative
  homeomorphism.
* `TauCeti.FiniteRankAtlas.nonempty_fullyFaithful_patchingFunctor`: the functor to patching data is
  fully faithful.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4, for bundles over a quotient
  `X/Y` through trivializations over `Y`.
* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), Chapter I, §3, for
  clutching bundles and their morphisms.
-/

public section

open CategoryTheory CategoryTheory.Limits Topology

namespace TauCeti.FiniteRankAtlas

universe u v w w'

variable {𝕜 : Type v} [RCLike 𝕜] {B : Type u} [TopologicalSpace B] [CompactSpace B] [NormalSpace B]

omit [CompactSpace B] [NormalSpace B] in
/-- Let `φ` be a family of fibre maps over `B` whose pullback along `f` is a bundle morphism. Read
between trivial bundles through morphisms `k` and `l`, its pullback along `f` is a continuous family
of operators. -/
private theorem continuous_conj {Z : Type*} [TopologicalSpace Z] (f : C(Z, B))
    {A D : FiniteRankAtlas 𝕜 B} {φ : ∀ b, A.Fiber b →ₗ[𝕜] D.Fiber b}
    (a : A.pullback f ⟶ D.pullback f) (ha : ∀ z, a.fiberMap z = φ (f z)) {m n : ℕ}
    (k : trivial 𝕜 B (.const B m) ⟶ A) (l : D ⟶ trivial 𝕜 B (.const B n)) :
    Continuous fun z ↦ (LinearMap.toContinuousLinearMap
      (l.fiberMap (f z) ∘ₗ φ (f z) ∘ₗ k.fiberMap (f z)) : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜)) := by
  -- The pullback of a trivial atlas is literally trivial (`pullback_trivial`).
  let k' : trivial 𝕜 Z (.const Z m) ⟶ A.pullback f := pullbackMap f k
  let l' : D.pullback f ⟶ trivial 𝕜 Z (.const Z n) := pullbackMap f l
  have hz (z : Z) : (k' ≫ a ≫ l').fiberMap z = l.fiberMap (f z) ∘ₗ φ (f z) ∘ₗ k.fiberMap (f z) := by
    rw [fiberMap_comp, fiberMap_comp, ha]
    exact congrArg₂ (fun p q ↦ (p ∘ₗ φ (f z)) ∘ₗ q) (fiberMap_pullbackMap f l z)
      (fiberMap_pullbackMap f k z)
  exact (trivialConstHomEquiv m n (k' ≫ a ≫ l')).continuous.congr fun z ↦
    ContinuousLinearMap.coe_injective <| (coe_trivialConstHomEquiv_apply _ z).trans (hz z)

/-- **Descent of continuity.** Let `f : X → B` and `g : W → B` be jointly a quotient map onto a
compact normal space, and let `φ` be a family of linear maps on the fibres of two real or complex
bundles over `B`. If the pullbacks of `φ` along `f` and `g` are bundle morphisms, then so is
`φ`. -/
theorem exists_hom_fiberMap_eq_of_isQuotientMap_sumElim {X : Type w} [TopologicalSpace X]
    {W : Type w'} [TopologicalSpace W] {f : C(X, B)} {g : C(W, B)}
    (hq : IsQuotientMap (Sum.elim f g)) {A D : FiniteRankAtlas 𝕜 B}
    (φ : ∀ b, A.Fiber b →ₗ[𝕜] D.Fiber b) (a : A.pullback f ⟶ D.pullback f)
    (b : A.pullback g ⟶ D.pullback g) (ha : ∀ x, a.fiberMap x = φ (f x))
    (hb : ∀ w, b.fiberMap w = φ (g w)) : ∃ c : A ⟶ D, ∀ b, c.fiberMap b = φ b := by
  obtain ⟨m, ⟨k⟩⟩ := A.exists_retract_trivial
  obtain ⟨n, ⟨l⟩⟩ := D.exists_retract_trivial
  let Φ (b : B) : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜) :=
    LinearMap.toContinuousLinearMap (l.i.fiberMap b ∘ₗ φ b ∘ₗ k.r.fiberMap b)
  have hΦ : Continuous Φ := hq.continuous_iff.2 <| continuous_sum_dom.2
    ⟨continuous_conj f a ha k.r l.i, continuous_conj g b hb k.r l.i⟩
  refine ⟨k.i ≫ (trivialConstHomEquiv m n).symm ⟨Φ, hΦ⟩ ≫ l.r, fun b ↦ ?_⟩
  have hk : k.r.fiberMap b ∘ₗ k.i.fiberMap b = LinearMap.id := by
    rw [← fiberMap_comp, k.retract, fiberMap_id]
  have hl : l.r.fiberMap b ∘ₗ l.i.fiberMap b = LinearMap.id := by
    rw [← fiberMap_comp, l.retract, fiberMap_id]
  rw [fiberMap_comp, fiberMap_comp, fiberMap_trivialConstHomEquiv_symm]
  -- Reassociate the composite, whose middle factor `Φ b` is `l.i ∘ φ b ∘ k.r` by definition.
  change (l.r.fiberMap b ∘ₗ l.i.fiberMap b) ∘ₗ φ b ∘ₗ (k.r.fiberMap b ∘ₗ k.i.fiberMap b) = φ b
  rw [hk, hl, LinearMap.id_comp, LinearMap.comp_id]

variable {X : Type w} [TopologicalSpace X] {Y : Set X} {Y' : Set B}

omit [CompactSpace B] [NormalSpace B] in
/-- Fibre maps over `X` and over `Y'` that agree over `Y` descend to a family over `B`. The fibres
over equal points are compared by heterogeneous equality. -/
private theorem exists_fiberMap_heq {A D : FiniteRankAtlas 𝕜 B} {f : C(X, B)}
    (hf : Set.MapsTo f Y Y') (hbij : Set.BijOn f Yᶜ Y'ᶜ) {u : A.pullback f ⟶ D.pullback f}
    {v : A.pullback (.subtypeVal Y') ⟶ D.pullback (.subtypeVal Y')}
    (huv : ∀ x : Y, u.fiberMap x = v.fiberMap ⟨f x, hf x.property⟩) (b : B) :
    ∃ φ : A.Fiber b →ₗ[𝕜] D.Fiber b,
      (∀ x, f x = b → u.fiberMap x ≍ φ) ∧ ∀ y : Y', y = b → v.fiberMap y ≍ φ := by
  by_cases hb : b ∈ Y'
  · refine ⟨v.fiberMap ⟨b, hb⟩, ?_, ?_⟩
    · rintro x rfl
      have hx : x ∈ Y := by
        by_contra hx
        exact hbij.mapsTo hx hb
      exact heq_of_eq (huv ⟨x, hx⟩)
    · rintro y rfl
      rfl
  · obtain ⟨x, hx, rfl⟩ := hbij.surjOn hb
    refine ⟨u.fiberMap x, fun x' hx' ↦ ?_, fun y hy ↦ absurd (hy ▸ y.property) hb⟩
    obtain rfl : x' = x := hbij.injOn (fun h ↦ hb (hx' ▸ hf h)) hx hx'
    rfl

/-- **Morphisms patch along a relative homeomorphism.** Let `f : (X, Y) → (B, Y')` be a map of pairs
that is a bijection from `X ∖ Y` onto `B ∖ Y'`, where `B` is compact and normal with the quotient
topology from `X` and `Y'`. Morphisms `u` over `X` and `v` over `Y'` between the pullbacks of two
bundles over `B` that agree over `Y` are the pullbacks of a morphism over `B`. -/
theorem exists_hom_pullbackMap_eq_of_bijOn {A D : FiniteRankAtlas 𝕜 B} {f : C(X, B)}
    (hf : Set.MapsTo f Y Y') (hbij : Set.BijOn f Yᶜ Y'ᶜ)
    (hq : IsQuotientMap (Sum.elim f (Subtype.val : Y' → B))) (u : A.pullback f ⟶ D.pullback f)
    (v : A.pullback (.subtypeVal Y') ⟶ D.pullback (.subtypeVal Y'))
    (huv : ∀ x : Y, u.fiberMap x = v.fiberMap ⟨f x, hf x.property⟩) :
    ∃ w : A ⟶ D, pullbackMap f w = u ∧ pullbackMap (.subtypeVal Y') w = v := by
  choose φ hφu hφv using exists_fiberMap_heq hf hbij huv
  have hu (x : X) : u.fiberMap x = φ (f x) := eq_of_heq (hφu _ x rfl)
  have hv (y : Y') : v.fiberMap y = φ y := eq_of_heq (hφv _ y rfl)
  obtain ⟨w, hw⟩ :=
    exists_hom_fiberMap_eq_of_isQuotientMap_sumElim (g := .subtypeVal Y') hq φ u v hu hv
  exact ⟨w, hom_ext fun x ↦ (fiberMap_pullbackMap f w x).trans ((hw _).trans (hu x).symm),
    hom_ext fun y ↦ (fiberMap_pullbackMap (.subtypeVal Y') w y).trans ((hw _).trans (hv y).symm)⟩

omit [CompactSpace B] [NormalSpace B] in
/-- A morphism over `B` is determined by its pullbacks along `f` and to `Y'`, when the image of `f`
covers the complement of `Y'`. -/
theorem hom_ext_of_pullbackMap_eq {A D : FiniteRankAtlas 𝕜 B} {f : C(X, B)}
    (hf : Y'ᶜ ⊆ Set.range f) {w₁ w₂ : A ⟶ D} (hu : pullbackMap f w₁ = pullbackMap f w₂)
    (hv : pullbackMap (.subtypeVal Y') w₁ = pullbackMap (.subtypeVal Y') w₂) : w₁ = w₂ := by
  refine hom_ext fun b ↦ ?_
  by_cases hb : b ∈ Y'
  · exact (fiberMap_pullbackMap (.subtypeVal Y') w₁ ⟨b, hb⟩).symm.trans <|
      (congrArg (fun k ↦ Hom.fiberMap k ⟨b, hb⟩) hv).trans
        (fiberMap_pullbackMap (.subtypeVal Y') w₂ ⟨b, hb⟩)
  · obtain ⟨x, rfl⟩ := hf hb
    exact (fiberMap_pullbackMap f w₁ x).symm.trans <|
      (congrArg (fun k ↦ Hom.fiberMap k x) hu).trans (fiberMap_pullbackMap f w₂ x)

/-- **The functor to patching data is fully faithful.** For a map of pairs `f : (X, Y) → (B, Y')`
that is a bijection from `X ∖ Y` onto `B ∖ Y'`, where `B` is compact and normal with the quotient
topology from `X` and `Y'`, bundles over `B` embed fully faithfully into the patching data of a
bundle over `Y'` and a bundle over `X` with an isomorphism of their pullbacks to `Y`. -/
theorem nonempty_fullyFaithful_patchingFunctor (f : C(X, B)) (hf : Set.MapsTo f Y Y')
    (hbij : Set.BijOn f Yᶜ Y'ᶜ) (hq : IsQuotientMap (Sum.elim f (Subtype.val : Y' → B))) :
    Nonempty
      (RelativeK0.patchingFunctor (restrictFunctorCompPullbackIso 𝕜 f hf)).FullyFaithful := by
  let K := RelativeK0.patchingFunctor (restrictFunctorCompPullbackIso 𝕜 f hf)
  have : K.Faithful := ⟨fun {A D w₁ w₂} h ↦ hom_ext_of_pullbackMap_eq
    (hbij.surjOn.trans (Set.image_subset_range _ _)) (congrArg CategoricalPullback.Hom.snd h)
      (congrArg CategoricalPullback.Hom.fst h)⟩
  have : K.Full := ⟨fun {A D} c ↦ by
    -- The components of `restrictFunctorCompPullbackIso` are identities, so the compatibility of
    -- `c` says that its two components have the same pullback to `Y`.
    have h : pullbackMap (.subtypeVal Y) c.snd =
        pullbackMap ⟨hf.restrict f Y Y', f.continuous.restrict hf⟩ c.fst :=
      (Category.id_comp _).symm.trans <| (congrArg (· ≫ pullbackMap _ c.snd)
        (restrictFunctorCompPullbackIso_hom_app f hf A).symm).trans <| c.w.symm.trans <|
          (congrArg (pullbackMap _ c.fst ≫ ·) (restrictFunctorCompPullbackIso_hom_app f hf D)).trans
            (Category.comp_id _)
    obtain ⟨w, hw, hw'⟩ := exists_hom_pullbackMap_eq_of_bijOn hf hbij hq c.snd c.fst fun x ↦
      (fiberMap_pullbackMap _ c.snd x).symm.trans <|
        (congrArg (fun k ↦ Hom.fiberMap k x) h).trans (fiberMap_pullbackMap _ c.fst x)
    exact ⟨w, CategoricalPullback.hom_ext hw' hw⟩⟩
  exact ⟨.ofFullyFaithful K⟩

end TauCeti.FiniteRankAtlas
