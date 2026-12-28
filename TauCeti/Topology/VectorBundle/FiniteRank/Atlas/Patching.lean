/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Pullback

import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Constructions.Basic
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Chart

/-!
# Patching bundle morphisms along a relative homeomorphism

Let `f : (X, Y) → (B, Y')` be a map of pairs that is a bijection from `X ∖ Y` onto `B ∖ Y'`, such
that `B` has the quotient topology from `X` and `Y'` together. This is the case for a relative
homeomorphism of compact Hausdorff pairs, for instance for the collapse `(X, Y) → (X/Y, Y/Y)`. Then
a morphism of bundles over `B` is the same thing as a morphism of their pullbacks to `X` and a
morphism of their restrictions to `Y'` that agree over `Y`
(`TauCeti.FiniteRankAtlas.exists_hom_pullbackMap_eq_of_bijOn`). In categorical terms, the functor
from bundles over `B` to patching data over `X` and `Y'` is fully faithful
(`TauCeti.FiniteRankAtlas.fullyFaithfulPatchingFunctor`), which is the main hypothesis of
the excision theorem for relative Grothendieck groups
(`TauCeti.RelativeK0.map_injective_of_fullyFaithful_patchingFunctor`,
`TauCeti.RelativeK0.map_surjective_of_fullyFaithful_patchingFunctor`). No compactness or separation
of `B` is needed, and the scalars may be any nontrivially normed field.

The two morphisms determine a linear map on every fibre over `B`, and the point is that this family
is continuous. This can be tested on the matrices of the family in the preferred charts, which are
functions on open subsets of `B`, and there it is the universal property of the quotient topology.

## Main results

* `TauCeti.FiniteRankAtlas.exists_hom_fiberMap_eq_of_isQuotientMap_sumElim`: a family of fibre maps
  over `B` is a bundle morphism if its pullbacks along two jointly quotient maps are.
* `TauCeti.FiniteRankAtlas.continuousOn_inverse_comp_of_isQuotientMap_sumElim`: the transition
  between two frames over `B` is continuous if the pullbacks of the frames along two jointly
  quotient maps are.
* `TauCeti.FiniteRankAtlas.exists_hom_pullbackMap_eq_of_bijOn`: morphisms patch along a relative
  homeomorphism.
* `TauCeti.FiniteRankAtlas.faithful_patchingFunctor_of_range_union_range`: the functor to patching
  data is faithful for any two maps that jointly cover the base.
* `TauCeti.FiniteRankAtlas.full_patchingFunctor`, `TauCeti.FiniteRankAtlas.faithful_patchingFunctor`
  and `TauCeti.FiniteRankAtlas.fullyFaithfulPatchingFunctor`: the functor to patching data is fully
  faithful.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4, for bundles over a quotient
  `X/Y` through trivializations over `Y`.
* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), Chapter I, §3, for
  clutching bundles and their morphisms.
-/

public section

open Bundle CategoryTheory CategoryTheory.Limits Topology

namespace TauCeti.FiniteRankAtlas

universe u v w w'

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {B : Type u} [TopologicalSpace B]

/-- Let `φ` be a family of operators between the fibres of two bundles over `B` whose pullback along
`f` is a bundle morphism. Then the pullback along `f` of its matrix in the charts centred at `z` is
continuous over the chart domains. -/
private theorem continuousOn_chart_conj {Z : Type*} [TopologicalSpace Z] (f : C(Z, B))
    {A D : FiniteRankAtlas 𝕜 B} {φ : ∀ b, A.Fiber b →L[𝕜] D.Fiber b}
    (a : A.pullback f ⟶ D.pullback f) (ha : ∀ y, a.fiberMap y = (φ (f y)).toLinearMap)
    (z : B) : ContinuousOn
      (fun y ↦ (D.chartCLM z (f y)).comp ((φ (f y)).comp (A.chartSymmCLM z (f y))))
      (f ⁻¹' (A.chartBaseSet z ∩ D.chartBaseSet z)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_pi_clm_iff_apply_single_one.2 fun k ↦ ?_
  -- Apply `a` to the section of `A` that is the `k`th basis vector in the chart at `z`.
  have hA := continuousOn_iff_continuous_domRestrict.1 <|
    (A.continuousOn_mk_pullback_chartSymmCLM_const f z (Pi.single k 1)).mono
      (t := f ⁻¹' (A.chartBaseSet z ∩ D.chartBaseSet z)) fun _ hy ↦ hy.1
  have hD : Continuous fun y : ↥(f ⁻¹' (A.chartBaseSet z ∩ D.chartBaseSet z)) ↦
      (⟨f y, φ (f y) (A.chartSymmCLM z (f y) (Pi.single k 1))⟩ : TotalSpace Unit D.Fiber) :=
    ((D.continuous_pullbackLift f).comp (a.continuous_totalSpaceMap.comp hA)).congr fun y ↦
      (D.pullbackLift_mk f y _).trans <|
        congrArg (TotalSpace.mk (f y)) (LinearMap.congr_fun (ha y) _)
  exact (D.continuousOn_chartCLM_apply z).comp_continuous hD fun y ↦ y.property.2

/-- **Descent of continuity.** Let `f : X → B` and `g : W → B` be jointly a quotient map, and let
`φ` be a family of linear maps on the fibres of two bundles over `B`. If the pullbacks of `φ` along
`f` and `g` are bundle morphisms, then so is `φ`. -/
theorem exists_hom_fiberMap_eq_of_isQuotientMap_sumElim {X : Type w} [TopologicalSpace X]
    {W : Type w'} [TopologicalSpace W] {f : C(X, B)} {g : C(W, B)}
    (hq : IsQuotientMap (Sum.elim f g)) {A D : FiniteRankAtlas 𝕜 B}
    (φ : ∀ b, A.Fiber b →ₗ[𝕜] D.Fiber b) (a : A.pullback f ⟶ D.pullback f)
    (b : A.pullback g ⟶ D.pullback g) (ha : ∀ x, a.fiberMap x = φ (f x))
    (hb : ∀ w, b.fiberMap w = φ (g w)) : ∃ c : A ⟶ D, ∀ b, c.fiberMap b = φ b := by
  let Φ (b : B) : A.Fiber b →L[𝕜] D.Fiber b := ⟨φ b, LinearMap.continuous_on_pi _⟩
  refine ⟨⟨φ, (continuous_totalSpaceMap_iff (φ := Φ)).2 fun z ↦ ?_⟩, fun _ ↦ rfl⟩
  have hU : IsOpen (A.chartBaseSet z ∩ D.chartBaseSet z) :=
    (A.isOpen_chartBaseSet z).inter (D.isOpen_chartBaseSet z)
  have hz : A.chartBaseSet z ∩ D.chartBaseSet z ∈ 𝓝 z :=
    hU.mem_nhds ⟨A.mem_chartBaseSet_self z, D.mem_chartBaseSet_self z⟩
  -- The matrix of `φ` in the charts at `z` is continuous, as its pullbacks along `f` and `g` are.
  have hT : ContinuousOn (fun b ↦ (D.chartCLM z b).comp ((Φ b).comp (A.chartSymmCLM z b)))
      (A.chartBaseSet z ∩ D.chartBaseSet z) :=
    (hq.continuousOn_isOpen_iff_sumElim hU).2 ⟨continuousOn_chart_conj (φ := Φ) f a ha z,
      continuousOn_chart_conj (φ := Φ) g b hb z⟩
  refine ⟨_, hT.continuousAt hz, ?_⟩
  filter_upwards [hz] with b hb
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    chartSymmCLM_comp_chartCLM hb.1, ContinuousLinearMap.comp_id]

/-- Let `V` be a family of topological vector spaces over `B` whose pullback along `p : Y → B` is
identified with the fibres of a bundle `C`, and let `f` and `f'` be families of operators from
coordinate spaces, that of `f` being finite-dimensional, to `V`. Suppose that over an open set `U`
the pullbacks of `f` and `f'` to `Y` send the basis vectors to continuous sections of `C`. If `f'`
is invertible over `U`, then the pullback of `b ↦ (f' b)⁻¹ ∘ f b` is continuous over `U`. -/
private theorem continuousOn_inverse_comp_comp {Y : Type*} [TopologicalSpace Y]
    {C : FiniteRankAtlas 𝕜 Y} {p : Y → B} (hp : Continuous p) {V : B → Type*}
    [∀ b, AddCommGroup (V b)] [∀ b, Module 𝕜 (V b)] [∀ b, TopologicalSpace (V b)]
    (e : ∀ y, C.Fiber y ≃L[𝕜] V (p y)) {ι κ : Type*} [Finite ι] [DecidableEq ι] [DecidableEq κ]
    {f : ∀ b, (ι → 𝕜) →L[𝕜] V b} {f' : ∀ b, (κ → 𝕜) →L[𝕜] V b} {U : Set B} (hU : IsOpen U)
    (hinv : ∀ b ∈ U, (f' b).IsInvertible)
    (hf : ∀ k, ContinuousOn (fun y ↦
      (⟨y, (e y).symm (f (p y) (Pi.single k 1))⟩ : TotalSpace Unit C.Fiber)) (p ⁻¹' U))
    (hf' : ∀ k, ContinuousOn (fun y ↦
      (⟨y, (e y).symm (f' (p y) (Pi.single k 1))⟩ : TotalSpace Unit C.Fiber)) (p ⁻¹' U)) :
    ContinuousOn (fun y ↦ (f' (p y)).inverse.comp (f (p y))) (p ⁻¹' U) := by
  -- Compare with the transition between the two frames of `C`.
  refine continuousOn_of_forall_continuousAt fun y hy ↦ ?_
  have hn := (hU.preimage hp).mem_nhds hy
  have he (y : Y) : ((e y).symm : V (p y) →L[𝕜] C.Fiber y).IsInvertible := ⟨_, rfl⟩
  refine (continuousAt_inverse_comp (b := id)
    (φ := fun y ↦ ((e y).symm : V (p y) →L[𝕜] C.Fiber y).comp (f (p y)))
    (ψ := fun y ↦ ((e y).symm : V (p y) →L[𝕜] C.Fiber y).comp (f' (p y)))
    (fun k ↦ (hf k).continuousAt hn) (fun k ↦ (hf' k).continuousAt hn)
    ((he y).comp (hinv _ hy))).congr (.of_forall fun y ↦ ?_)
  exact (he y).inverse_comp_comp_comp _ _

/-- **Descent of continuity of transitions.** Let `i : X → B` and `j : W → B` be jointly a quotient
map, let `V` be a family of topological vector spaces over `B` whose pullbacks along `i` and `j` are
identified with the fibres of bundles `E` and `F`, and let `f` and `f'` be families of operators
from coordinate spaces, that of `f` being finite-dimensional, to `V`. Suppose that over an open set
`U` the pullbacks of `f` and `f'` send the basis vectors to continuous sections of `E` and `F`. If
`f'` is invertible over `U`, then the operators `(f' b)⁻¹ ∘ f b` between coordinate spaces are
continuous on `U`. -/
theorem continuousOn_inverse_comp_of_isQuotientMap_sumElim {X : Type w} [TopologicalSpace X]
    {W : Type w'} [TopologicalSpace W] {i : C(X, B)} {j : C(W, B)}
    (hq : IsQuotientMap (Sum.elim i j)) {V : B → Type*}
    [∀ b, AddCommGroup (V b)] [∀ b, Module 𝕜 (V b)] [∀ b, TopologicalSpace (V b)]
    {E : FiniteRankAtlas 𝕜 X} {F : FiniteRankAtlas 𝕜 W} (eE : ∀ x, E.Fiber x ≃L[𝕜] V (i x))
    (eF : ∀ w, F.Fiber w ≃L[𝕜] V (j w)) {ι κ : Type*} [Finite ι] [DecidableEq ι]
    [DecidableEq κ] {f : ∀ b, (ι → 𝕜) →L[𝕜] V b} {f' : ∀ b, (κ → 𝕜) →L[𝕜] V b} {U : Set B}
    (hU : IsOpen U) (hinv : ∀ b ∈ U, (f' b).IsInvertible)
    (hfE : ∀ k, ContinuousOn (fun x ↦
      (⟨x, (eE x).symm (f (i x) (Pi.single k 1))⟩ : TotalSpace Unit E.Fiber)) (i ⁻¹' U))
    (hfF : ∀ k, ContinuousOn (fun w ↦
      (⟨w, (eF w).symm (f (j w) (Pi.single k 1))⟩ : TotalSpace Unit F.Fiber)) (j ⁻¹' U))
    (hfE' : ∀ k, ContinuousOn (fun x ↦
      (⟨x, (eE x).symm (f' (i x) (Pi.single k 1))⟩ : TotalSpace Unit E.Fiber)) (i ⁻¹' U))
    (hfF' : ∀ k, ContinuousOn (fun w ↦
      (⟨w, (eF w).symm (f' (j w) (Pi.single k 1))⟩ : TotalSpace Unit F.Fiber)) (j ⁻¹' U)) :
    ContinuousOn (fun b ↦ (f' b).inverse.comp (f b)) U :=
  (hq.continuousOn_isOpen_iff_sumElim hU).2
    ⟨continuousOn_inverse_comp_comp i.continuous eE hU hinv hfE hfE',
      continuousOn_inverse_comp_comp j.continuous eF hU hinv hfF hfF'⟩

variable {X : Type w} [TopologicalSpace X] {Y : Set X} {Y' : Set B}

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
that is a bijection from `X ∖ Y` onto `B ∖ Y'`, where `B` has the quotient topology from `X` and
`Y'`. Morphisms `u` over `X` and `v` over `Y'` between the pullbacks of two bundles over `B` that
agree over `Y` are the pullbacks of a morphism over `B`. -/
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

/-- A morphism over `B` is determined by its pullbacks along two maps that jointly cover `B`. -/
theorem hom_ext_of_pullbackMap_eq {W : Type w'} [TopologicalSpace W] {A D : FiniteRankAtlas 𝕜 B}
    {f : C(X, B)} {g : C(W, B)} (h : Set.range f ∪ Set.range g = Set.univ) {w₁ w₂ : A ⟶ D}
    (hf : pullbackMap f w₁ = pullbackMap f w₂) (hg : pullbackMap g w₁ = pullbackMap g w₂) :
    w₁ = w₂ := by
  refine hom_ext fun b ↦ ?_
  obtain ⟨x, rfl⟩ | ⟨w, rfl⟩ := h.symm ▸ Set.mem_univ b
  exacts [fiberMap_eq_of_pullbackMap_eq f hf x, fiberMap_eq_of_pullbackMap_eq g hg w]

/-- **Patching functors are faithful.** Let `e` compare the pullbacks along the two ways round a
square with sides `f` and `g` into `B`. If `f` and `g` jointly cover `B`, then a morphism over `B`
is determined by the morphism of patching data given by its pullbacks along `f` and `g`. -/
theorem faithful_patchingFunctor_of_range_union_range {W : Type w'} [TopologicalSpace W]
    {S : Type*} [TopologicalSpace S] {f : C(X, B)} {g : C(W, B)} {p : C(S, X)} {q : C(S, W)}
    (e : pullbackFunctor 𝕜 f ⋙ pullbackFunctor 𝕜 p ≅ pullbackFunctor 𝕜 g ⋙ pullbackFunctor 𝕜 q)
    (h : Set.range f ∪ Set.range g = Set.univ) :
    (CategoricalPullback.patchingFunctor e).Faithful where
  map_injective {A D w₁ w₂} hw := by
    have hf := congrArg CategoricalPullback.Hom.fst hw
    have hg := congrArg CategoricalPullback.Hom.snd hw
    rw [CategoricalPullback.patchingFunctor_map_fst, CategoricalPullback.patchingFunctor_map_fst,
      pullbackFunctor_map, pullbackFunctor_map] at hf
    rw [CategoricalPullback.patchingFunctor_map_snd, CategoricalPullback.patchingFunctor_map_snd,
      pullbackFunctor_map, pullbackFunctor_map] at hg
    exact hom_ext_of_pullbackMap_eq h hf hg

/-- **The functor to patching data is faithful**, for a map of pairs `f : (X, Y) → (B, Y')` whose
image covers `B ∖ Y'`: a morphism over `B` is determined by its pullback to `X` and its restriction
to `Y'`. -/
theorem faithful_patchingFunctor (f : C(X, B)) (hf : Set.MapsTo f Y Y')
    (h : Y'ᶜ ⊆ Set.range f) :
    (CategoricalPullback.patchingFunctor (restrictFunctorCompPullbackIso 𝕜 f hf)).Faithful := by
  have hY' : Set.range (ContinuousMap.subtypeVal Y') = Y' := Subtype.range_coe
  exact faithful_patchingFunctor_of_range_union_range _
    (by rw [hY', Set.compl_subset_iff_union.1 h])

/-- **The functor to patching data is full**, for a map of pairs `f : (X, Y) → (B, Y')` that is a
bijection from `X ∖ Y` onto `B ∖ Y'`, where `B` has the quotient topology from `X` and `Y'`. -/
theorem full_patchingFunctor (f : C(X, B)) (hf : Set.MapsTo f Y Y') (hbij : Set.BijOn f Yᶜ Y'ᶜ)
    (hq : IsQuotientMap (Sum.elim f (Subtype.val : Y' → B))) :
    (CategoricalPullback.patchingFunctor (restrictFunctorCompPullbackIso 𝕜 f hf)).Full where
  map_surjective {A D} c := by
    -- The components of `restrictFunctorCompPullbackIso` are identities, so the compatibility of
    -- `c` says that its two components have the same pullback to `Y`.
    have h : pullbackMap (.subtypeVal Y) c.snd =
        pullbackMap ⟨hf.restrict f Y Y', f.continuous.restrict hf⟩ c.fst :=
      (Category.id_comp _).symm.trans <| (congrArg (· ≫ pullbackMap _ c.snd)
        (restrictFunctorCompPullbackIso_hom_app f hf A).symm).trans <| c.w.symm.trans <|
          (congrArg (pullbackMap _ c.fst ≫ ·) (restrictFunctorCompPullbackIso_hom_app f hf D)).trans
            (Category.comp_id _)
    -- `h` compares pullbacks of two different pairs of bundles that only agree by definition, so
    -- `fiberMap_pullbackMap` is applied to its sides by unification, not by `rw`.
    obtain ⟨w, hw, hw'⟩ := exists_hom_pullbackMap_eq_of_bijOn hf hbij hq c.snd c.fst fun x ↦
      (fiberMap_pullbackMap _ c.snd x).symm.trans <|
        (congrArg (fun k ↦ Hom.fiberMap k x) h).trans (fiberMap_pullbackMap _ c.fst x)
    exact ⟨w, CategoricalPullback.hom_ext
      ((CategoricalPullback.patchingFunctor_map_fst _ w).trans <|
        (pullbackFunctor_map _ _ w).trans hw')
      ((CategoricalPullback.patchingFunctor_map_snd _ w).trans <|
        (pullbackFunctor_map _ _ w).trans hw)⟩

variable (𝕜) in
/-- **The functor to patching data is fully faithful.** For a map of pairs `f : (X, Y) → (B, Y')`
that is a bijection from `X ∖ Y` onto `B ∖ Y'`, where `B` has the quotient topology from `X` and
`Y'`, bundles over `B` embed fully faithfully into the patching data of a bundle over `Y'` and a
bundle over `X` with an isomorphism of their pullbacks to `Y`. -/
noncomputable def fullyFaithfulPatchingFunctor (f : C(X, B)) (hf : Set.MapsTo f Y Y')
    (hbij : Set.BijOn f Yᶜ Y'ᶜ) (hq : IsQuotientMap (Sum.elim f (Subtype.val : Y' → B))) :
    (CategoricalPullback.patchingFunctor
      (restrictFunctorCompPullbackIso 𝕜 f hf)).FullyFaithful :=
  have := faithful_patchingFunctor (𝕜 := 𝕜) f hf (hbij.surjOn.trans (Set.image_subset_range _ _))
  have := full_patchingFunctor (𝕜 := 𝕜) f hf hbij hq
  .ofFullyFaithful _

end TauCeti.FiniteRankAtlas
