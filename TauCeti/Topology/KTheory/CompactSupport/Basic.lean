/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.Collapse
public import TauCeti.Topology.Compactification.OnePoint.Map
public import TauCeti.Topology.KTheory.Relative.Excision

/-!
# Compactly supported topological `K⁰`

For a topological space `X` and a nontrivially normed field `𝕜`, the compactly supported group
`TauCeti.CompactlySupportedTopologicalKZero 𝕜 X`, written `K_c(X)`, is the relative group
`K(X⁺, {∞})` of the one-point compactification `X⁺ = OnePoint X` relative to its point at infinity.
Its elements are classes of triples `(E, F, σ)` of bundles over `X⁺` with an isomorphism
`σ : E_∞ ≅ F_∞`, and all of the API of `TauCeti.RelativeTopologicalKZero` applies to it. Since the
point at infinity is a retract of `X⁺`, `K_c(X)` is also the reduced group `Kred(X⁺)`
(`TauCeti.RelativeTopologicalKZero.addEquivReduced`). This is the group in which the symbol of an
elliptic operator on a closed manifold `M` has its class, for `X` the cotangent bundle of `M`.

Compactly supported `K⁰` is contravariant for proper maps and covariant for open embeddings:

* a proper map `f : X → X'` extends to a continuous map `X⁺ → X'⁺` sending `∞` to `∞`, and pullback
  along it is `TauCeti.CompactlySupportedTopologicalKZero.pullback`;
* an open embedding `e : X → X'` into a Hausdorff space gives a continuous map `X'⁺ → X⁺` which
  is the inverse of `e` on its range and collapses everything else to `∞`
  (`TauCeti.onePointCollapse`), and pullback along it is the *extension*
  `TauCeti.CompactlySupportedTopologicalKZero.extend : K_c(X) → K_c(X')`.

Both are functorial, and extension commutes with pullback along a proper map whose preimage of the
open set is the other open set (`TauCeti.CompactlySupportedTopologicalKZero.pullback_extend`).
Restricting a triple from `X⁺` to `X` forgets the support: it gives the homomorphism
`TauCeti.CompactlySupportedTopologicalKZero.forgetSupport : K_c(X) → K⁰(X)`,
`[E, F, σ] ↦ [E|_X] - [F|_X]`. It is natural for proper maps, and for compact Hausdorff `X` and
`𝕜 = ℝ` or `ℂ` (`RCLike 𝕜`) it is an isomorphism
(`TauCeti.CompactlySupportedTopologicalKZero.forgetSupport_bijective`), because the point at
infinity is then isolated: `K_c(X) = K⁰(X)` for compact `X`. On a noncompact space it is
not: for the plane `K_c(ℂ) ≅ ℤ` while `K_c(ℂ) → K⁰(ℂ)` is zero
(`TauCeti/Topology/KTheory/CompactSupport/Plane.lean`). For empty `X` the group vanishes.

## Main definitions

* `TauCeti.CompactlySupportedTopologicalKZero`: the group `K_c(X) = K(X⁺, {∞})`.
* `TauCeti.CompactlySupportedTopologicalKZero.forgetSupport`: the homomorphism `K_c(X) → K⁰(X)`.
* `TauCeti.CompactlySupportedTopologicalKZero.pullback`: pullback along a proper map.
* `TauCeti.CompactlySupportedTopologicalKZero.extend`: extension along an open embedding.
* `TauCeti.CompactlySupportedTopologicalKZero.forgetSupportAddEquiv`: `K_c(X) ≃+ K⁰(X)` for compact
  Hausdorff `X` and `RCLike 𝕜`.

## Main results

* `TauCeti.CompactlySupportedTopologicalKZero.pullback_id`,
  `TauCeti.CompactlySupportedTopologicalKZero.pullback_comp`,
  `TauCeti.CompactlySupportedTopologicalKZero.extend_id`,
  `TauCeti.CompactlySupportedTopologicalKZero.extend_comp`: functoriality.
* `TauCeti.CompactlySupportedTopologicalKZero.pullback_extend`: base change of extension along
  proper maps.
* `TauCeti.CompactlySupportedTopologicalKZero.forgetSupport_pullback`: naturality of forgetting the
  support.
* `TauCeti.CompactlySupportedTopologicalKZero.forgetSupport_extend`: forgetting the support of an
  extended class is pullback of its difference class along the collapse `X' → X⁺`.
* `TauCeti.CompactlySupportedTopologicalKZero.extend_coe_injective`: extension along `X → X⁺` is
  injective.
* `TauCeti.CompactlySupportedTopologicalKZero.forgetSupport_bijective`: `K_c(X) = K⁰(X)` for compact
  Hausdorff `X` and `RCLike 𝕜`.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §2.4 (`K` of a locally compact space as the
  reduced group of its one-point compactification).
* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. **87** (1968),
  484–530, §2 (compactly supported `K`-theory, its contravariance for proper maps and its
  extension homomorphism for open embeddings).
* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS **34** (1968), 129–151, §2.
-/

public section

open OnePoint Topology

namespace TauCeti

universe u u' u'' v

section Field

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]
  {X' : Type u'} [TopologicalSpace X'] {X'' : Type u''} [TopologicalSpace X'']

variable (𝕜 X) in
/-- The compactly supported topological `K⁰` group `K_c(X)` of a space `X`: the relative group
`K(X⁺, {∞})` of the one-point compactification of `X` relative to its point at infinity, the
classes of triples `(E, F, σ)` of bundles over `X⁺` with an isomorphism `σ` of their fibres at
`∞`. -/
abbrev CompactlySupportedTopologicalKZero : Type (max u v) :=
  RelativeTopologicalKZero 𝕜 (OnePoint X) {∞}

namespace CompactlySupportedTopologicalKZero

/-- The difference map `K_c(X) = K(X⁺, {∞}) → K⁰(X⁺)` is injective, since the point at infinity is
a retract of `X⁺`. -/
theorem toTopologicalKZero_injective :
    Function.Injective (RelativeTopologicalKZero.toTopologicalKZero 𝕜 (OnePoint X) {∞}) :=
  RelativeTopologicalKZero.toTopologicalKZero_injective_of_retraction
    (.const _ ⟨∞, rfl⟩) (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)

/-! ### Forgetting the support -/

variable (𝕜 X) in
/-- Forgetting the support, `K_c(X) → K⁰(X)`: the difference class of a triple over `X⁺`,
restricted to `X`, `[E, F, σ] ↦ [E|_X] - [F|_X]`. -/
noncomputable def forgetSupport : CompactlySupportedTopologicalKZero 𝕜 X →+ TopologicalKZero 𝕜 X :=
  (TopologicalKZero.pullback 𝕜 ⟨((↑) : X → OnePoint X), continuous_coe⟩).comp
    (RelativeTopologicalKZero.toTopologicalKZero 𝕜 (OnePoint X) {∞})

theorem forgetSupport_apply (a : CompactlySupportedTopologicalKZero 𝕜 X) :
    forgetSupport 𝕜 X a = TopologicalKZero.pullback 𝕜 ⟨((↑) : X → OnePoint X), continuous_coe⟩
      (RelativeTopologicalKZero.toTopologicalKZero 𝕜 (OnePoint X) {∞} a) := (rfl)

/-- Forgetting the support of a triple `(A, D, σ)` gives the difference of the classes of the
restrictions of `A` and `D` to `X`. -/
@[simp]
theorem forgetSupport_of {A D : FiniteRankAtlas 𝕜 (OnePoint X)}
    (σ : (FiniteRankAtlas.restrictFunctor 𝕜 (OnePoint X) {∞}).obj A ≅
      (FiniteRankAtlas.restrictFunctor 𝕜 (OnePoint X) {∞}).obj D) :
    forgetSupport 𝕜 X (RelativeTopologicalKZero.of ⟨A, D, σ⟩) =
      SplitK0.of (A.pullback ⟨((↑) : X → OnePoint X), continuous_coe⟩) -
        SplitK0.of (D.pullback ⟨((↑) : X → OnePoint X), continuous_coe⟩) := by
  rw [forgetSupport_apply, RelativeTopologicalKZero.toTopologicalKZero_of, map_sub,
    TopologicalKZero.pullback_of, TopologicalKZero.pullback_of]

/-! ### Pullback along proper maps -/

variable (𝕜) in
/-- Pullback `K_c(X') → K_c(X)` along a proper map `f : X → X'`: pullback of triples along the
extension `OnePoint.map f : X⁺ → X'⁺`, which is continuous and sends `∞` to `∞`. -/
noncomputable def pullback (f : X → X') (hf : IsProperMap f) :
    CompactlySupportedTopologicalKZero 𝕜 X' →+ CompactlySupportedTopologicalKZero 𝕜 X :=
  RelativeTopologicalKZero.pullback 𝕜 ⟨OnePoint.map f, continuous_onePointMap_of_isProperMap hf⟩
    (Set.mapsTo_singleton.2 (OnePoint.map_infty f))

theorem pullback_def (f : X → X') (hf : IsProperMap f) :
    pullback 𝕜 f hf = RelativeTopologicalKZero.pullback 𝕜
      ⟨OnePoint.map f, continuous_onePointMap_of_isProperMap hf⟩
      (Set.mapsTo_singleton.2 (OnePoint.map_infty f)) :=
  (rfl)

/-- The pullback of the class of a triple `(A, D, σ)` along a proper map `f` is the class of the
triple pulled back along `OnePoint.map f : X⁺ → X'⁺`. -/
@[simp]
theorem pullback_of (f : X → X') (hf : IsProperMap f) {A D : FiniteRankAtlas 𝕜 (OnePoint X')}
    (σ : (FiniteRankAtlas.restrictFunctor 𝕜 (OnePoint X') {∞}).obj A ≅
      (FiniteRankAtlas.restrictFunctor 𝕜 (OnePoint X') {∞}).obj D) :
    pullback 𝕜 f hf (RelativeTopologicalKZero.of ⟨A, D, σ⟩) =
      RelativeTopologicalKZero.of
        ⟨A.pullback ⟨OnePoint.map f, continuous_onePointMap_of_isProperMap hf⟩,
          D.pullback ⟨OnePoint.map f, continuous_onePointMap_of_isProperMap hf⟩,
          (FiniteRankAtlas.pullbackFunctor 𝕜
            ⟨(Set.mapsTo_singleton.2 (OnePoint.map_infty f)).restrict (OnePoint.map f) {∞} {∞},
              (continuous_onePointMap_of_isProperMap hf).restrict _⟩).mapIso σ⟩ :=
  RelativeTopologicalKZero.pullback_of _ _ σ

/-- The difference class in `K⁰(X⁺)` of a pulled back class is the pullback of its difference class
along `OnePoint.map f : X⁺ → X'⁺`. -/
@[simp]
theorem toTopologicalKZero_pullback (f : X → X') (hf : IsProperMap f)
    (a : CompactlySupportedTopologicalKZero 𝕜 X') :
    RelativeTopologicalKZero.toTopologicalKZero 𝕜 (OnePoint X) {∞} (pullback 𝕜 f hf a) =
      TopologicalKZero.pullback 𝕜 ⟨OnePoint.map f, continuous_onePointMap_of_isProperMap hf⟩
        (RelativeTopologicalKZero.toTopologicalKZero 𝕜 (OnePoint X') {∞} a) :=
  RelativeTopologicalKZero.toTopologicalKZero_pullback _ _ a

variable (𝕜 X) in
/-- Pullback along the identity is the identity. -/
@[simp]
theorem pullback_id : pullback 𝕜 (id : X → X) isProperMap_id = AddMonoidHom.id _ := by
  rw [pullback_def, RelativeTopologicalKZero.pullback_congr (g := .id (OnePoint X))
    (ContinuousMap.ext fun x ↦ congrFun OnePoint.map_id x) _ (Set.mapsTo_id _),
    RelativeTopologicalKZero.pullback_id]

/-- Pullback along a composite of proper maps is the composite of the pullbacks, in the opposite
order. -/
theorem pullback_comp (g : X' → X'') (hg : IsProperMap g) (f : X → X') (hf : IsProperMap f) :
    pullback 𝕜 (g ∘ f) (hg.comp hf) = (pullback 𝕜 f hf).comp (pullback 𝕜 g hg) := by
  rw [pullback_def, pullback_def, pullback_def, ← RelativeTopologicalKZero.pullback_comp]
  exact RelativeTopologicalKZero.pullback_congr
    (ContinuousMap.ext fun x ↦ congrFun (OnePoint.map_comp g f) x) _ _

/-- Applied form of `TauCeti.CompactlySupportedTopologicalKZero.pullback_comp`. -/
@[simp]
theorem pullback_pullback (g : X' → X'') (hg : IsProperMap g) (f : X → X') (hf : IsProperMap f)
    (a : CompactlySupportedTopologicalKZero 𝕜 X'') :
    pullback 𝕜 f hf (pullback 𝕜 g hg a) = pullback 𝕜 (g ∘ f) (hg.comp hf) a := by
  rw [pullback_comp, AddMonoidHom.comp_apply]

/-- **Forgetting the support is natural for proper maps.** -/
@[simp]
theorem forgetSupport_pullback (f : X → X') (hf : IsProperMap f)
    (a : CompactlySupportedTopologicalKZero 𝕜 X') :
    forgetSupport 𝕜 X (pullback 𝕜 f hf a) =
      TopologicalKZero.pullback 𝕜 ⟨f, hf.continuous⟩ (forgetSupport 𝕜 X' a) := by
  rw [forgetSupport_apply, forgetSupport_apply, toTopologicalKZero_pullback,
    TopologicalKZero.pullback_pullback, TopologicalKZero.pullback_pullback]
  exact congrArg (fun φ ↦ TopologicalKZero.pullback 𝕜 φ _)
    (ContinuousMap.ext fun x ↦ OnePoint.map_some f x)

/-! ### Extension along open embeddings -/

section Extend

variable [T2Space X'] {e : X → X'}

variable (𝕜) in
/-- **Extension along an open embedding**, `K_c(X) → K_c(X')` for an open embedding `e : X → X'`
into a Hausdorff space: pullback of triples along the continuous map `X'⁺ → X⁺` that inverts `e`
on its range and sends every other point to `∞` (`TauCeti.onePointCollapse`). -/
noncomputable def extend (e : X → X') (he : IsOpenEmbedding e) :
    CompactlySupportedTopologicalKZero 𝕜 X →+ CompactlySupportedTopologicalKZero 𝕜 X' :=
  RelativeTopologicalKZero.pullback 𝕜
    ⟨onePointCollapse (((↑) : X' → OnePoint X') ∘ e) id,
      continuous_onePointCollapse_coe_comp he isProperMap_id⟩
    (Set.mapsTo_singleton.2 (onePointCollapse_coe_comp_infty e id))

theorem extend_def (he : IsOpenEmbedding e) :
    extend 𝕜 e he = RelativeTopologicalKZero.pullback 𝕜
      ⟨onePointCollapse (((↑) : X' → OnePoint X') ∘ e) id,
        continuous_onePointCollapse_coe_comp he isProperMap_id⟩
      (Set.mapsTo_singleton.2 (onePointCollapse_coe_comp_infty e id)) := (rfl)

/-- The extension of the class of a triple `(A, D, σ)` along an open embedding `e` is the class of
the triple pulled back along the collapse `X'⁺ → X⁺`, which inverts `e` on its range and sends every
other point to `∞`. -/
@[simp]
theorem extend_of (he : IsOpenEmbedding e) {A D : FiniteRankAtlas 𝕜 (OnePoint X)}
    (σ : (FiniteRankAtlas.restrictFunctor 𝕜 (OnePoint X) {∞}).obj A ≅
      (FiniteRankAtlas.restrictFunctor 𝕜 (OnePoint X) {∞}).obj D) :
    extend 𝕜 e he (RelativeTopologicalKZero.of ⟨A, D, σ⟩) =
      RelativeTopologicalKZero.of
        ⟨A.pullback ⟨onePointCollapse (((↑) : X' → OnePoint X') ∘ e) id,
            continuous_onePointCollapse_coe_comp he isProperMap_id⟩,
          D.pullback ⟨onePointCollapse (((↑) : X' → OnePoint X') ∘ e) id,
            continuous_onePointCollapse_coe_comp he isProperMap_id⟩,
          (FiniteRankAtlas.pullbackFunctor 𝕜
            ⟨(Set.mapsTo_singleton.2 (onePointCollapse_coe_comp_infty e id)).restrict
                (onePointCollapse (((↑) : X' → OnePoint X') ∘ e) id) {∞} {∞},
              (continuous_onePointCollapse_coe_comp he isProperMap_id).restrict _⟩).mapIso σ⟩ :=
  RelativeTopologicalKZero.pullback_of _ _ σ

/-- The difference class in `K⁰(X'⁺)` of an extended class is the pullback of its difference class
along the collapse `X'⁺ → X⁺`, which inverts `e` on its range and sends every other point to
`∞`. -/
@[simp]
theorem toTopologicalKZero_extend (he : IsOpenEmbedding e)
    (a : CompactlySupportedTopologicalKZero 𝕜 X) :
    RelativeTopologicalKZero.toTopologicalKZero 𝕜 (OnePoint X') {∞} (extend 𝕜 e he a) =
      TopologicalKZero.pullback 𝕜 ⟨onePointCollapse (((↑) : X' → OnePoint X') ∘ e) id,
        continuous_onePointCollapse_coe_comp he isProperMap_id⟩
        (RelativeTopologicalKZero.toTopologicalKZero 𝕜 (OnePoint X) {∞} a) :=
  RelativeTopologicalKZero.toTopologicalKZero_pullback _ _ a

variable (𝕜 X) in
/-- Extension along the identity is the identity. -/
@[simp]
theorem extend_id [T2Space X] : extend 𝕜 (id : X → X) .id = AddMonoidHom.id _ := by
  rw [extend_def, RelativeTopologicalKZero.pullback_congr (g := .id (OnePoint X))
    (ContinuousMap.ext fun x ↦ congrFun onePointCollapse_coe_id x) _ (Set.mapsTo_id _),
    RelativeTopologicalKZero.pullback_id]

/-- Extension along a composite of open embeddings is the composite of the extensions. -/
theorem extend_comp [T2Space X''] {e₂ : X' → X''} (he₂ : IsOpenEmbedding e₂)
    (he : IsOpenEmbedding e) :
    extend 𝕜 (e₂ ∘ e) (he₂.comp he) = (extend 𝕜 e₂ he₂).comp (extend 𝕜 e he) := by
  rw [extend_def, extend_def, extend_def, ← RelativeTopologicalKZero.pullback_comp]
  exact RelativeTopologicalKZero.pullback_congr (ContinuousMap.ext fun x ↦ congrFun
    (onePointCollapse_comp_onePointCollapse he₂.injective he.injective).symm x) _ _

/-- Applied form of `TauCeti.CompactlySupportedTopologicalKZero.extend_comp`. -/
@[simp]
theorem extend_extend [T2Space X''] {e₂ : X' → X''} (he₂ : IsOpenEmbedding e₂)
    (he : IsOpenEmbedding e) (a : CompactlySupportedTopologicalKZero 𝕜 X) :
    extend 𝕜 e₂ he₂ (extend 𝕜 e he a) = extend 𝕜 (e₂ ∘ e) (he₂.comp he) a := by
  rw [extend_comp, AddMonoidHom.comp_apply]

/-- **Forgetting the support of an extended class.** The class `extend e a` restricted to `X'` is
the pullback of the difference class of `a` on `X⁺` along the collapse `X' → X⁺`, which inverts `e`
on its range and sends every other point to `∞`. -/
theorem forgetSupport_extend (he : IsOpenEmbedding e) (a : CompactlySupportedTopologicalKZero 𝕜 X) :
    forgetSupport 𝕜 X' (extend 𝕜 e he a) =
      TopologicalKZero.pullback 𝕜 ⟨onePointCollapse e id,
        continuous_onePointCollapse he isProperMap_id⟩
        (RelativeTopologicalKZero.toTopologicalKZero 𝕜 (OnePoint X) {∞} a) := by
  rw [forgetSupport_apply, toTopologicalKZero_extend, TopologicalKZero.pullback_pullback]
  congr 2
  exact ContinuousMap.ext fun x ↦ onePointCollapse_coe_comp_coe e id x

end Extend

/-- Extending a class of `K_c(X) = K(X⁺, {∞})` along the inclusion `X → X⁺` and forgetting the
support gives its difference class in `K⁰(X⁺)`. -/
@[simp]
theorem forgetSupport_extend_coe [LocallyCompactSpace X] [T2Space X]
    (a : CompactlySupportedTopologicalKZero 𝕜 X) :
    forgetSupport 𝕜 (OnePoint X) (extend 𝕜 ((↑) : X → OnePoint X) isOpenEmbedding_coe a) =
      RelativeTopologicalKZero.toTopologicalKZero 𝕜 (OnePoint X) {∞} a := by
  have h : (⟨onePointCollapse ((↑) : X → OnePoint X) id,
      continuous_onePointCollapse isOpenEmbedding_coe isProperMap_id⟩ :
        C(OnePoint X, OnePoint X)) = .id _ :=
    ContinuousMap.ext fun x ↦ congrFun onePointCollapse_coe_id x
  rw [forgetSupport_extend, h, TopologicalKZero.pullback_id, AddMonoidHom.id_apply]

/-- Extension along the inclusion `X → X⁺` is injective. -/
theorem extend_coe_injective [LocallyCompactSpace X] [T2Space X] :
    Function.Injective (extend 𝕜 ((↑) : X → OnePoint X) isOpenEmbedding_coe) := fun a b h ↦
  -- Forgetting the support of the extended class recovers the difference class on `X⁺`, which
  -- determines the class since the point at infinity is a retract of `X⁺`.
  toTopologicalKZero_injective <| by simpa using congrArg (forgetSupport 𝕜 (OnePoint X)) h

/-- **Base change of extension.** Let `e : U → X'` and `e' : V → X` be open embeddings into
Hausdorff spaces, and `f : X → X'` and `g : V → U` proper maps with `f ∘ e' = e ∘ g`, such that
`f` maps no point outside the range of `e'` into the range of `e`, as for `V = f⁻¹(U)` and
`g = f|_V`. Then pulling back an extended class along `f` is extending its pullback along `g`. -/
theorem pullback_extend [T2Space X] [T2Space X'] {U : Type*} [TopologicalSpace U] {V : Type*}
    [TopologicalSpace V] {e : U → X'} (he : IsOpenEmbedding e) {e' : V → X}
    (he' : IsOpenEmbedding e') {f : X → X'} (hf : IsProperMap f) {g : V → U} (hg : IsProperMap g)
    (hcomm : f ∘ e' = e ∘ g) (hpre : f ⁻¹' Set.range e ⊆ Set.range e')
    (a : CompactlySupportedTopologicalKZero 𝕜 U) :
    pullback 𝕜 f hf (extend 𝕜 e he a) = extend 𝕜 e' he' (pullback 𝕜 g hg a) := by
  rw [pullback_def, extend_def, extend_def, pullback_def,
    RelativeTopologicalKZero.pullback_pullback, RelativeTopologicalKZero.pullback_pullback]
  refine congrFun (congrArg DFunLike.coe (RelativeTopologicalKZero.pullback_congr
    (ContinuousMap.ext fun x ↦ ?_) _ _)) a
  have hinj' : Function.Injective (((↑) : X → OnePoint X) ∘ e') := coe_injective.comp he'.injective
  -- Both maps are the collapse along `(↑) ∘ e'` and `g`.
  refine (congrFun (onePointCollapse_comp_of_comp_eq (coe_injective.comp he.injective) hinj'
    (k := OnePoint.map f) (φ := g) ?_ ?_) x).trans (map_onePointCollapse hinj' g x).symm
  · ext1 v
    rw [Function.comp_apply, Function.comp_apply, OnePoint.map_some]
    exact congrArg ((↑) : X' → OnePoint X') (congrFun hcomm v)
  · intro m hm
    induction m using OnePoint.rec with
    | infty =>
      rw [Set.mem_preimage, OnePoint.map_infty] at hm
      obtain ⟨u, hu⟩ := hm
      exact (coe_ne_infty _ hu).elim
    | coe x =>
      rw [Set.mem_preimage, OnePoint.map_some] at hm
      obtain ⟨u, hu⟩ := hm
      obtain ⟨v, rfl⟩ := hpre ⟨u, coe_injective hu⟩
      exact ⟨v, rfl⟩

/-! ### The empty space -/

/-- The compactly supported group of the empty space vanishes: its one-point compactification is
the point at infinity. -/
instance [IsEmpty X] : Subsingleton (CompactlySupportedTopologicalKZero 𝕜 X) := by
  have h : ({∞} : Set (OnePoint X)) = Set.univ := (Set.singleton_nonempty _).eq_univ
  unfold CompactlySupportedTopologicalKZero
  rw [h]
  infer_instance

end CompactlySupportedTopologicalKZero

end Field

/-! ### Compact spaces -/

section Compact

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

namespace CompactlySupportedTopologicalKZero

/-- **`K_c(X) = K⁰(X)` for compact Hausdorff `X`.** The point at infinity of `X⁺` is then isolated,
and forgetting the support is bijective. -/
theorem forgetSupport_bijective : Function.Bijective (forgetSupport 𝕜 X) := by
  have hcoe : Set.MapsTo ((↑) : X → OnePoint X) ∅ {∞} := Set.mapsTo_empty _ _
  have hbij : Set.BijOn ((↑) : X → OnePoint X) (∅ : Set X)ᶜ {∞}ᶜ := by
    rw [Set.compl_empty, compl_infty]
    exact ⟨fun x _ ↦ Set.mem_range_self x, coe_injective.injOn,
      fun _ ⟨x, hx⟩ ↦ ⟨x, Set.mem_univ x, hx⟩⟩
  have h : ⇑(forgetSupport 𝕜 X) = RelativeTopologicalKZero.toTopologicalKZero 𝕜 X ∅ ∘
      RelativeTopologicalKZero.pullback 𝕜 ⟨((↑) : X → OnePoint X), continuous_coe⟩ hcoe := by
    ext a
    rw [Function.comp_apply, RelativeTopologicalKZero.toTopologicalKZero_pullback,
      forgetSupport_apply]
  rw [h]
  exact RelativeTopologicalKZero.bijective_toTopologicalKZero_of_isEmpty.comp
    (RelativeTopologicalKZero.pullback_bijective_of_bijOn _ hcoe isClosed_singleton hbij)

variable (𝕜 X) in
/-- For a compact Hausdorff space `X`, forgetting the support is an isomorphism
`K_c(X) ≃+ K⁰(X)`. -/
noncomputable def forgetSupportAddEquiv :
    CompactlySupportedTopologicalKZero 𝕜 X ≃+ TopologicalKZero 𝕜 X :=
  .ofBijective (forgetSupport 𝕜 X) forgetSupport_bijective

@[simp]
theorem forgetSupportAddEquiv_apply (a : CompactlySupportedTopologicalKZero 𝕜 X) :
    forgetSupportAddEquiv 𝕜 X a = forgetSupport 𝕜 X a := (rfl)

/-- Forgetting the support undoes the inverse of
`TauCeti.CompactlySupportedTopologicalKZero.forgetSupportAddEquiv`. -/
@[simp]
theorem forgetSupport_forgetSupportAddEquiv_symm (b : TopologicalKZero 𝕜 X) :
    forgetSupport 𝕜 X ((forgetSupportAddEquiv 𝕜 X).symm b) = b :=
  (forgetSupportAddEquiv 𝕜 X).apply_symm_apply b

/-- The inverse of `TauCeti.CompactlySupportedTopologicalKZero.forgetSupportAddEquiv` undoes
forgetting the support. -/
@[simp]
theorem forgetSupportAddEquiv_symm_forgetSupport (a : CompactlySupportedTopologicalKZero 𝕜 X) :
    (forgetSupportAddEquiv 𝕜 X).symm (forgetSupport 𝕜 X a) = a :=
  (forgetSupportAddEquiv 𝕜 X).symm_apply_apply a

end CompactlySupportedTopologicalKZero

end Compact

end TauCeti
