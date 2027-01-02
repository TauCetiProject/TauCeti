/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.PatchedModule
public import TauCeti.Topology.ContinuousMap.Algebra
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.Existence
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Section.Pullback
import TauCeti.CategoryTheory.Limits.Types.Pushouts
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Section.SerreSwan

/-!
# Sections of a clutched bundle as a patched module

Let `X` be the pushout of `m : S ⟶ A` and `g : S ⟶ B`. Restriction of functions gives a commutative
square of rings

```text
  C(X, 𝕜) ──→ C(B, 𝕜)
     │           │
     ↓           ↓
  C(A, 𝕜) ──→ C(S, 𝕜)
```

Let `E` and `F` be real or complex vector bundles over `A` and `B`, and `φ : m* E ⟶ g* F` a map of
their pullbacks to `S`. When `B` is compact and normal, `φ` induces a `C(S, 𝕜)`-linear map

`C(S, 𝕜) ⊗ Γ(A, E) → C(S, 𝕜) ⊗ Γ(B, F)`,

the *gluing map on sections* `TauCeti.FiniteRankAtlas.Section.gluing φ`, because the sections of
`g* F` are the extension of scalars of the sections of `F`. It sends `1 ⊗ s` to `1 ⊗ t` exactly when
`φ (s (m x)) = t (g x)` for all `x : S`
(`TauCeti.FiniteRankAtlas.Section.gluing_one_tmul_eq_iff_forall`). So the patched module

`M(Γ(A, E), Γ(B, F), φ) = {(s, t) | φ (1 ⊗ s) = 1 ⊗ t}`

of Milnor (`TauCeti.PatchedModule`) consists of the pairs of sections which `φ` matches over `S`.
When `A` is compact and normal too, the gluing map of an isomorphism `φ` is an isomorphism
(`TauCeti.FiniteRankAtlas.Section.gluingEquiv`).

A section of a bundle `D` over `X` is the same as a pair of sections of its pullbacks to `A` and `B`
which agree over `S` (`TauCeti.FiniteRankAtlas.Section.existsUnique_pullback_eq_of_isPushout`, for
bundles over any nontrivially normed field and without conditions on the spaces). So if the
pullbacks of `D` are `E` and `F`, compatibly with `φ`, and `B` is compact and normal, then the
sections of `D` are the patched module, by the isomorphism of `C(X, 𝕜)`-modules
`TauCeti.FiniteRankAtlas.Section.equivPatchedModule`. In particular, when `m` is a closed embedding,
`A` is normal and paracompact and `B` is compact and regular, the module of sections of the bundle
clutched from `(E, F, φ)` is the patched module of `(Γ(A, E), Γ(B, F), φ)`, naturally in the
clutching datum (`TauCeti.FiniteRankAtlas.clutchedSectionEquiv`,
`TauCeti.FiniteRankAtlas.clutchedSectionEquiv_map`).

Conversely, when `A` and `B` are compact and normal, every pair of finitely generated projective
modules over `C(A, 𝕜)` and `C(B, 𝕜)` with an isomorphism `α` of their extensions to `C(S, 𝕜)` comes
from a clutching datum (`TauCeti.FiniteRankAtlas.exists_linearEquiv_section_gluing_eq`). If moreover
`m` is a closed embedding and `B` is regular, its patched module is the module of sections of a
clutched bundle (`TauCeti.FiniteRankAtlas.exists_clutchedSection_linearEquiv_patchedModule`).

## Main definitions

* `TauCeti.FiniteRankAtlas.Section.gluing`: the gluing map on sections of a bundle map.
* `TauCeti.FiniteRankAtlas.Section.gluingEquiv`: the gluing map of an isomorphism of bundles, as a
  linear equivalence.
* `TauCeti.FiniteRankAtlas.Section.equivPatchedModule`: the sections of a bundle over a pushout are
  the patched module of the sections of its pullbacks.
* `TauCeti.FiniteRankAtlas.clutchedSectionEquiv`: the sections of a clutched bundle are the patched
  module of its clutching datum.

## Main results

* `TauCeti.FiniteRankAtlas.Section.gluing_one_tmul_eq_iff`: the patching condition on a pair of
  sections.
* `TauCeti.FiniteRankAtlas.Section.gluing_map`: the gluing map is natural.
* `TauCeti.FiniteRankAtlas.Section.existsUnique_pullback_eq_of_isPushout`: sections of a bundle over
  a pushout are glued uniquely from sections of its pullbacks to the two sides.
* `TauCeti.FiniteRankAtlas.Section.gluing_map_baseChange`: for the pullbacks of a bundle over `X`
  with their canonical identification over `S`, the gluing map is the canonical gluing isomorphism
  `TauCeti.BalancedExtension.commSqEquiv` of the module of sections.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4 (clutching).
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72, Princeton
  University Press (1971), §2 (patched modules).
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter I, Theorem 2.7 (Milnor patching) and §4 (vector bundles, their
  clutching and Swan's theorem).
-/

public section

open Bundle CategoryTheory CategoryTheory.Limits Topology
open scoped CategoryTheory.Limits.CategoricalPullback

namespace TauCeti.FiniteRankAtlas

universe u v

namespace Section

section Gluing

variable {𝕜 : Type v} [RCLike 𝕜] {S A B X : Type*} [TopologicalSpace S] [TopologicalSpace A]
  [TopologicalSpace B] [TopologicalSpace X] {m : C(S, A)} {g : C(S, B)}
  {E E' : FiniteRankAtlas 𝕜 A} {F F' : FiniteRankAtlas 𝕜 B}

variable [CompactSpace B] [NormalSpace B]

/-- The **gluing map on sections** `C(S, 𝕜) ⊗ Γ(A, E) → C(S, 𝕜) ⊗ Γ(B, F)` of a bundle map
`φ : m* E ⟶ g* F` over `S`. It is the action of `φ` on sections, read through the comparison maps
`c ⊗ s ↦ c • (s ∘ m)` and `c ⊗ t ↦ c • (t ∘ g)`. The second is an isomorphism because `B` is compact
and normal. -/
noncomputable def gluing (φ : E.pullback m ⟶ F.pullback g) :
    BalancedExtension (ContinuousMap.compRightAlgHom 𝕜 𝕜 m : C(A, 𝕜) →+* C(S, 𝕜)) E.Section
      →ₗ[C(S, 𝕜)]
    BalancedExtension (ContinuousMap.compRightAlgHom 𝕜 𝕜 g : C(B, 𝕜) →+* C(S, 𝕜)) F.Section :=
  (baseChangeEquiv F g).symm.toLinearMap ∘ₗ map φ ∘ₗ baseChange E m

/-- The gluing map on sections, in terms of the two comparison maps. -/
theorem gluing_apply (φ : E.pullback m ⟶ F.pullback g) (z : BalancedExtension _ E.Section) :
    gluing φ z = (baseChangeEquiv F g).symm (map φ (baseChange E m z)) := (rfl)

/-- The defining property of the gluing map: the comparison maps intertwine it with the action of
`φ` on sections. -/
@[simp]
theorem baseChange_gluing (φ : E.pullback m ⟶ F.pullback g) (z : BalancedExtension _ E.Section) :
    baseChange F g (gluing φ z) = map φ (baseChange E m z) := by
  rw [gluing_apply, ← baseChangeEquiv_apply, LinearEquiv.apply_symm_apply]

/-- **The patching condition.** The gluing map sends `1 ⊗ s` to `1 ⊗ t` exactly when `φ` sends the
pullback of `s` to the pullback of `t`. -/
theorem gluing_one_tmul_eq_iff {φ : E.pullback m ⟶ F.pullback g} {s : E.Section} {t : F.Section} :
    gluing φ (BalancedExtension.tmul _ 1 s) = BalancedExtension.tmul _ 1 t ↔
      map φ (pullback m s) = pullback g t := by
  rw [gluing_apply, LinearEquiv.symm_apply_eq, baseChangeEquiv_apply, baseChange_one_tmul,
    baseChange_one_tmul]

/-- The patching condition, pointwise: the gluing map sends `1 ⊗ s` to `1 ⊗ t` exactly when
`φ (s (m x)) = t (g x)` for all `x : S`. -/
theorem gluing_one_tmul_eq_iff_forall {φ : E.pullback m ⟶ F.pullback g} {s : E.Section}
    {t : F.Section} :
    gluing φ (BalancedExtension.tmul _ 1 s) = BalancedExtension.tmul _ 1 t ↔
      ∀ x, φ.fiberMap x (s (m x)) = t (g x) := by
  rw [gluing_one_tmul_eq_iff, Section.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [map_apply, pullback_apply, pullback_apply]

/-- **The gluing map is natural.** Bundle maps `a : E ⟶ E'` and `b : F ⟶ F'` that intertwine `φ` and
`φ'` over `S` intertwine their gluing maps. -/
theorem gluing_map {φ : E.pullback m ⟶ F.pullback g} {φ' : E'.pullback m ⟶ F'.pullback g}
    {a : E ⟶ E'} {b : F ⟶ F'} (h : pullbackMap m a ≫ φ' = φ ≫ pullbackMap g b)
    (z : BalancedExtension _ E.Section) :
    gluing φ' (BalancedExtension.map _ (map a) z) =
      BalancedExtension.map _ (map b) (gluing φ z) := by
  rw [gluing_apply, LinearEquiv.symm_apply_eq]
  simpa [baseChange_map] using map_map_of_comp_eq_comp h (baseChange E m z)

/-- The gluing map of a composite of bundle maps over `S` is the composite of the gluing maps. -/
theorem gluing_comp {C : Type*} [TopologicalSpace C] [CompactSpace C] [NormalSpace C] {k : C(S, C)}
    {G : FiniteRankAtlas 𝕜 C} (φ : E.pullback m ⟶ F.pullback g) (ψ : F.pullback g ⟶ G.pullback k) :
    gluing (φ ≫ ψ) = gluing ψ ∘ₗ gluing φ :=
  LinearMap.ext fun z ↦ by
    rw [LinearMap.comp_apply, gluing_apply, gluing_apply ψ, baseChange_gluing, map_comp,
      LinearMap.comp_apply]

/-- The gluing map of an identity is the identity. -/
@[simp]
theorem gluing_id (F : FiniteRankAtlas 𝕜 B) (g : C(S, B)) :
    gluing (𝟙 (F.pullback g)) = LinearMap.id :=
  LinearMap.ext fun z ↦ by
    rw [gluing_apply, map_id, LinearMap.id_apply, LinearMap.id_apply, LinearEquiv.symm_apply_eq,
      baseChangeEquiv_apply]

section GluingEquiv

variable [CompactSpace A] [NormalSpace A]

/-- The gluing map on sections of an isomorphism `m* E ≅ g* F`, as an isomorphism
`C(S, 𝕜) ⊗ Γ(A, E) ≃ C(S, 𝕜) ⊗ Γ(B, F)`. Its inverse is the gluing map of the inverse. -/
noncomputable def gluingEquiv (e : E.pullback m ≅ F.pullback g) :
    BalancedExtension (ContinuousMap.compRightAlgHom 𝕜 𝕜 m : C(A, 𝕜) →+* C(S, 𝕜)) E.Section
      ≃ₗ[C(S, 𝕜)]
    BalancedExtension (ContinuousMap.compRightAlgHom 𝕜 𝕜 g : C(B, 𝕜) →+* C(S, 𝕜)) F.Section :=
  .ofLinearMap (gluing e.hom) (gluing e.inv) (by rw [← gluing_comp, e.inv_hom_id, gluing_id])
    (by rw [← gluing_comp, e.hom_inv_id, gluing_id])

variable (e : E.pullback m ≅ F.pullback g)

@[simp]
theorem gluingEquiv_apply (z : BalancedExtension _ E.Section) :
    gluingEquiv e z = gluing e.hom z := (rfl)

@[simp]
theorem gluingEquiv_symm_apply (z : BalancedExtension _ F.Section) :
    (gluingEquiv e).symm z = gluing e.inv z := (rfl)

@[simp]
theorem coe_gluingEquiv : (gluingEquiv e).toLinearMap = gluing e.hom :=
  LinearMap.ext (gluingEquiv_apply e)

@[simp]
theorem coe_gluingEquiv_symm : (gluingEquiv e).symm.toLinearMap = gluing e.inv :=
  LinearMap.ext (gluingEquiv_symm_apply e)

end GluingEquiv

section CommSq

variable {i : C(A, X)} {j : C(B, X)}

/-- Let `D` be a bundle over the corner of a commutative square `i ∘ m = j ∘ g`, and let `a` and `b`
be maps from its pullbacks to `E` and `F` that are compatible with `φ` over `S`. Then the pullbacks
of a section `s` of `D`, mapped to `E` and `F`, satisfy the patching condition for `φ`. -/
theorem gluing_one_tmul_map_pullback (h : i.comp m = j.comp g) {D : FiniteRankAtlas 𝕜 X}
    {φ : E.pullback m ⟶ F.pullback g} {a : D.pullback i ⟶ E} {b : D.pullback j ⟶ F}
    (H : pullbackMap m a ≫ φ =
      (pullbackFunctorCompIsoOfCommSq 𝕜 h).hom.app D ≫ pullbackMap g b) (s : D.Section) :
    gluing φ (BalancedExtension.tmul _ 1 (map a (pullback i s))) =
      BalancedExtension.tmul _ 1 (map b (pullback j s)) := by
  rw [gluing_one_tmul_eq_iff, map_pullback_map_eq m H, ← map_pullback]
  -- `H` is about values of composite functors, which are the iterated pullbacks by definition.
  exact congrArg _ (map_pullbackFunctorCompIsoOfCommSq_hom_app h s)

/-- For the two pullbacks of a bundle `D` over `X`, identified over `S` in the canonical way, the
gluing map is the canonical gluing isomorphism
`C(S, 𝕜) ⊗ (C(A, 𝕜) ⊗ Γ(X, D)) ≃ C(S, 𝕜) ⊗ (C(B, 𝕜) ⊗ Γ(X, D))` of the module `Γ(X, D)`. -/
theorem gluing_map_baseChange (h : i.comp m = j.comp g) (D : FiniteRankAtlas 𝕜 X)
    (z : BalancedExtension _ (BalancedExtension _ D.Section)) :
    gluing (E := D.pullback i) (F := D.pullback j)
        ((pullbackFunctorCompIsoOfCommSq 𝕜 h).hom.app D)
        (BalancedExtension.map _ (baseChange D i) z) =
      BalancedExtension.map _ (baseChange D j) (BalancedExtension.commSqEquiv
        (ContinuousMap.toRingHom_compRightAlgHom_comp_eq 𝕜 𝕜 h) D.Section z) := by
  have H : gluing (E := D.pullback i) (F := D.pullback j)
          ((pullbackFunctorCompIsoOfCommSq 𝕜 h).hom.app D) ∘ₗ
        BalancedExtension.map _ (baseChange D i) =
      BalancedExtension.map _ (baseChange D j) ∘ₗ (BalancedExtension.commSqEquiv
        (ContinuousMap.toRingHom_compRightAlgHom_comp_eq 𝕜 𝕜 h) D.Section).toLinearMap :=
    BalancedExtension.hom_ext₂ fun s ↦ by
      simpa [baseChange_one_tmul] using
        (gluing_one_tmul_eq_iff (E := D.pullback i) (F := D.pullback j)).2
          (map_pullbackFunctorCompIsoOfCommSq_hom_app h s)
  exact LinearMap.congr_fun H z

/-- `TauCeti.FiniteRankAtlas.Section.gluing_map_baseChange`, read through the inverses of the
comparison isomorphisms of `D`. -/
theorem commSqEquiv_map_baseChangeEquiv_symm [CompactSpace X] [NormalSpace X]
    (h : i.comp m = j.comp g) (D : FiniteRankAtlas 𝕜 X)
    (z : BalancedExtension _ (D.pullback i).Section) :
    BalancedExtension.commSqEquiv (ContinuousMap.toRingHom_compRightAlgHom_comp_eq 𝕜 𝕜 h) D.Section
        (BalancedExtension.map _ (baseChangeEquiv D i).symm.toLinearMap z) =
      BalancedExtension.map _ (baseChangeEquiv D j).symm.toLinearMap
        (gluing (E := D.pullback i) (F := D.pullback j)
          ((pullbackFunctorCompIsoOfCommSq 𝕜 h).hom.app D) z) := by
  have hi : baseChange D i ∘ₗ (baseChangeEquiv D i).symm.toLinearMap = .id := by
    rw [← coe_baseChangeEquiv, LinearEquiv.comp_symm]
  have hj : (baseChangeEquiv D j).symm.toLinearMap ∘ₗ baseChange D j = .id := by
    rw [← coe_baseChangeEquiv, LinearEquiv.symm_comp]
  rw [← BalancedExtension.map_map_of_comp_eq_id hj (BalancedExtension.commSqEquiv _ _ _),
    ← gluing_map_baseChange, BalancedExtension.map_map_of_comp_eq_id hi]

end CommSq

end Gluing

section Pushout

/-- **Gluing sections over a pushout.** Let `D` be a bundle over the pushout `X` of `m : S ⟶ A` and
`g : S ⟶ B`. Sections of its pullbacks to `A` and `B` which agree over `S`, where the two pullbacks
of `D` to `S` are identified by `pullbackFunctorCompIsoOfCommSq`, are the pullbacks of a unique
section of `D`. -/
theorem existsUnique_pullback_eq_of_isPushout {𝕜 : Type v} [NontriviallyNormedField 𝕜]
    {S A B X : TopCat.{u}} {m : S ⟶ A} {g : S ⟶ B} {i : A ⟶ X} {j : B ⟶ X}
    (sq : IsPushout m g i j) {D : FiniteRankAtlas 𝕜 X} (s : (D.pullback i.hom).Section)
    (t : (D.pullback j.hom).Section)
    (h : map (A := (D.pullback i.hom).pullback m.hom) (D := (D.pullback j.hom).pullback g.hom)
        ((pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq).hom.app D) (pullback m.hom s) =
      pullback g.hom t) :
    ∃! u : D.Section, pullback i.hom u = s ∧ pullback j.hom u = t := by
  -- Throughout, the fibre of a pullback `f* D` over `a` is literally the fibre of `D` over `f a`.
  have hst (x : S) : (⟨i (m x), s (m x)⟩ : TotalSpace Unit D.Fiber) = ⟨j (g x), t (g x)⟩ := by
    have hx := ((map_apply _ (pullback m.hom s) x).symm.trans (DFunLike.congr_fun h x)).trans
      (pullback_apply g.hom t x)
    have hv := mk_fiberMap_pullbackFunctorCompIsoOfCommSq_hom_app sq.toCommSq.hom_comp_eq D x
      (pullback m.hom s x)
    exact (congrArg (TotalSpace.mk (F := Unit) (E := D.Fiber) (i (m x)))
      (pullback_apply m.hom s x)).symm.trans <| hv.symm.trans <|
        congrArg (TotalSpace.mk (F := Unit) (E := D.Fiber) (j (g x))) hx
  obtain ⟨r, hs, ht⟩ : ∃ r : ∀ x, D.Fiber x, (∀ a, r (i a) = s a) ∧ ∀ b, r (j b) = t b :=
    TauCeti.Types.exists_forall_eq_of_isPushout ((forget TopCat).map_isPushout sq) (T := D.Fiber)
      (fun a ↦ s a) (fun b ↦ t b) fun x ↦ (TotalSpace.mk.inj (hst x)).2
  have hr : Continuous fun x ↦ (⟨x, r x⟩ : TotalSpace Unit D.Fiber) := by
    refine (TopCat.isQuotientMap_sumElim_of_isPushout sq).continuous_iff.2
      (continuous_sum_dom.2 ⟨?_, ?_⟩)
    · refine ((D.continuous_mk_pullback_iff i.hom continuous_id _).1 s.continuous).congr fun a ↦ ?_
      exact congrArg (TotalSpace.mk (F := Unit) (E := D.Fiber) (i a)) (hs a).symm
    · refine ((D.continuous_mk_pullback_iff j.hom continuous_id _).1 t.continuous).congr fun b ↦ ?_
      exact congrArg (TotalSpace.mk (F := Unit) (E := D.Fiber) (j b)) (ht b).symm
  refine ⟨⟨r, hr⟩, ⟨ext fun a ↦ (pullback_apply ..).trans (hs a),
    ext fun b ↦ (pullback_apply ..).trans (ht b)⟩, fun u hu ↦ ext fun x ↦ ?_⟩
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ : x ∈ Set.range i ∪ Set.range j :=
    TopCat.range_union_range_of_isPushout sq ▸ Set.mem_univ x
  · exact (pullback_apply i.hom u a).symm.trans <| (DFunLike.congr_fun hu.1 a).trans (hs a).symm
  · exact (pullback_apply j.hom u b).symm.trans <| (DFunLike.congr_fun hu.2 b).trans (ht b).symm

variable {𝕜 : Type v} [RCLike 𝕜] {S A B X : TopCat.{u}} {m : S ⟶ A} {g : S ⟶ B} {i : A ⟶ X}
  {j : B ⟶ X} [CompactSpace B] [NormalSpace B] {D : FiniteRankAtlas 𝕜 X} {E : FiniteRankAtlas 𝕜 A}
  {F : FiniteRankAtlas 𝕜 B} {φ : E.pullback m.hom ⟶ F.pullback g.hom}

/-- `TauCeti.FiniteRankAtlas.Section.existsUnique_pullback_eq_of_isPushout`, with the matching pairs
of sections read as the elements of a patched module. -/
private theorem bijective_lift_map_pullback (sq : IsPushout m g i j)
    (e₁ : D.pullback i.hom ≅ E) (e₂ : D.pullback j.hom ≅ F)
    (H : pullbackMap m.hom e₁.hom ≫ φ =
      (pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq).hom.app D ≫
        pullbackMap g.hom e₂.hom) :
    Function.Bijective (PatchedModule.lift
      (h := ContinuousMap.toRingHom_compRightAlgHom_comp_eq 𝕜 𝕜 sq.toCommSq.hom_comp_eq)
      ((map e₁.hom).comp (pullback i.hom)) ((map e₂.hom).comp (pullback j.hom))
      (gluing_one_tmul_map_pullback sq.toCommSq.hom_comp_eq H)) := by
  -- `H` is a square of isomorphisms and remains one for the inverses of `e₁` and `e₂`. The pullback
  -- functors send `e₁` and `e₂` to isomorphisms with components `pullbackMap`, by definition.
  have sq₀ : CommSq ((pullbackFunctor 𝕜 m.hom).mapIso e₁).hom
      ((pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq).hom.app D) φ
      ((pullbackFunctor 𝕜 g.hom).mapIso e₂).hom := ⟨H⟩
  have H' : pullbackMap m.hom e₁.inv ≫
      (pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq).hom.app D =
        φ ≫ pullbackMap g.hom e₂.inv :=
    sq₀.horiz_inv.w
  refine (Function.bijective_iff_existsUnique _).2 fun x ↦ ?_
  obtain ⟨u, ⟨hu₁, hu₂⟩, hu⟩ := existsUnique_pullback_eq_of_isPushout sq (D := D)
    (map e₁.inv x.fst) (map e₂.inv x.snd) <| (map_pullback_map_eq m.hom H' x.fst).trans <|
      (congrArg (map (pullbackMap g.hom e₂.inv))
        (gluing_one_tmul_eq_iff.1 x.apply_one_tmul_fst)).trans (map_pullback g.hom e₂.inv x.snd)
  refine ⟨u, PatchedModule.ext (by simp [hu₁]) (by simp [hu₂]), fun v hv ↦ hu v ?_⟩
  simp [← hv]

/-- **Sections of a bundle over a pushout.** Let `X` be the pushout of `m : S ⟶ A` and `g : S ⟶ B`,
with `B` compact and normal, and let `D` be a bundle over `X` whose pullbacks to `A` and `B` are
identified with `E` and `F` by `e₁` and `e₂`. If the identifications differ by `φ : m* E ⟶ g* F`
over `S`, then the module of sections of `D` is the patched module of `(Γ(A, E), Γ(B, F), φ)`, by
`s ↦ (e₁ (s ∘ i), e₂ (s ∘ j))`. -/
noncomputable def equivPatchedModule (sq : IsPushout m g i j)
    (e₁ : D.pullback i.hom ≅ E) (e₂ : D.pullback j.hom ≅ F)
    (H : pullbackMap m.hom e₁.hom ≫ φ =
      (pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq).hom.app D ≫
        pullbackMap g.hom e₂.hom) :
    D.Section ≃ₗ[C(X, 𝕜)] PatchedModule
      (ContinuousMap.toRingHom_compRightAlgHom_comp_eq 𝕜 𝕜 sq.toCommSq.hom_comp_eq)
      (gluing φ) :=
  .ofBijective _ (bijective_lift_map_pullback sq e₁ e₂ H)

section EquivPatchedModule

variable (sq : IsPushout m g i j) (e₁ : D.pullback i.hom ≅ E) (e₂ : D.pullback j.hom ≅ F)
  (H : pullbackMap m.hom e₁.hom ≫ φ =
    (pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq).hom.app D ≫
      pullbackMap g.hom e₂.hom)

@[simp]
theorem fst_equivPatchedModule (s : D.Section) :
    (equivPatchedModule sq e₁ e₂ H s).fst = map e₁.hom (pullback i.hom s) := by
  simp [equivPatchedModule]

@[simp]
theorem snd_equivPatchedModule (s : D.Section) :
    (equivPatchedModule sq e₁ e₂ H s).snd = map e₂.hom (pullback j.hom s) := by
  simp [equivPatchedModule]

/-- The section of `D` glued from a matching pair restricts to the first section of the pair. -/
@[simp]
theorem pullback_equivPatchedModule_symm_inl (x : PatchedModule _ (gluing φ)) :
    pullback i.hom ((equivPatchedModule sq e₁ e₂ H).symm x) = map e₁.inv x.fst := by
  obtain ⟨s, rfl⟩ := (equivPatchedModule sq e₁ e₂ H).surjective x
  simp

/-- The section of `D` glued from a matching pair restricts to the second section of the pair. -/
@[simp]
theorem pullback_equivPatchedModule_symm_inr (x : PatchedModule _ (gluing φ)) :
    pullback j.hom ((equivPatchedModule sq e₁ e₂ H).symm x) = map e₂.inv x.snd := by
  obtain ⟨s, rfl⟩ := (equivPatchedModule sq e₁ e₂ H).surjective x
  simp

end EquivPatchedModule

end Pushout

end Section

section Clutched

variable {𝕜 : Type v} [RCLike 𝕜] {S A B X : TopCat.{u}} {m : S ⟶ A} {g : S ⟶ B} {i : A ⟶ X}
  {j : B ⟶ X} [NormalSpace A] [ParacompactSpace A] [CompactSpace B] [RegularSpace B]

/-- **The sections of a clutched bundle are the patched module of its clutching datum.** Let `X` be
the pushout of a closed embedding `m : S ⟶ A` and a map `g : S ⟶ B`, where `A` is normal and
paracompact and `B` is compact and regular. Let `P = (E, F, φ)` be a clutching datum. The module of
sections over `X` of the bundle clutched from `P` is

`M(Γ(A, E), Γ(B, F), φ) = {(s, t) | φ (1 ⊗ s) = 1 ⊗ t}`.

A section goes to the pair of its restrictions to `A` and `B`, read in `E` and `F`. -/
noncomputable def clutchedSectionEquiv (sq : IsPushout m g i j) (hm : IsClosedEmbedding m)
    (P : (pullbackFunctor 𝕜 m.hom) ⊡ (pullbackFunctor 𝕜 g.hom)) :
    ((clutchingEquivalence 𝕜 sq hm).inverse.obj P).Section ≃ₗ[C(X, 𝕜)] PatchedModule
      (ContinuousMap.toRingHom_compRightAlgHom_comp_eq 𝕜 𝕜 sq.toCommSq.hom_comp_eq)
      (Section.gluing P.iso.hom) :=
  Section.equivPatchedModule sq ((clutchingInverseCompPullbackInlIso 𝕜 sq hm).app P)
    ((clutchingInverseCompPullbackInrIso 𝕜 sq hm).app P)
    (pullbackMap_clutchingInverseCompPullbackInlIso_hom_app_comp sq hm P)

variable (sq : IsPushout m g i j) (hm : IsClosedEmbedding m)
  (P : (pullbackFunctor 𝕜 m.hom) ⊡ (pullbackFunctor 𝕜 g.hom))

@[simp]
theorem fst_clutchedSectionEquiv (s : ((clutchingEquivalence 𝕜 sq hm).inverse.obj P).Section) :
    (clutchedSectionEquiv sq hm P s).fst =
      Section.map ((clutchingInverseCompPullbackInlIso 𝕜 sq hm).hom.app P)
        (Section.pullback i.hom s) :=
  Section.fst_equivPatchedModule ..

@[simp]
theorem snd_clutchedSectionEquiv (s : ((clutchingEquivalence 𝕜 sq hm).inverse.obj P).Section) :
    (clutchedSectionEquiv sq hm P s).snd =
      Section.map ((clutchingInverseCompPullbackInrIso 𝕜 sq hm).hom.app P)
        (Section.pullback j.hom s) :=
  Section.snd_equivPatchedModule ..

/-- The section of the clutched bundle glued from a matching pair `(s, t)` restricts to `s`. -/
@[simp]
theorem pullback_clutchedSectionEquiv_symm_inl (x : PatchedModule _ (Section.gluing P.iso.hom)) :
    Section.pullback i.hom ((clutchedSectionEquiv sq hm P).symm x) =
      Section.map ((clutchingInverseCompPullbackInlIso 𝕜 sq hm).inv.app P) x.fst :=
  Section.pullback_equivPatchedModule_symm_inl ..

/-- The section of the clutched bundle glued from a matching pair `(s, t)` restricts to `t`. -/
@[simp]
theorem pullback_clutchedSectionEquiv_symm_inr (x : PatchedModule _ (Section.gluing P.iso.hom)) :
    Section.pullback j.hom ((clutchedSectionEquiv sq hm P).symm x) =
      Section.map ((clutchingInverseCompPullbackInrIso 𝕜 sq hm).inv.app P) x.snd :=
  Section.pullback_equivPatchedModule_symm_inr ..

/-- The identification of the sections of a clutched bundle with a patched module is natural in the
clutching datum. -/
theorem clutchedSectionEquiv_map {P Q : (pullbackFunctor 𝕜 m.hom) ⊡ (pullbackFunctor 𝕜 g.hom)}
    (f : P ⟶ Q) (s : ((clutchingEquivalence 𝕜 sq hm).inverse.obj P).Section) :
    clutchedSectionEquiv sq hm Q (Section.map ((clutchingEquivalence 𝕜 sq hm).inverse.map f) s) =
      PatchedModule.map (Section.map f.fst) (Section.map f.snd) (Section.gluing_map f.w)
        (clutchedSectionEquiv sq hm P s) := by
  -- The composite functors in the naturality squares are pullbacks of bundles and projections of
  -- clutching data by definition, so the squares are those of `map_pullback_map_eq`.
  ext1
  · rw [fst_clutchedSectionEquiv, PatchedModule.fst_map, fst_clutchedSectionEquiv]
    exact Section.map_pullback_map_eq _
      ((clutchingInverseCompPullbackInlIso 𝕜 sq hm).hom.naturality f) s
  · rw [snd_clutchedSectionEquiv, PatchedModule.snd_map, snd_clutchedSectionEquiv]
    exact Section.map_pullback_map_eq _
      ((clutchingInverseCompPullbackInrIso 𝕜 sq hm).hom.naturality f) s

end Clutched

section Realization

/-- **Every patching triple over function rings comes from a clutching datum.** Let `m : S → A` and
`g : S → B` be continuous maps to compact normal spaces, let `P₁` and `P₂` be finitely generated
projective modules over `C(A, 𝕜)` and `C(B, 𝕜)`, and let `α` be an isomorphism of their extensions
to `C(S, 𝕜)`. Then there are a clutching datum `(E, F, φ)` and isomorphisms `Γ(A, E) ≃ P₁` and
`Γ(B, F) ≃ P₂` that carry the gluing map of `φ` to `α`. -/
theorem exists_linearEquiv_section_gluing_eq {𝕜 : Type v} [RCLike 𝕜] {S A B : Type u}
    [TopologicalSpace S] [TopologicalSpace A] [CompactSpace A] [NormalSpace A] [TopologicalSpace B]
    [CompactSpace B] [NormalSpace B] {m : C(S, A)} {g : C(S, B)} {P₁ P₂ : Type (max u v)}
    [AddCommGroup P₁] [Module C(A, 𝕜) P₁] [Module.Finite C(A, 𝕜) P₁]
    [Module.Projective C(A, 𝕜) P₁] [AddCommGroup P₂] [Module C(B, 𝕜) P₂]
    [Module.Finite C(B, 𝕜) P₂] [Module.Projective C(B, 𝕜) P₂]
    (α : BalancedExtension (ContinuousMap.compRightAlgHom 𝕜 𝕜 m : C(A, 𝕜) →+* C(S, 𝕜)) P₁
        ≃ₗ[C(S, 𝕜)]
      BalancedExtension (ContinuousMap.compRightAlgHom 𝕜 𝕜 g : C(B, 𝕜) →+* C(S, 𝕜)) P₂) :
    ∃ (P : (pullbackFunctor 𝕜 m) ⊡ (pullbackFunctor 𝕜 g)) (e₁ : P.fst.Section ≃ₗ[C(A, 𝕜)] P₁)
      (e₂ : P.snd.Section ≃ₗ[C(B, 𝕜)] P₂), ∀ z, α (BalancedExtension.map _ e₁.toLinearMap z) =
        BalancedExtension.map _ e₂.toLinearMap (Section.gluing P.iso.hom z) := by
  obtain ⟨E, ⟨ε₁⟩⟩ := essImage_sectionFunctor.ge (ModuleCat.of C(A, 𝕜) P₁)
    (finiteProjectiveModules_iff.2 ⟨inferInstanceAs (Module.Finite _ P₁),
      inferInstanceAs (Module.Projective _ P₁)⟩)
  obtain ⟨F, ⟨ε₂⟩⟩ := essImage_sectionFunctor.ge (ModuleCat.of C(B, 𝕜) P₂)
    (finiteProjectiveModules_iff.2 ⟨inferInstanceAs (Module.Finite _ P₂),
      inferInstanceAs (Module.Projective _ P₂)⟩)
  -- The values of the section functor at `E` and `F` are their modules of sections by definition.
  let e₁ : E.Section ≃ₗ[C(A, 𝕜)] P₁ := ε₁.toLinearEquiv
  let e₂ : F.Section ≃ₗ[C(B, 𝕜)] P₂ := ε₂.toLinearEquiv
  obtain ⟨φ, hφ⟩ := exists_iso_section_map_eq <| (Section.baseChangeEquiv E m).symm.trans <|
    (BalancedExtension.congr _ e₁).trans <| α.trans <|
      (BalancedExtension.congr _ e₂).symm.trans (Section.baseChangeEquiv F g)
  have key (z : BalancedExtension _ E.Section) : α (BalancedExtension.map _ e₁.toLinearMap z) =
      BalancedExtension.map _ e₂.toLinearMap (Section.gluing φ.hom z) := by
    rw [← BalancedExtension.coe_congr, ← BalancedExtension.coe_congr, Section.gluing_apply, hφ,
      ← Section.baseChangeEquiv_apply]
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  exact ⟨⟨E, F, φ⟩, e₁, e₂, key⟩

/-- **Patched projective modules are sections of clutched bundles.** Let `X` be the pushout of a
closed embedding `m : S ⟶ A` and a map `g : S ⟶ B`, where `A` is compact and normal and `B` is
compact and regular. For finitely generated projective modules `P₁` over `C(A, 𝕜)` and `P₂` over
`C(B, 𝕜)` and an isomorphism `α` of their extensions to `C(S, 𝕜)`, the patched module `M(P₁, P₂, α)`
is isomorphic to the module of sections of a clutched bundle over `X`. -/
theorem exists_clutchedSection_linearEquiv_patchedModule {𝕜 : Type v} [RCLike 𝕜]
    {S A B X : TopCat.{u}} {m : S ⟶ A} {g : S ⟶ B} {i : A ⟶ X} {j : B ⟶ X} [CompactSpace A]
    [NormalSpace A] [CompactSpace B] [RegularSpace B] (sq : IsPushout m g i j)
    (hm : IsClosedEmbedding m) {P₁ P₂ : Type (max u v)} [AddCommGroup P₁] [Module C(A, 𝕜) P₁]
    [Module.Finite C(A, 𝕜) P₁] [Module.Projective C(A, 𝕜) P₁] [AddCommGroup P₂]
    [Module C(B, 𝕜) P₂] [Module.Finite C(B, 𝕜) P₂] [Module.Projective C(B, 𝕜) P₂]
    (α : BalancedExtension (ContinuousMap.compRightAlgHom 𝕜 𝕜 m.hom : C(A, 𝕜) →+* C(S, 𝕜)) P₁
        ≃ₗ[C(S, 𝕜)]
      BalancedExtension (ContinuousMap.compRightAlgHom 𝕜 𝕜 g.hom : C(B, 𝕜) →+* C(S, 𝕜)) P₂) :
    ∃ P : (pullbackFunctor 𝕜 m.hom) ⊡ (pullbackFunctor 𝕜 g.hom),
      Nonempty (((clutchingEquivalence 𝕜 sq hm).inverse.obj P).Section ≃ₗ[C(X, 𝕜)]
        PatchedModule (ContinuousMap.toRingHom_compRightAlgHom_comp_eq 𝕜 𝕜
          sq.toCommSq.hom_comp_eq) α.toLinearMap) := by
  obtain ⟨P, e₁, e₂, he⟩ := exists_linearEquiv_section_gluing_eq α
  exact ⟨P, ⟨(clutchedSectionEquiv sq hm P).trans (PatchedModule.congr e₁ e₂ he)⟩⟩

end Realization

end TauCeti.FiniteRankAtlas
