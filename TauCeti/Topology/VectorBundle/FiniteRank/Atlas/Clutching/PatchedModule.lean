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

If `D` is a bundle over `X` whose pullbacks to `A` and `B` are `E` and `F`, compatibly with `φ`,
then a section of `D` is the same as a matching pair of sections of `E` and `F`. This gives the
isomorphism of `C(X, 𝕜)`-modules `TauCeti.FiniteRankAtlas.Section.equivPatchedModule`. In particular
the module of sections of the bundle clutched from `(E, F, φ)` is the patched module of
`(Γ(A, E), Γ(B, F), φ)`, naturally in the clutching datum
(`TauCeti.FiniteRankAtlas.clutchedSectionEquiv`,
`TauCeti.FiniteRankAtlas.clutchedSectionEquiv_map`).

Conversely, when `A` and `B` are compact, every pair of finitely generated projective modules over
`C(A, 𝕜)` and `C(B, 𝕜)` with an isomorphism `α` of their extensions to `C(S, 𝕜)` comes from a
clutching datum (`TauCeti.FiniteRankAtlas.exists_linearEquiv_section_gluing_eq`). So its patched
module is the module of sections of a clutched bundle
(`TauCeti.FiniteRankAtlas.exists_clutchedSection_linearEquiv_patchedModule`).

## Main definitions

* `TauCeti.FiniteRankAtlas.Section.gluing`: the gluing map on sections of a bundle map.
* `TauCeti.FiniteRankAtlas.Section.equivPatchedModule`: the sections of a bundle over a pushout are
  the patched module of the sections of its pullbacks.
* `TauCeti.FiniteRankAtlas.clutchedSectionEquiv`: the sections of a clutched bundle are the patched
  module of its clutching datum.

## Main results

* `TauCeti.FiniteRankAtlas.Section.gluing_one_tmul_eq_iff`: the patching condition on a pair of
  sections.
* `TauCeti.FiniteRankAtlas.Section.gluing_map`: the gluing map is natural.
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

open CategoryTheory CategoryTheory.Limits Topology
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
  rw [gluing_apply, LinearEquiv.symm_apply_eq, baseChangeEquiv_apply, baseChange_map,
    baseChange_map, baseChange_gluing, ← LinearMap.comp_apply, ← map_comp, h, map_comp,
    LinearMap.comp_apply]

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

/-- Sections of a bundle `E` over `Y` are the bundle maps to `E` from the pullback along `f : Y → X`
of the trivial line bundle over `X`, through the image of the pullback of its constant section. -/
private theorem existsUnique_map_pullback_trivialConstSectionBasis {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜] [TopologicalSpace X] [TopologicalSpace Y] (f : C(Y, X))
    {E : FiniteRankAtlas 𝕜 Y} (s : E.Section) :
    ∃! α : (trivial 𝕜 X (.const X 1)).pullback f ⟶ E,
      map α (pullback f (trivialConstSectionBasis 𝕜 X 1 0)) = s := by
  -- The pullback of the trivial bundle is literally the trivial bundle (`pullback_trivial`).
  let e : ((trivial 𝕜 X (.const X 1)).pullback f ⟶ E) ≃+ (Fin 1 → E.Section) :=
    trivialConstHomEquivSection 1 E
  have hb : trivialConstSectionBasis 𝕜 Y 1 0 = pullback f (trivialConstSectionBasis 𝕜 X 1 0) :=
    ext fun y ↦ (trivialConstSectionBasis_apply 0 y).trans <|
      (trivialConstSectionBasis_apply 0 (f y)).symm.trans (pullback_apply f _ y).symm
  have he (α : (trivial 𝕜 X (.const X 1)).pullback f ⟶ E) :
      e α 0 = map α (pullback f (trivialConstSectionBasis 𝕜 X 1 0)) :=
    (trivialConstHomEquivSection_apply α 0).trans (congrArg (map α) hb)
  refine ⟨e.symm fun _ ↦ s, (he _).symm.trans (congr_fun (e.apply_symm_apply _) 0),
    fun α hα ↦ e.injective <| funext fun k ↦ ?_⟩
  rw [Subsingleton.elim k 0, he, hα, e.apply_symm_apply]

/-- Two maps `α` and `β` out of the pullbacks of the trivial line bundle to the two sides of a
commutative square agree over `S` as soon as the images of its constant section do. -/
private theorem pullbackMap_comp_hom_app_eq_of_map_eq {𝕜 S A B X : Type*}
    [NontriviallyNormedField 𝕜] [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] {m : C(S, A)} {g : C(S, B)} {i : C(A, X)} {j : C(B, X)}
    (h : i.comp m = j.comp g) {D : FiniteRankAtlas 𝕜 X}
    {α : (trivial 𝕜 X (.const X 1)).pullback i ⟶ D.pullback i}
    {β : (trivial 𝕜 X (.const X 1)).pullback j ⟶ D.pullback j}
    (hαβ : map (A := (D.pullback i).pullback m) (D := (D.pullback j).pullback g)
        ((pullbackFunctorCompIsoOfCommSq 𝕜 h).hom.app D)
        (pullback m (map α (pullback i (trivialConstSectionBasis 𝕜 X 1 0)))) =
      pullback g (map β (pullback j (trivialConstSectionBasis 𝕜 X 1 0)))) :
    pullbackMap m α ≫ (pullbackFunctorCompIsoOfCommSq 𝕜 h).hom.app D =
      (pullbackFunctorCompIsoOfCommSq 𝕜 h).hom.app (trivial 𝕜 X (.const X 1)) ≫
        pullbackMap g β := by
  have hc (b : (trivial 𝕜 X (.const X 1)).Section) :
      pullback (i.comp m) b = pullback m (pullback i b) :=
    ext fun y ↦ (pullback_apply _ _ y).trans
      ((pullback_apply m _ y).trans (pullback_apply i b (m y))).symm
  refine (existsUnique_map_pullback_trivialConstSectionBasis (i.comp m) _).unique
    (Eq.trans ?_ hαβ) ?_
  · refine (LinearMap.congr_fun (map_comp _ _) _).trans (congrArg (map _) ?_)
    exact (congrArg (map _) (hc _)).trans (map_pullback m α _)
  · refine (LinearMap.congr_fun (map_comp _ _) _).trans ((congrArg (map (pullbackMap g β)) ?_).trans
      (map_pullback g β _))
    exact (congrArg (map _) (hc _)).trans (map_pullbackFunctorCompIsoOfCommSq_hom_app h _)

variable {𝕜 : Type v} [RCLike 𝕜] {S A B X : TopCat.{u}} {m : S ⟶ A} {g : S ⟶ B} {i : A ⟶ X}
  {j : B ⟶ X} [CompactSpace B] [NormalSpace B] {D : FiniteRankAtlas 𝕜 X} {E : FiniteRankAtlas 𝕜 A}
  {F : FiniteRankAtlas 𝕜 B} {φ : E.pullback m.hom ⟶ F.pullback g.hom}

/-- A section of a bundle over a pushout is the same as a pair of sections of its pullbacks which
agree over the attaching space. -/
private theorem bijective_lift_map_pullback (sq : IsPushout m g i j)
    (e₁ : D.pullback i.hom ≅ E) (e₂ : D.pullback j.hom ≅ F)
    (H : pullbackMap m.hom e₁.hom ≫ φ =
      (pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq).hom.app D ≫
        pullbackMap g.hom e₂.hom) :
    Function.Bijective (PatchedModule.lift
      (h := ContinuousMap.toRingHom_compRightAlgHom_comp_eq 𝕜 𝕜 sq.toCommSq.hom_comp_eq)
      ((map e₁.hom).comp (pullback i.hom)) ((map e₂.hom).comp (pullback j.hom))
      (gluing_one_tmul_map_pullback sq.toCommSq.hom_comp_eq H)) := by
  constructor
  · intro s t hst
    have h₁ : pullback i.hom s = pullback i.hom t := by
      simpa using congrArg (fun x ↦ map e₁.inv x.fst) hst
    have h₂ : pullback j.hom s = pullback j.hom t := by
      simpa using congrArg (fun x ↦ map e₂.inv x.snd) hst
    refine ext fun x ↦ ?_
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ : x ∈ Set.range i ∪ Set.range j :=
      TopCat.range_union_range_of_isPushout sq ▸ Set.mem_univ x
    · exact (pullback_apply i.hom s a).symm.trans (congr($h₁ a).trans (pullback_apply i.hom t a))
    · exact (pullback_apply j.hom s b).symm.trans (congr($h₂ b).trans (pullback_apply j.hom t b))
  · intro x
    -- View the two sections as maps out of the trivial line bundle, and glue those maps.
    obtain ⟨α, hα, -⟩ :=
      existsUnique_map_pullback_trivialConstSectionBasis i.hom (map e₁.inv x.fst)
    obtain ⟨β, hβ, -⟩ :=
      existsUnique_map_pullback_trivialConstSectionBasis j.hom (map e₂.inv x.snd)
    -- The two sections, transported to the pullbacks of `D`, agree over `S`.
    have hq : map φ (pullback m.hom (map e₁.hom (map e₁.inv x.fst))) = pullback g.hom x.snd := by
      rw [map_hom_map_inv]
      exact gluing_one_tmul_eq_iff.1 x.apply_one_tmul_fst
    have hx := (map_inv_map_hom ((pullbackFunctor 𝕜 g.hom).mapIso e₂) _).symm.trans <|
      (congrArg (map (pullbackMap g.hom e₂.inv))
        ((map_pullback_map_eq m.hom H _).symm.trans hq)).trans (map_pullback g.hom e₂.inv x.snd)
    have hαβ := pullbackMap_comp_hom_app_eq_of_map_eq sq.toCommSq.hom_comp_eq (α := α) (β := β)
      (by rw [hα, hβ]; exact hx)
    obtain ⟨u, hu₁, hu₂⟩ := exists_hom_pullbackMap_eq_of_isPushout sq α β hαβ
    refine ⟨map u (trivialConstSectionBasis 𝕜 X 1 0), PatchedModule.ext ?_ ?_⟩
    · rw [PatchedModule.fst_lift, LinearMap.comp_apply, ← map_pullback, hu₁, hα, map_hom_map_inv]
    · rw [PatchedModule.snd_lift, LinearMap.comp_apply, ← map_pullback, hu₂, hβ, map_hom_map_inv]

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
  let e₁ : E.Section ≃ₗ[C(A, 𝕜)] P₁ := ε₁.toLinearEquiv
  let e₂ : F.Section ≃ₗ[C(B, 𝕜)] P₂ := ε₂.toLinearEquiv
  obtain ⟨φ, hφ⟩ := exists_iso_section_map_eq <| (Section.baseChangeEquiv E m).symm.trans <|
    (BalancedExtension.congr _ e₁).trans <| α.trans <|
      (BalancedExtension.congr _ e₂.symm).trans (Section.baseChangeEquiv F g)
  have key (z : BalancedExtension _ E.Section) : α (BalancedExtension.map _ e₁.toLinearMap z) =
      BalancedExtension.map _ e₂.toLinearMap (Section.gluing φ.hom z) := by
    rw [← BalancedExtension.coe_congr, ← BalancedExtension.coe_congr, Section.gluing_apply, hφ,
      ← Section.baseChangeEquiv_apply]
    simp [← BalancedExtension.congr_symm, -Section.baseChangeEquiv_apply]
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
