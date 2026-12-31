/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
public import TauCeti.RepresentationTheory.Smooth.Invariants.Prod.Basic

/-!
# Invariants of a subgroup of one factor of a product, with the action of a quotient

Let `G` and `J` be topological groups, `K` a subgroup of `G`, and `q : K → Γ` an open quotient map
of topological groups with kernel `N`, for instance the projection `K → K ⧸ N` for a normal subgroup
`N` of `K`. For a smooth representation `V` of `G × J` over a commutative ring `A`, the vectors of
`V` fixed by `N × 1` form a smooth representation of `Γ × J`, on which `(q k, j)` acts as `(k, j)`.
This is `TauCeti.SmoothRep.prodQuotientInvariantsFunctor`. It refines the representation `V^N` of
`J` alone (`TauCeti.SmoothRep.prodInvariantsFunctor`) by the action of `Γ = K ⧸ N`.

The invariants can be taken in two steps: for a subgroup `S` of `Γ`, the `S`-invariants of this
representation are the invariants of `V` under the preimage of `S` in `K`
(`TauCeti.SmoothRep.prodQuotientInvariantsFunctorCompIso`). For the trivial subgroup and for `S = Γ`
these are `V^N` and `V^K`. So a statement on `V^N` and `V^K`, and on their derived functors, can be
deduced from the case of the group `K ⧸ N` and its trivial subgroup.

If `K` is open in `G`, then `V ↦ V^N`, as a functor to smooth representations of `Γ × J`, is right
adjoint to the inflation from `Γ × J` to `K × J` followed by the compact induction to `G × J`
(`TauCeti.SmoothRep.resCIndProdQuotientInvariantsAdjunction`).

## Main definitions

* `TauCeti.SmoothRep.prodQuotientInvariantsFunctor`: the functor `V ↦ V^{ker q}` from smooth
  representations of `G × J` to smooth representations of `Γ × J`.
* `TauCeti.SmoothRep.prodQuotientInvariantsInclusion`: the inclusion of the vectors fixed by
  `ker q × 1` into `V`, as representations of `J`.
* `TauCeti.SmoothRep.prodQuotientInvariantsLift`: the morphism to the representation of `Γ × J` on
  these vectors given by an equivariant linear map to `V`.
* `TauCeti.SmoothRep.resCIndProdQuotientInvariantsAdjunction`: for `K` open, inflation followed by
  compact induction is left adjoint to `prodQuotientInvariantsFunctor`.
* `TauCeti.SmoothRep.prodQuotientInvariantsFunctorCompIso`: invariants in two steps.
-/

public section

open CategoryTheory CategoryTheory.Limits Representation

namespace TauCeti.SmoothRep

universe w u v v' v''

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  {K : Subgroup G} {Γ : Type v''} [Group Γ] [TopologicalSpace Γ] {q : K →ₜ* Γ}
  (hq : IsOpenQuotientMap q) (J : Type v') [Group J] [TopologicalSpace J]

/-- **Invariants of a subgroup of the first factor, with the action of a quotient.** For a subgroup
`K` of `G` and an open quotient map `q : K → Γ`, this functor sends a smooth representation `V` of
`G × J` to the smooth representation of `Γ × J` on the vectors fixed by `ker q × 1`. -/
-- In this file, but not outside it, the definition unfolds: a vector of the value at `V` is an
-- invariant vector of `V`. The proofs below that use this say so.
noncomputable def prodQuotientInvariantsFunctor :
    SmoothRep.{w} A (G × J) ⥤ SmoothRep.{w} A (Γ × J) :=
  resFunctor A ⟨(K.prod (⊤ : Subgroup J)).subtype, continuous_subtypeVal⟩ ⋙
    kerInvariantsFunctor A (K.prodTopMap J q) (K.isOpenQuotientMap_prodTopMap J hq)

/-- The functor is the restriction to `K × J` followed by the invariants under the kernel of
`K × J → Γ × J`. -/
theorem prodQuotientInvariantsFunctor_def :
    prodQuotientInvariantsFunctor.{w} A hq J =
      resFunctor A ⟨(K.prod (⊤ : Subgroup J)).subtype, continuous_subtypeVal⟩ ⋙
        kerInvariantsFunctor A (K.prodTopMap J q) (K.isOpenQuotientMap_prodTopMap J hq) :=
  (rfl)

/-- Taking invariants with the action of a quotient is additive. -/
instance additive_prodQuotientInvariantsFunctor :
    (prodQuotientInvariantsFunctor.{w} A hq J).Additive :=
  inferInstanceAs (_ ⋙ _).Additive

/-- Taking invariants with the action of a quotient is `A`-linear. -/
instance linear_prodQuotientInvariantsFunctor :
    (prodQuotientInvariantsFunctor.{w} A hq J).Linear A :=
  inferInstanceAs ((_ ⋙ _).Linear A)

variable {A} in
/-- The element `(q k, j)` of `Γ × J` acts on a vector fixed by `ker q × 1` as `(k, j)`. -/
private theorem coe_prodQuotientInvariantsFunctor_obj_ρ_apply (V : SmoothRep.{w} A (G × J)) (k : K)
    (j : J) (v : ((prodQuotientInvariantsFunctor A hq J).obj V).obj) :
    Subtype.val (p := (· ∈ invariants (((resFunctor A
        ⟨(K.prod (⊤ : Subgroup J)).subtype, continuous_subtypeVal⟩).obj V).obj.ρ.comp
          (K.prodTopMap J q : K.prod (⊤ : Subgroup J) →* Γ × J).ker.subtype)))
      (((prodQuotientInvariantsFunctor A hq J).obj V).obj.ρ (q k, j) v) = V.obj.ρ (k, j) v.val :=
  -- By definition the action is that of `Rep.kerInvariants` for `K × J → Γ × J`.
  let x : K.prod (⊤ : Subgroup J) := ⟨(k, j), ⟨k.property, Subgroup.mem_top j⟩⟩
  (congrArg (fun g ↦ Subtype.val ((Rep.kerInvariants _
    (K.isOpenQuotientMap_prodTopMap J hq).surjective _).ρ g v)) (K.prodTopMap_apply q x).symm).trans
    ((Rep.coe_kerInvariants_ρ_apply _ (K.isOpenQuotientMap_prodTopMap J hq).surjective _ x v).trans
      congr($(resFunctor_obj_obj_ρ_apply
        ⟨(K.prod (⊤ : Subgroup J)).subtype, continuous_subtypeVal⟩ V x) v.val))

/-- The inclusion of the vectors fixed by `ker q × 1` into `V`, as a natural transformation of
functors to smooth representations of `J`. -/
noncomputable def prodQuotientInvariantsInclusion :
    prodQuotientInvariantsFunctor.{w} A hq J ⋙ resFunctor A (.inr Γ J) ⟶
      resFunctor A (.inr G J) where
  app V := ObjectProperty.homMk <| Rep.ofHom
    ⟨Submodule.subtype (invariants (((resFunctor A
        ⟨(K.prod (⊤ : Subgroup J)).subtype, continuous_subtypeVal⟩).obj V).obj.ρ.comp
          (K.prodTopMap J q : K.prod (⊤ : Subgroup J) →* Γ × J).ker.subtype)), fun j ↦ by
      refine LinearMap.ext fun v ↦ ?_
      have h := coe_prodQuotientInvariantsFunctor_obj_ρ_apply hq J V 1 j v
      rw [map_one] at h
      exact (congr(Subtype.val ($(resFunctor_obj_obj_ρ_apply (.inr Γ J)
        ((prodQuotientInvariantsFunctor A hq J).obj V) j) v))).trans <|
          h.trans congr($(resFunctor_obj_obj_ρ_apply (.inr G J) V j) v.val).symm⟩
  -- Both composites apply the underlying map of the morphism to a vector.
  naturality _ _ f := hom_ext_apply fun v ↦ by
    rw [comp_hom_hom_apply, comp_hom_hom_apply]
    exact (congrArg Subtype.val (resFunctor_map_hom_hom_apply (.inr Γ J)
      ((prodQuotientInvariantsFunctor A hq J).map f) v)).trans <|
        (coe_kerInvariantsFunctor_map_hom_hom_apply A (K.prodTopMap J q)
          (K.isOpenQuotientMap_prodTopMap J hq) ((resFunctor A _).map f) v).trans <|
            (resFunctor_map_hom_hom_apply
              ⟨(K.prod (⊤ : Subgroup J)).subtype, continuous_subtypeVal⟩ f v.val).trans
              (resFunctor_map_hom_hom_apply (.inr G J) f v.val).symm

variable {A J}

/-- The inclusion of the vectors fixed by `ker q × 1` is injective. -/
theorem prodQuotientInvariantsInclusion_app_hom_hom_injective (V : SmoothRep.{w} A (G × J)) :
    Function.Injective ((prodQuotientInvariantsInclusion A hq J).app V).hom.hom :=
  -- The inclusion is `Subtype.val` by definition.
  Subtype.val_injective

instance mono_prodQuotientInvariantsInclusion_app (V : SmoothRep.{w} A (G × J)) :
    Mono ((prodQuotientInvariantsInclusion A hq J).app V) :=
  (mono_iff_injective _).2 (prodQuotientInvariantsInclusion_app_hom_hom_injective hq V)

/-- Morphisms into the vectors of `V` fixed by `ker q × 1` are equal if their values are equal in
`V`. -/
theorem prodQuotientInvariantsFunctor_hom_ext {M : SmoothRep.{w} A (Γ × J)}
    {V : SmoothRep.{w} A (G × J)} {f g : M ⟶ (prodQuotientInvariantsFunctor A hq J).obj V}
    (h : ∀ m, ((prodQuotientInvariantsInclusion A hq J).app V).hom.hom (f.hom.hom m) =
      ((prodQuotientInvariantsInclusion A hq J).app V).hom.hom (g.hom.hom m)) : f = g :=
  hom_ext_apply fun m ↦ prodQuotientInvariantsInclusion_app_hom_hom_injective hq V (h m)

/-- On vectors fixed by `ker q × 1`, the functor applies the underlying map of `f`. -/
@[simp↓]
theorem prodQuotientInvariantsInclusion_app_map_apply {V W : SmoothRep.{w} A (G × J)} (f : V ⟶ W)
    (v : ((prodQuotientInvariantsFunctor A hq J).obj V).obj) :
    ((prodQuotientInvariantsInclusion A hq J).app W).hom.hom
        (((prodQuotientInvariantsFunctor A hq J).map f).hom.hom v) =
      f.hom.hom (((prodQuotientInvariantsInclusion A hq J).app V).hom.hom v) := by
  let w : (((prodQuotientInvariantsFunctor A hq J ⋙ resFunctor A (.inr Γ J)).obj V)).obj := v
  have h := congr(($((prodQuotientInvariantsInclusion A hq J).naturality f)).hom.hom w)
  rw [comp_hom_hom_apply, comp_hom_hom_apply] at h
  exact (congrArg _ (resFunctor_map_hom_hom_apply (.inr Γ J)
    ((prodQuotientInvariantsFunctor A hq J).map f) v)).symm.trans
      (h.trans (resFunctor_map_hom_hom_apply (.inr G J) f _))

/-- The element `(q k, j)` of `Γ × J` acts on the vectors fixed by `ker q × 1` as `(k, j)` acts on
`V`. -/
@[simp↓]
theorem prodQuotientInvariantsInclusion_app_ρ_apply (V : SmoothRep.{w} A (G × J)) (k : K) (j : J)
    (v : ((prodQuotientInvariantsFunctor A hq J).obj V).obj) :
    ((prodQuotientInvariantsInclusion A hq J).app V).hom.hom
        (((prodQuotientInvariantsFunctor A hq J).obj V).obj.ρ (q k, j) v) =
      V.obj.ρ (k, j) (((prodQuotientInvariantsInclusion A hq J).app V).hom.hom v) :=
  -- The inclusion is `Subtype.val` by definition.
  coe_prodQuotientInvariantsFunctor_obj_ρ_apply hq J V k j v

/-- The image in `V` of the vectors fixed by `ker q × 1` consists of all such vectors. -/
theorem mem_range_prodQuotientInvariantsInclusion_app_iff (V : SmoothRep.{w} A (G × J))
    (v : V.obj) :
    v ∈ Set.range ((prodQuotientInvariantsInclusion A hq J).app V).hom.hom ↔
      ∀ k : K, q k = 1 → V.obj.ρ (k, 1) v = v := by
  -- By definition a vector fixed by `ker q × 1` is an invariant vector of `V`, which the inclusion
  -- preserves.
  refine ⟨?_, fun h ↦ ⟨⟨v, (mem_invariants _ _).2 fun x ↦ ?_⟩, rfl⟩⟩
  · rintro ⟨w, rfl⟩ k hk
    have h : ((prodQuotientInvariantsFunctor A hq J).obj V).obj.ρ (q k, 1) = 1 := by
      rw [hk, ← Prod.one_eq_mk, map_one]
    exact (prodQuotientInvariantsInclusion_app_ρ_apply hq V k 1 w).symm.trans
      (congrArg _ (congr($h _).trans (one_apply_eq_self _)))
  · have hx := MonoidHom.mem_ker.1 x.property
    refine congr($(resFunctor_obj_obj_ρ_apply _ V x.val) v).trans <| Eq.trans ?_
      (h ⟨x.val.val.1, x.val.property.1⟩ (by simpa using congrArg Prod.fst hx))
    have hx' : x.val.val = (x.val.val.1, 1) := Prod.ext rfl (by simpa using congrArg Prod.snd hx)
    exact congr(V.obj.ρ $hx' v)

/-- **The universal property of the invariants with the action of a quotient.** A linear map `f`
from a smooth representation `M` of `Γ × J` to `V` that is equivariant for `K × J` has values fixed
by `ker q × 1`, and defines a morphism to the representation of `Γ × J` on these vectors. It is
unique by `TauCeti.SmoothRep.prodQuotientInvariantsFunctor_hom_ext`. -/
noncomputable def prodQuotientInvariantsLift {M : SmoothRep.{w} A (Γ × J)}
    {V : SmoothRep.{w} A (G × J)} (f : M.obj →ₗ[A] V.obj)
    (hf : ∀ (k : K) (j : J) (m : M.obj), f (M.obj.ρ (q k, j) m) = V.obj.ρ (k, j) (f m)) :
    M ⟶ (prodQuotientInvariantsFunctor A hq J).obj V :=
  (resKerInvariantsAdjunction A _ (K.isOpenQuotientMap_prodTopMap J hq)).homEquiv M _ <|
    ObjectProperty.homMk <| Rep.ofHom ⟨f, fun x ↦ LinearMap.ext fun m ↦
      (congrArg f (congr($(resFunctor_obj_obj_ρ_apply (K.prodTopMap J q) M x) m).trans
        congr(M.obj.ρ $(K.prodTopMap_apply q x) m))).trans <|
          (hf ⟨x.val.1, x.property.1⟩ x.val.2 m).trans
            congr($(resFunctor_obj_obj_ρ_apply
              ⟨(K.prod (⊤ : Subgroup J)).subtype, continuous_subtypeVal⟩ V x) (f m)).symm⟩

/-- The morphism attached to `f` has the same values as `f`. -/
@[simp↓]
theorem prodQuotientInvariantsInclusion_app_prodQuotientInvariantsLift_apply
    {M : SmoothRep.{w} A (Γ × J)} {V : SmoothRep.{w} A (G × J)} (f : M.obj →ₗ[A] V.obj)
    (hf : ∀ (k : K) (j : J) (m : M.obj), f (M.obj.ρ (q k, j) m) = V.obj.ρ (k, j) (f m))
    (m : M.obj) :
    ((prodQuotientInvariantsInclusion A hq J).app V).hom.hom
        ((prodQuotientInvariantsLift hq f hf).hom.hom m) = f m :=
  -- By definition the inclusion is `Subtype.val`.
  coe_resKerInvariantsAdjunction_homEquiv_apply_hom_hom_apply A (K.prodTopMap J q)
    (K.isOpenQuotientMap_prodTopMap J hq) _ m

section Adjunction

variable [SeparatelyContinuousMul G] [SeparatelyContinuousMul J]

/-- For `K` open in `G`, the inflation from `Γ × J` to `K × J` followed by the compact induction to
`G × J` is left adjoint to the invariants under `ker q × 1` with the action of `Γ × J`. -/
noncomputable def resCIndProdQuotientInvariantsAdjunction
    (hK : IsOpen (K : Set G)) :
    resFunctor.{max v v' w} A (K.prodTopMap J q) ⋙ cIndFunctor.{u, max v v', w} A (K.prod ⊤) ⊣
      prodQuotientInvariantsFunctor A hq J :=
  -- By definition `prodQuotientInvariantsFunctor` is the composite of the two right adjoints.
  (resKerInvariantsAdjunction A (K.prodTopMap J q) (K.isOpenQuotientMap_prodTopMap J hq)).comp
    (cIndResAdjunction (hK.prod isOpen_univ))

/-- Under the adjunction, a morphism `f` out of the compact induction of `M` corresponds to its
composite with the identity-coset embedding of `M`. -/
@[simp↓]
theorem prodQuotientInvariantsInclusion_app_resCIndProdQuotientInvariantsAdjunction_homEquiv_apply
    (hK : IsOpen (K : Set G))
    {M : SmoothRep.{max v v' w} A (Γ × J)} {V : SmoothRep.{max v v' w} A (G × J)}
    (f : (cIndFunctor.{u, max v v', w} A (K.prod (⊤ : Subgroup J))).obj
      ((resFunctor A (K.prodTopMap J q)).obj M) ⟶ V) (m : M.obj) :
    ((prodQuotientInvariantsInclusion A hq J).app V).hom.hom
        (((resCIndProdQuotientInvariantsAdjunction hq hK).homEquiv M V f).hom.hom m) =
      f.hom.hom ((cIndUnit (hK.prod isOpen_univ) ((resFunctor A (K.prodTopMap J q)).obj M)).hom.hom m) := by
  have h : (resCIndProdQuotientInvariantsAdjunction hq hK).homEquiv M V f =
      (resKerInvariantsAdjunction A (K.prodTopMap J q)
        (K.isOpenQuotientMap_prodTopMap J hq)).homEquiv M _
          ((cIndResAdjunction (hK.prod isOpen_univ)).homEquiv _ V f) :=
    DFunLike.congr_fun (congrFun (congrFun (Adjunction.comp_homEquiv
      (resKerInvariantsAdjunction A (K.prodTopMap J q) (K.isOpenQuotientMap_prodTopMap J hq))
      (cIndResAdjunction.{u, max v v', w} (hK.prod isOpen_univ))) M) V) f
  -- By definition the inclusion is `Subtype.val`.
  exact (congrArg (fun g ↦ ((prodQuotientInvariantsInclusion A hq J).app V).hom.hom (g.hom.hom m))
    h).trans <|
      (coe_resKerInvariantsAdjunction_homEquiv_apply_hom_hom_apply A (K.prodTopMap J q)
        (K.isOpenQuotientMap_prodTopMap J hq) _ m).trans <|
          congr(($(cIndResAdjunction_homEquiv_apply (hK.prod isOpen_univ) f)).hom.hom m).trans <|
            (comp_hom_hom_apply _ _ _).trans (resFunctor_map_hom_hom_apply _ f _)

end Adjunction

section Comp

variable (S : Subgroup Γ) {M : Subgroup G} (hM : ∀ g, g ∈ M ↔ ∃ h : g ∈ K, q ⟨g, h⟩ ∈ S)

/-- The map from the `S`-invariants of the vectors fixed by `ker q × 1` to the invariants under the
preimage `M` of `S` in `K`. -/
private noncomputable def prodQuotientInvariantsCompMap (V : SmoothRep.{w} A (G × J)) :
    (prodInvariantsFunctor A S J).obj ((prodQuotientInvariantsFunctor A hq J).obj V) ⟶
      (prodInvariantsFunctor A M J).obj V :=
  prodInvariantsLift ((prodInvariantsInclusion A S J).app _ ≫
    (prodQuotientInvariantsInclusion A hq J).app V) fun m hm w ↦ by
      obtain ⟨hmK, hmS⟩ := (hM m).1 hm
      rw [comp_hom_hom_apply]
      exact (prodQuotientInvariantsInclusion_app_ρ_apply hq V ⟨m, hmK⟩ 1 _).symm.trans
        (congrArg _ (ρ_prodInvariantsInclusion_app_apply _ hmS w))

/-- The map `prodQuotientInvariantsCompMap` does not change vectors of `V`. -/
private theorem prodInvariantsInclusion_app_prodQuotientInvariantsCompMap_apply
    (V : SmoothRep.{w} A (G × J))
    (w : ((prodInvariantsFunctor A S J).obj
      ((prodQuotientInvariantsFunctor A hq J).obj V)).obj) :
    ((prodInvariantsInclusion A M J).app V).hom.hom
        ((prodQuotientInvariantsCompMap hq S hM V).hom.hom w) =
      ((prodQuotientInvariantsInclusion A hq J).app V).hom.hom
        (((prodInvariantsInclusion A S J).app _).hom.hom w) :=
  (prodInvariantsInclusion_app_prodInvariantsLift_apply _ _ w).trans (comp_hom_hom_apply _ _ w)

private theorem isIso_prodQuotientInvariantsCompMap (V : SmoothRep.{w} A (G × J)) :
    IsIso (prodQuotientInvariantsCompMap hq S hM V) := by
  have key := prodInvariantsInclusion_app_prodQuotientInvariantsCompMap_apply hq S hM V
  refine (isIso_iff_of_reflects_iso _ (ι A J)).1 <| (ConcreteCategory.isIso_iff_bijective _).2
    ⟨fun w w' h ↦ ?_, fun x ↦ ?_⟩
  · refine prodInvariantsInclusion_app_hom_hom_injective _
      (prodQuotientInvariantsInclusion_app_hom_hom_injective hq V ?_)
    exact (key w).symm.trans ((congrArg _ h).trans (key w'))
  · -- The vector `v` of `V` is fixed by the preimage `M` of `S`, which contains the kernel of `q`.
    have hv {k : K} (hk : q k ∈ S) := ρ_prodInvariantsInclusion_app_apply V ((hM k).2 ⟨_, hk⟩) x
    obtain ⟨y, hy⟩ := (mem_range_prodQuotientInvariantsInclusion_app_iff hq V _).2
      fun k hk ↦ hv (hk ▸ S.one_mem)
    obtain ⟨w, rfl⟩ := (mem_range_prodInvariantsInclusion_app_iff
        ((prodQuotientInvariantsFunctor A hq J).obj V) y).2 fun s hs ↦ by
      obtain ⟨k, rfl⟩ := hq.surjective s
      refine prodQuotientInvariantsInclusion_app_hom_hom_injective hq V ?_
      exact (prodQuotientInvariantsInclusion_app_ρ_apply hq V k 1 y).trans
        ((congrArg _ hy).trans ((hv hs).trans hy.symm))
    exact ⟨w, prodInvariantsInclusion_app_hom_hom_injective V ((key w).trans hy)⟩

/-- **Invariants in two steps.** Let `q : K → Γ` be an open quotient map and `M` the preimage in `K`
of a subgroup `S` of `Γ`. Then the invariants of `V` under `M` are the invariants under `S` of the
representation of `Γ × J` on the vectors fixed by `ker q × 1`. -/
noncomputable def prodQuotientInvariantsFunctorCompIso :
    prodQuotientInvariantsFunctor.{w} A hq J ⋙ prodInvariantsFunctor A S J ≅
      prodInvariantsFunctor A M J :=
  have := isIso_prodQuotientInvariantsCompMap.{w} (A := A) (J := J) hq S hM
  NatIso.ofComponents (fun V ↦ asIso (prodQuotientInvariantsCompMap hq S hM V)) fun {V W} f ↦
    have key (V) := prodInvariantsInclusion_app_prodQuotientInvariantsCompMap_apply hq S hM V
    prodInvariantsFunctor_hom_ext fun w ↦ by
      rw [comp_hom_hom_apply, comp_hom_hom_apply]
      -- Both sides are `f v`, for the vector `v` of `V` given by `w`.
      exact (key W _).trans <|
        (congrArg _ (prodInvariantsInclusion_app_map_apply _ w)).trans <|
          (prodQuotientInvariantsInclusion_app_map_apply hq f _).trans <|
            (congrArg f.hom.hom (key V w).symm).trans
              (prodInvariantsInclusion_app_map_apply f _).symm

/-- The isomorphism `prodQuotientInvariantsFunctorCompIso` does not change vectors of `V`. -/
@[simp↓]
theorem prodInvariantsInclusion_app_prodQuotientInvariantsFunctorCompIso_hom_app_apply
    (V : SmoothRep.{w} A (G × J))
    (w : ((prodInvariantsFunctor A S J).obj
      ((prodQuotientInvariantsFunctor A hq J).obj V)).obj) :
    ((prodInvariantsInclusion A M J).app V).hom.hom
        (((prodQuotientInvariantsFunctorCompIso hq S hM).hom.app V).hom.hom w) =
      ((prodQuotientInvariantsInclusion A hq J).app V).hom.hom
        (((prodInvariantsInclusion A S J).app _).hom.hom w) :=
  prodInvariantsInclusion_app_prodQuotientInvariantsCompMap_apply hq S hM V w

/-- The inverse of `prodQuotientInvariantsFunctorCompIso` does not change vectors of `V`. -/
@[simp↓]
theorem prodQuotientInvariantsInclusion_app_prodQuotientInvariantsFunctorCompIso_inv_app_apply
    (V : SmoothRep.{w} A (G × J)) (x : ((prodInvariantsFunctor A M J).obj V).obj) :
    ((prodQuotientInvariantsInclusion A hq J).app V).hom.hom
        (((prodInvariantsInclusion A S J).app _).hom.hom
          (((prodQuotientInvariantsFunctorCompIso hq S hM).inv.app V).hom.hom x)) =
      ((prodInvariantsInclusion A M J).app V).hom.hom x := by
  have h := congr(($((prodQuotientInvariantsFunctorCompIso hq S hM).inv_hom_id_app V)).hom.hom x)
  rw [comp_hom_hom_apply, id_hom_hom_apply] at h
  exact (prodInvariantsInclusion_app_prodQuotientInvariantsFunctorCompIso_hom_app_apply
    hq S hM V _).symm.trans (congrArg _ h)

end Comp

end TauCeti.SmoothRep
