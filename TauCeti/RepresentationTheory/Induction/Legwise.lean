/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Pi.Lemmas
public import TauCeti.Algebra.Group.Subgroup.Pi
public import TauCeti.GroupTheory.Index.Pi
public import TauCeti.GroupTheory.SemidirectProduct
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.Induction.Mackey.Homomorphism
import TauCeti.RepresentationTheory.Induction.InnerConjugation
import TauCeti.RepresentationTheory.Induction.Transitivity

/-!
# Legwise induction and fusion

Let `P` be a subgroup of a group `L`, let `p : P →* Q` be a homomorphism, and let `I` be a set of
legs. A representation `V` of `Q^I` is inflated along `p^I : P^I → Q^I` and induced up to `L^I`:

`Ind_{P^I}^{L^I} (V ∘ p^I)`.

This is the *legwise induction* of `V`. If `I` is finite and `V` is free over a nontrivial
commutative ring, its `finrank` is `[L : P]^|I| · finrank V`, with infinite index read as `0`.
When `I` is empty the multiplier is `1` even at infinite index.

The main example is the representation of a dual group attached to a Weil restriction. Let
`E' / E` be a finite separable extension and `G = Res_{E'/E} G'`. The dual group `N` of `G` has one
factor for each embedding of `E'`, each a copy of the dual group `N'` of `G'`. The Weil group `W_E`
permutes the factors, and the projection `N → N'` to the chosen factor is equivariant for `W_{E'}`.
Here `L = N ⋊ W_E`, the subgroup `P` is the preimage `N ⋊ W_{E'}` of `W_{E'}`, and
`p : P →* N' ⋊ W_{E'}` is `SemidirectProduct.comapRightHomMap`. The results of the last section are
stated for an arbitrary equivariant homomorphism between groups with an action.

## Fusion

A map `ζ : I → J` of legs gives `L^J → L^I`, `l ↦ l ∘ ζ`, and similarly for `Q`. Restriction along
it does not commute with legwise induction. The Mackey decomposition along `L^J → L^I`
(`Rep.mackeyComapDecomposition`) has a summand for each orbit of `L^J` on `(L ⧸ P)^I`; the summand
of `s` is induced from the elements `l` with `l (ζ i) ∈ s i P (s i)⁻¹` for all `i`
(`MonoidHom.mackeyComap_funLeftMonoidHom`). If `ζ` is surjective, then the summand of `1`, in which
fused legs have the same lift, is the legwise induction of the fused representation
(`Rep.legwiseFusionSummandIso`), and the map `Rep.legwiseFusion` is its inclusion
(`Rep.legwiseFusionSummandIso_hom_app_legwiseFusion_app`). For `V ≠ 0` it is an isomorphism only if
`P = L` or no legs are fused. Over a field, for finite `I` and `J` and `P` of finite index, the
other summands have total `finrank` `([L : P]^|I| - [L : P]^|J|) · finrank V`.

## Main definitions

* `Rep.legwiseInd k p I`: legwise induction, as a functor from representations of `I → Q` to
  representations of `I → L`.
* `Rep.legwiseFusion k p ζ`: the natural map from the legwise induction of a fused representation to
  the restriction of the legwise induction.
* `Rep.legwiseFusionSummandIso k p hζ`: for surjective `ζ`, the identification of the Mackey summand
  of `1` with the legwise induction of the fused representation.
* `Rep.legwiseFusionRetraction k p hζ`: the retraction of the fusion map, for surjective `ζ`.
* `Rep.legwiseIndTopIso`: for `P = L`, legwise induction is restriction along `p^I`.

## Main results

* `Rep.finrank_legwiseInd`: the rank of a legwise induction.
* `Rep.isIso_legwiseFusion_app_iff`: for `ζ` surjective and `V ≠ 0`, the fusion map is an
  isomorphism if and only if `P = L` or `ζ` is injective.
* `Rep.finrank_ker_legwiseFusionRetraction`: the rank of the complement of the same-lift summand.
* `Rep.finrank_legwiseInd_comapRightHomMap`, `Rep.legwiseInd_comapRightHomMap_ρ_inl_mk`: the rank of
  the representation attached to a Weil restriction, and the action of the normal factor on it.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Proposition IX.6.3 and its proof, for the representation attached to a Weil
  restriction.
-/

public section

open CategoryTheory Representation
open scoped Pointwise

open TauCeti

section Group

variable {L Q : Type*} [Group L] [Group Q] {P : Subgroup L} (p : P →* Q) {I J : Type*}

namespace Subgroup

variable (P I) in
/-- The subgroup `P^I` of `L^I`. -/
abbrev legwise : Subgroup (I → L) :=
  Subgroup.pi Set.univ fun _ ↦ P

variable (P) in
/-- The homomorphism `P^J →* P^I`, `x ↦ x ∘ ζ`, attached to a map of legs `ζ : I → J`. -/
def legwiseMap (ζ : I → J) : P.legwise J →* P.legwise I :=
  ((funLeftMonoidHom L ζ).comp (P.legwise J).subtype).codRestrict _ fun x i _ ↦ by
    simpa using x.property (ζ i) (Set.mem_univ _)

@[simp]
theorem coe_legwiseMap_apply (ζ : I → J) (x : P.legwise J) :
    (P.legwiseMap ζ x : I → L) = (x : J → L) ∘ ζ :=
  funLeftMonoidHom_apply L ζ x

end Subgroup

namespace MonoidHom

variable (I) in
/-- The homomorphism `p^I : P^I →* Q^I`, applying `p : P →* Q` on each leg. -/
def legwise : P.legwise I →* (I → Q) :=
  (p.compLeft I).comp (Subgroup.piEquiv fun _ ↦ P).toMonoidHom

@[simp]
theorem legwise_apply (x : P.legwise I) (i : I) :
    p.legwise I x i = p ⟨(x : I → L) i, x.property i (Set.mem_univ i)⟩ :=
  congrArg p (Subtype.ext (Subgroup.coe_piEquiv_apply _ x i))

/-- Applying `p` on each leg commutes with fusion of legs. -/
theorem legwise_legwiseMap (ζ : I → J) (x : P.legwise J) :
    p.legwise I (P.legwiseMap ζ x) = funLeftMonoidHom Q ζ (p.legwise J x) := by
  ext i
  simp

/-- The subgroup of `L^J` that carries the Mackey summand of `s : L^I` along `l ↦ l ∘ ζ`: on the leg
`j` it is the intersection of the conjugates `s i P (s i)⁻¹` over the legs `i` fused into `j`. -/
theorem mackeyComap_funLeftMonoidHom (ζ : I → J) (s : I → L) :
    (funLeftMonoidHom L ζ).mackeyComap s (P.legwise I) =
      Subgroup.pi Set.univ fun j ↦ ⨅ i : {i // ζ i = j}, MulAut.conj (s i) • P := by
  ext l
  simp [Subgroup.mem_pi, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    Subgroup.mem_iInf]

/-- If `ζ` is surjective, the subgroup of `L^J` that carries the summand of `1` is `P^J`. -/
theorem mackeyComap_funLeftMonoidHom_one {ζ : I → J} (hζ : Function.Surjective ζ) :
    (funLeftMonoidHom L ζ).mackeyComap 1 (P.legwise I) = P.legwise J := by
  ext l
  simp [Subgroup.mem_pi, hζ.forall]

end MonoidHom

end Group

namespace Rep

universe u v v' v₁ v₂ v₃ w t

variable (k : Type u) [CommRing k] {L : Type v} {Q : Type v'} [Group L] [Group Q]
  {P : Subgroup L}
  (p : P →* Q) {I J : Type t}

variable (I) in
/-- **Legwise induction**: inflate a representation of `Q^I` along `p^I : P^I →* Q^I` and induce it
from `P^I` up to `L^I`. -/
noncomputable abbrev legwiseInd : Rep.{w} k (I → Q) ⥤ Rep.{max u (max t v) w} k (I → L) :=
  resFunctor (p.legwise I) ⋙ indFunctor k (P.legwise I).subtype

variable {k}

/-- **The rank of a legwise induction** is `[L : P]^|I|` times the rank of the free module `V`. -/
@[simp↓]
theorem finrank_legwiseInd [Nontrivial k] [Fintype I] (V : Rep.{w} k (I → Q)) [Module.Free k V] :
    Module.finrank k ((legwiseInd k p I).obj V) = P.index ^ Fintype.card I * Module.finrank k V :=
  (Representation.finrank_indV (V.ρ.comp (p.legwise I))).trans
    (by rw [Subgroup.index_pi, Finset.prod_const, Finset.card_univ])

/-- The generator map `v ↦ ⟦l ⊗ₜ v⟧` of the legwise induction of `V`, for `l : I → L`. -/
noncomputable abbrev legwiseMk (V : Rep.{w} k (I → Q)) (l : I → L) :
    V →ₗ[k] (legwiseInd k p I).obj V :=
  IndV.mk (P.legwise I).subtype (V.ρ.comp (p.legwise I)) l

/-- Legwise induction of a morphism on generators: `⟦l ⊗ₜ v⟧ ↦ ⟦l ⊗ₜ φ v⟧`. -/
@[simp↓]
theorem legwiseInd_map_hom_mk {V W : Rep.{w} k (I → Q)} (φ : V ⟶ W) (l : I → L) (v : V) :
    ((legwiseInd k p I).map φ).hom (legwiseMk p V l v) = legwiseMk p W l (φ.hom v) :=
  indMap_hom_mk (P.legwise I).subtype ((resFunctor (p.legwise I)).map φ) l v

section Fusion

variable (ζ : I → J)

/-- The inclusions of `P^J` and `P^I` commute with fusion, as `Representation.indMapOfConj`
needs. -/
private theorem funLeftMonoidHom_subtype (x : P.legwise J) :
    funLeftMonoidHom L ζ ((P.legwise J).subtype x) =
      1 * (P.legwise I).subtype (P.legwiseMap ζ x) * 1⁻¹ := by
  rw [one_mul, inv_one, mul_one, Subgroup.subtype_apply, Subgroup.subtype_apply,
    Subgroup.coe_legwiseMap_apply, funLeftMonoidHom_apply]

/-- The representation of `P^J` on the fused representation is that of `P^I`, along `x ↦ x ∘ ζ`. -/
private theorem comp_legwise (V : Rep.{w} k (I → Q)) (x : P.legwise J) :
    ((V.ρ.comp (funLeftMonoidHom Q ζ)).comp (p.legwise J)) x =
      (V.ρ.comp (p.legwise I)) (P.legwiseMap ζ x) := by
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MonoidHom.legwise_legwiseMap]

/-- The components of `Rep.legwiseFusion`. -/
private noncomputable def legwiseFusionApp (V : Rep.{w} k (I → Q)) :
    (legwiseInd k p J).obj ((resFunctor (funLeftMonoidHom Q ζ)).obj V) ⟶
      (resFunctor (funLeftMonoidHom L ζ)).obj ((legwiseInd k p I).obj V) :=
  ofHom (indMapOfConj (P.legwiseMap ζ) (funLeftMonoidHom L ζ) 1
    (funLeftMonoidHom_subtype ζ) (comp_legwise p ζ V))

variable (k) in
/-- **The fusion map** of a map of legs `ζ : I → J`: from the legwise induction of the fused
representation `V ∘ ζ^*` of `Q^J` to the restriction along `L^J → L^I` of the legwise induction of
`V`. It is `⟦l ⊗ₜ v⟧ ↦ ⟦l ∘ ζ ⊗ₜ v⟧` (`Rep.legwiseFusion_app_hom_mk`), and is natural in `V`. It is
an isomorphism only in degenerate cases (`Rep.isIso_legwiseFusion_app_iff`). -/
noncomputable def legwiseFusion :
    resFunctor.{w} (funLeftMonoidHom Q ζ) ⋙ legwiseInd k p J ⟶
      legwiseInd k p I ⋙ resFunctor (funLeftMonoidHom L ζ) where
  app V := legwiseFusionApp p ζ V
  naturality V W φ :=
    indMap_comp_ofHom_indMapOfConj _ _ 1 (funLeftMonoidHom_subtype ζ) (comp_legwise p ζ V)
      (comp_legwise p ζ W) (resMap (p.legwise J) (resMap (funLeftMonoidHom Q ζ) φ))
      (resMap (p.legwise I) φ) fun v ↦ by
        rw [resMap_hom_apply, resMap_hom_apply, resMap_hom_apply]

/-- The fusion map on generators: `⟦l ⊗ₜ v⟧ ↦ ⟦l ∘ ζ ⊗ₜ v⟧`. -/
@[simp↓]
theorem legwiseFusion_app_hom_mk (V : Rep.{w} k (I → Q)) (l : J → L) (v : V) :
    ((legwiseFusion k p ζ).app V).hom
        (legwiseMk p ((resFunctor (funLeftMonoidHom Q ζ)).obj V) l v) =
      legwiseMk p V (l ∘ ζ) v :=
  (indMapOfConj_mk ..).trans (by rw [inv_one, one_mul, funLeftMonoidHom_apply])

variable {ζ} (hζ : Function.Surjective ζ)

/-- On the subgroup that carries the Mackey summand of `1`, the homomorphism to `Q^I` is `p^J`
followed by fusion. -/
private theorem legwise_mackeyComapToH
    (x : (funLeftMonoidHom L ζ).mackeyComap 1 (P.legwise I)) :
    p.legwise I ((funLeftMonoidHom L ζ).mackeyComapToH 1 _ x) = funLeftMonoidHom Q ζ
      (p.legwise J (MulEquiv.subgroupCongr (MonoidHom.mackeyComap_funLeftMonoidHom_one hζ) x)) := by
  rw [← MonoidHom.legwise_legwiseMap]
  exact congrArg _ (Subtype.ext (by simp))

/-- The components of `Rep.legwiseFusionSummandIso`. -/
private noncomputable def legwiseFusionSummandEquiv (V : Rep.{w} k (I → Q)) :
    (mackeyComapSummand (funLeftMonoidHom L ζ) 1 ((resFunctor (p.legwise I)).obj V)).ρ.Equiv
      ((legwiseInd k p J).obj ((resFunctor (funLeftMonoidHom Q ζ)).obj V)).ρ :=
  indCongr (MulEquiv.subgroupCongr (MonoidHom.mackeyComap_funLeftMonoidHom_one hζ))
    (fun _ ↦ by simp) fun x ↦ congrArg V.ρ (legwise_mackeyComapToH p hζ x).symm

private theorem legwiseFusionSummandEquiv_mk (V : Rep.{w} k (I → Q)) (l : J → L) (v : V) :
    legwiseFusionSummandEquiv p hζ V
        (IndV.mk _ ((V.ρ.comp (p.legwise I)).comp ((funLeftMonoidHom L ζ).mackeyComapToH 1 _))
          l v) =
      legwiseMk p ((resFunctor (funLeftMonoidHom Q ζ)).obj V) l v :=
  indCongr_mk ..

variable (k) in
/-- **The same-lift summand.** For a surjective map of legs `ζ`, the Mackey summand of `1` in the
restriction of the legwise induction of `V` along `L^J → L^I` is the legwise induction of the fused
representation, by `⟦l ⊗ₜ v⟧ ↦ ⟦l ⊗ₜ v⟧`. The two are induced from equal subgroups
(`MonoidHom.mackeyComap_funLeftMonoidHom_one`). -/
noncomputable def legwiseFusionSummandIso :
    resFunctor.{w} (p.legwise I) ⋙ mackeyComapSummandFunctor k _ (funLeftMonoidHom L ζ) 1 ≅
      resFunctor (funLeftMonoidHom Q ζ) ⋙ legwiseInd k p J :=
  NatIso.ofComponents (fun V ↦ mkIso (legwiseFusionSummandEquiv p hζ V)) fun φ ↦
    indMap_comp_mkIso_indCongr_hom _ _ _ _
      (resMap ((funLeftMonoidHom L ζ).mackeyComapToH 1 _) (resMap (p.legwise I) φ))
      (resMap (p.legwise J) (resMap (funLeftMonoidHom Q ζ) φ)) fun v ↦ by
        rw [resMap_hom_apply, resMap_hom_apply, resMap_hom_apply, resMap_hom_apply]

/-- `Rep.legwiseFusionSummandIso` on generators: `⟦l ⊗ₜ v⟧ ↦ ⟦l ⊗ₜ v⟧`. -/
@[simp↓]
theorem legwiseFusionSummandIso_hom_app_hom_mk (V : Rep.{w} k (I → Q)) (l : J → L) (v : V) :
    ((legwiseFusionSummandIso k p hζ).hom.app V).hom
        (IndV.mk _ ((V.ρ.comp (p.legwise I)).comp ((funLeftMonoidHom L ζ).mackeyComapToH 1 _))
          l v) =
      legwiseMk p ((resFunctor (funLeftMonoidHom Q ζ)).obj V) l v :=
  legwiseFusionSummandEquiv_mk p hζ V l v

/-- The inverse of `Rep.legwiseFusionSummandIso` on generators: `⟦l ⊗ₜ v⟧ ↦ ⟦l ⊗ₜ v⟧`. -/
@[simp↓]
theorem legwiseFusionSummandIso_inv_app_hom_mk (V : Rep.{w} k (I → Q)) (l : J → L) (v : V) :
    ((legwiseFusionSummandIso k p hζ).inv.app V).hom
        (legwiseMk p ((resFunctor (funLeftMonoidHom Q ζ)).obj V) l v) =
      IndV.mk _ ((V.ρ.comp (p.legwise I)).comp ((funLeftMonoidHom L ζ).mackeyComapToH 1 _))
        l v :=
  indCongr_symm_mk ..

/-- For surjective `ζ`, the fusion map is the inclusion of the Mackey summand of `1`. -/
@[reassoc (attr := simp)]
theorem legwiseFusionSummandIso_hom_app_legwiseFusion_app (V : Rep.{w} k (I → Q)) :
    (legwiseFusionSummandIso k p hζ).hom.app V ≫ (legwiseFusion k p ζ).app V =
      mackeyComapInclusion (funLeftMonoidHom L ζ) 1 ((resFunctor (p.legwise I)).obj V) := by
  refine ind_hom_ext fun l v ↦ ?_
  rw [hom_comp, IntertwiningMap.comp_apply, legwiseFusionSummandIso_hom_app_hom_mk,
    legwiseFusion_app_hom_mk, mackeyComapInclusion_hom_apply_mk, inv_one, one_mul,
    funLeftMonoidHom_apply]

variable (k) in
/-- For a surjective map of legs `ζ`, the retraction of the fusion map, natural in `V`: the
projection of the restriction of the legwise induction of `V` to the Mackey summand in which fused
legs have the same lift (`Rep.legwiseFusionRetraction_app`). Its kernel is the sum of the other
Mackey summands. -/
noncomputable def legwiseFusionRetraction :
    legwiseInd.{u, v, v', w, t} k p I ⋙ resFunctor (funLeftMonoidHom L ζ) ⟶
      resFunctor (funLeftMonoidHom Q ζ) ⋙ legwiseInd k p J :=
  (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (resFunctor (p.legwise I))
      (mackeyComapRetractionNatTrans k _ (funLeftMonoidHom L ζ) 1) ≫
    (legwiseFusionSummandIso k p hζ).hom

/-- The retraction of the fusion map is the retraction onto the Mackey summand of `1`, followed by
the identification of that summand. -/
theorem legwiseFusionRetraction_app (V : Rep.{w} k (I → Q)) :
    (legwiseFusionRetraction k p hζ).app V =
      mackeyComapRetraction (funLeftMonoidHom L ζ) 1 ((resFunctor (p.legwise I)).obj V) ≫
        (legwiseFusionSummandIso k p hζ).hom.app V := by
  rw [legwiseFusionRetraction, NatTrans.comp_app, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, mackeyComapRetractionNatTrans_app]
  exact Category.id_comp _

/-- The retraction sends `⟦x (l ∘ ζ) ⊗ₜ v⟧`, for `x ∈ P^I`, to `⟦l ⊗ₜ p(x)⁻¹ v⟧`. -/
@[simp↓]
theorem legwiseFusionRetraction_app_hom_mk (V : Rep.{w} k (I → Q)) (x : P.legwise I)
    (l : J → L) (v : V) :
    ((legwiseFusionRetraction k p hζ).app V).hom (legwiseMk p V ((x : I → L) * l ∘ ζ) v) =
      legwiseMk p ((resFunctor (funLeftMonoidHom Q ζ)).obj V) l (V.ρ (p.legwise I x)⁻¹ v) := by
  have h := mackeyComapRetraction_hom_apply_mk (funLeftMonoidHom L ζ) 1
    ((resFunctor (p.legwise I)).obj V) x l v
  rw [inv_one, mul_one, funLeftMonoidHom_apply] at h
  rw [legwiseFusionRetraction_app, hom_comp, IntertwiningMap.comp_apply, h,
    legwiseFusionSummandIso_hom_app_hom_mk, MonoidHom.comp_apply, map_inv]

/-- The retraction is zero on `⟦g ⊗ₜ v⟧` if `g` is not in `P^I · (L^J ∘ ζ)`, that is, if no lift of
the legs in `J` induces the cosets of `g`. -/
theorem legwiseFusionRetraction_app_hom_mk_eq_zero (V : Rep.{w} k (I → Q)) {g : I → L}
    (hg : ¬∃ l : J → L, ∀ i, g i * (l (ζ i))⁻¹ ∈ P) (v : V) :
    ((legwiseFusionRetraction k p hζ).app V).hom (legwiseMk p V g v) = 0 := by
  have h := mackeyComapRetraction_hom_apply_mk_of_ne (funLeftMonoidHom L ζ) 1
    ((resFunctor (p.legwise I)).obj V) (g := g) (fun e ↦ hg ?_) v
  · rw [legwiseFusionRetraction_app, hom_comp, IntertwiningMap.comp_apply, h, map_zero]
  · obtain ⟨_, ⟨l, rfl⟩, x, hx, e⟩ := DoubleCoset.eq.mp e
    refine ⟨l, fun i ↦ ?_⟩
    have e' : (1 : L) = l (ζ i) * (g i)⁻¹ * x i := by simpa using congrFun e i
    have hx' : x i = g i * (l (ζ i))⁻¹ := by
      rw [eq_inv_of_mul_eq_one_right e'.symm, mul_inv_rev, inv_inv]
    exact hx' ▸ hx i (Set.mem_univ i)

/-- For surjective `ζ`, the fusion map is a split monomorphism. -/
@[reassoc (attr := simp)]
theorem legwiseFusion_app_legwiseFusionRetraction_app (V : Rep.{w} k (I → Q)) :
    (legwiseFusion k p ζ).app V ≫ (legwiseFusionRetraction k p hζ).app V = 𝟙 _ := by
  refine ind_hom_ext fun l v ↦ ?_
  have h := legwiseFusionRetraction_app_hom_mk p hζ V 1 l v
  rw [Subgroup.coe_one, one_mul, map_one, inv_one, map_one, one_apply_eq_self] at h
  rw [hom_comp, IntertwiningMap.comp_apply, legwiseFusion_app_hom_mk, h]
  exact (id_apply _ _).symm

private theorem legwiseFusionRetraction_app_hom_legwiseFusion_app_hom (V : Rep.{w} k (I → Q))
    (x : (resFunctor (funLeftMonoidHom Q ζ) ⋙ legwiseInd k p J).obj V) :
    ((legwiseFusionRetraction k p hζ).app V).hom (((legwiseFusion k p ζ).app V).hom x) = x := by
  rw [← IntertwiningMap.comp_apply, ← hom_comp, legwiseFusion_app_legwiseFusionRetraction_app,
    hom_id, IntertwiningMap.id_apply]

include hζ in
/-- For surjective `ζ`, the fusion map is injective. -/
theorem legwiseFusion_app_injective (V : Rep.{w} k (I → Q)) :
    Function.Injective ((legwiseFusion k p ζ).app V).hom :=
  Function.LeftInverse.injective
    (legwiseFusionRetraction_app_hom_legwiseFusion_app_hom p hζ V)

variable (ζ) in
/-- The fusion map is surjective if `P = L` or no legs are fused. -/
theorem legwiseFusion_app_surjective (V : Rep.{w} k (I → Q)) (h : P = ⊤ ∨ Function.Injective ζ) :
    Function.Surjective ((legwiseFusion k p ζ).app V).hom := by
  refine IndV.surjective_of_forall_exists_eq_mk ((legwiseFusion k p ζ).app V).hom.toLinearMap
    fun g v ↦ ?_
  obtain ⟨l, hl⟩ := Subgroup.forall_exists_mul_inv_comp_mem_iff.mpr h g
  let x : P.legwise I := ⟨g * (l ∘ ζ)⁻¹, fun i _ ↦ hl i⟩
  refine ⟨legwiseMk p ((resFunctor (funLeftMonoidHom Q ζ)).obj V) l
    (V.ρ (p.legwise I x⁻¹) v), (legwiseFusion_app_hom_mk p ζ V l _).trans ?_⟩
  refine (IndV.mk_map_mul (P.legwise I).subtype (V.ρ.comp (p.legwise I))
    x (l ∘ ζ) v).symm.trans ?_
  rw [Subgroup.subtype_apply, inv_mul_cancel_right]

include hζ in
/-- **Legwise induction does not commute with fusion.** For a surjective map of legs `ζ` and a
nonzero representation `V`, the fusion map is an isomorphism if and only if `P = L` or no two legs
are fused. -/
theorem isIso_legwiseFusion_app_iff (V : Rep.{w} k (I → Q)) [Nontrivial V] :
    IsIso ((legwiseFusion k p ζ).app V) ↔ P = ⊤ ∨ Function.Injective ζ := by
  refine ⟨fun hiso ↦ Subgroup.forall_exists_mul_inv_comp_mem_iff.mp ?_, fun h ↦ ?_⟩
  · by_contra! ⟨g, hg⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hr : IsIso ((legwiseFusionRetraction k p hζ).app V) :=
      IsIso.of_isIso_fac_left (legwiseFusion_app_legwiseFusionRetraction_app p hζ V)
    refine hv (IndV.mk_injective (P.legwise I).subtype_injective
      (V.ρ.comp (p.legwise I)) g ?_)
    refine (mono_iff_injective ((legwiseFusionRetraction k p hζ).app V)).mp inferInstance ?_
    rw [map_zero (legwiseMk p V g)]
    exact (legwiseFusionRetraction_app_hom_mk_eq_zero p hζ V (by simpa using hg) v).trans
      (map_zero _).symm
  · exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨legwiseFusion_app_injective p hζ V, legwiseFusion_app_surjective p ζ V h⟩

/-- **The rank of the other lifts.** The complement of the summand in which fused legs have the same
lift has rank `([L : P]^|I| - [L : P]^|J|) · rank V`. -/
theorem finrank_ker_legwiseFusionRetraction {k : Type u} [Field k] [Fintype I] [Fintype J]
    [P.FiniteIndex] (V : Rep.{w} k (I → Q)) :
    Module.finrank k (LinearMap.ker ((legwiseFusionRetraction k p hζ).app V).hom.toLinearMap) =
      (P.index ^ Fintype.card I - P.index ^ Fintype.card J) * Module.finrank k V := by
  have hli : Function.LeftInverse ((legwiseFusionRetraction k p hζ).app V).hom
      ((legwiseFusion k p ζ).app V).hom :=
    legwiseFusionRetraction_app_hom_legwiseFusion_app_hom p hζ V
  by_cases hV : FiniteDimensional k V
  · -- Restriction does not change the underlying module, so the ranks of the legwise inductions are
    -- the ranks of the source and target of the retraction.
    have hI : Module.finrank k ((legwiseInd k p I ⋙ resFunctor (funLeftMonoidHom L ζ)).obj V) =
        P.index ^ Fintype.card I * Module.finrank k V :=
      finrank_legwiseInd p V
    have hJ : Module.finrank k ((resFunctor (funLeftMonoidHom Q ζ) ⋙ legwiseInd k p J).obj V) =
        P.index ^ Fintype.card J * Module.finrank k V :=
      finrank_legwiseInd p ((resFunctor (funLeftMonoidHom Q ζ)).obj V)
    have : FiniteDimensional k
        ((legwiseInd k p I ⋙ resFunctor (funLeftMonoidHom L ζ)).obj V) :=
      Representation.finite_indV (V.ρ.comp (p.legwise I))
    have h := LinearMap.finrank_range_add_finrank_ker
      ((legwiseFusionRetraction k p hζ).app V).hom.toLinearMap
    rw [LinearMap.range_eq_top.mpr hli.surjective, finrank_top, hI, hJ] at h
    rw [Nat.sub_mul]
    exact Nat.eq_sub_of_add_eq' h
  · rw [Module.finrank_of_not_finite hV, mul_zero]
    by_cases hg : ∀ g : I → L, ∃ l : J → L, ∀ i, g i * (l (ζ i))⁻¹ ∈ P
    · have hs := legwiseFusion_app_surjective p ζ V
        (Subgroup.forall_exists_mul_inv_comp_mem_iff.mp hg)
      have hinj : Function.Injective ((legwiseFusionRetraction k p hζ).app V).hom :=
        (hli.rightInverse_of_surjective hs).injective
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
    · obtain ⟨g, hg⟩ := not_forall.mp hg
      refine Module.finrank_of_not_finite fun hfin ↦ hV ?_
      let F : V →ₗ[k] LinearMap.ker ((legwiseFusionRetraction k p hζ).app V).hom.toLinearMap :=
        (legwiseMk p V g).codRestrict _ fun v ↦
          LinearMap.mem_ker.mpr (legwiseFusionRetraction_app_hom_mk_eq_zero p hζ V hg v)
      exact FiniteDimensional.of_injective F fun v v' h ↦
        IndV.mk_injective (P.legwise I).subtype_injective (V.ρ.comp (p.legwise I)) g
          (congrArg Subtype.val h)

end Fusion

section Top

variable (p : (⊤ : Subgroup L) →* Q) (V : Rep.{max u v t w} k (I → Q))

variable (L I) in
/-- The subgroup `L^I` of `L^I` is the whole group. The underlying homomorphism is the inclusion. -/
private def legwiseTopEquiv : (⊤ : Subgroup L).legwise I ≃* (I → L) :=
  (MulEquiv.subgroupCongr (Subgroup.pi_top Set.univ)).trans Subgroup.topEquiv

private theorem compLeft_topEquiv_symm_apply (l : I → L) :
    (p.comp Subgroup.topEquiv.symm.toMonoidHom).compLeft I l =
      fun i ↦ p ⟨l i, Subgroup.mem_top _⟩ :=
  funext fun i ↦ congrArg p (Subtype.ext (Subgroup.topEquiv_symm_apply_coe (l i)))

private theorem legwise_comp_legwiseTopEquiv_symm :
    (p.legwise I).comp (legwiseTopEquiv L I).symm.toMonoidHom =
      (p.comp Subgroup.topEquiv.symm.toMonoidHom).compLeft I :=
  MonoidHom.ext fun l ↦ funext fun i ↦ by
    rw [compLeft_topEquiv_symm_apply]
    simp [legwiseTopEquiv]

variable (k I) in
/-- **The case `P = L`**: legwise induction is restriction along `L^I →* Q^I`, by
`⟦l ⊗ₜ v⟧ ↦ p(l)⁻¹ v` (`Rep.legwiseIndTopIso_hom_app_hom_mk`). It is the isomorphism
`TauCeti.Rep.indFunctorMulEquivIso` for the inclusion of the whole group. -/
noncomputable def legwiseIndTopIso :
    legwiseInd.{u, v, v', max u v t w, t} k p I ≅
      resFunctor ((p.comp Subgroup.topEquiv.symm.toMonoidHom).compLeft I) :=
  -- `(legwiseTopEquiv L I).toMonoidHom` is `(Subgroup.legwise ⊤ I).subtype` by definition.
  Functor.isoWhiskerLeft (resFunctor (p.legwise I))
      (TauCeti.Rep.indFunctorMulEquivIso.{u, max t v, max t v, w} (k := k)
        (legwiseTopEquiv L I)) ≪≫
    eqToIso ((MonoidHom.resFunctor_comp _ _).symm.trans
      (congrArg resFunctor (legwise_comp_legwiseTopEquiv_symm p)))

/-- The isomorphism `Rep.legwiseIndTopIso` on generators: `⟦l ⊗ₜ v⟧ ↦ p(l)⁻¹ v`. -/
@[simp↓]
theorem legwiseIndTopIso_hom_app_hom_mk (l : I → L) (v : V) :
    ((legwiseIndTopIso.{u, v, v', w, t} k I p).hom.app V).hom (legwiseMk p V l v) =
      V.ρ (fun i ↦ p ⟨l i, Subgroup.mem_top _⟩)⁻¹ v := by
  -- Restriction along equal homomorphisms is the identity on vectors, and restriction along a
  -- composite is successive restriction by definition.
  have transport : ∀ {g : (I → L) →* (I → Q)}
      (h : (p.legwise I).comp (legwiseTopEquiv L I).symm.toMonoidHom = g),
      ((eqToIso ((MonoidHom.resFunctor_comp (k := k) _ _).symm.trans
        (congrArg resFunctor h))).hom.app V).hom v = v := by
    rintro _ rfl
    rfl
  have h₁ : ((legwiseIndTopIso.{u, v, v', w, t} k I p).hom.app V).hom (legwiseMk p V 1 v) = v := by
    simp only [legwiseIndTopIso, Iso.trans_hom, NatTrans.comp_app, hom_comp,
      IntertwiningMap.comp_apply]
    -- `h₂` is about the generator along `(legwiseTopEquiv L I).toMonoidHom`, which is the inclusion
    -- `(Subgroup.legwise ⊤ I).subtype` of `legwiseMk` by definition. Also by definition, the
    -- whiskered isomorphism has at `V` the component of `indFunctorMulEquivIso` at the restriction
    -- of `V`.
    have h₂ := TauCeti.Rep.indFunctorMulEquivIso_hom_app_hom_apply_mk_one.{u, max t v, max t v, w}
      (legwiseTopEquiv L I) ((resFunctor (p.legwise I)).obj V) v
    exact (congrArg _ h₂).trans (transport (legwise_comp_legwiseTopEquiv_symm p))
  refine (TauCeti.Rep.ind_hom_apply_mk _
    ((legwiseIndTopIso.{u, v, v', w, t} k I p).hom.app V) l v).trans ?_
  exact (congrArg _ h₁).trans ((LinearMap.congr_fun (coe_res_obj_ρ' _ V l⁻¹) v).trans
    (by rw [map_inv, compLeft_topEquiv_symm_apply]))

-- Tagged `simp↓`, because `simp` first reduces the functor objects in the implicit arguments.
/-- The inverse of `Rep.legwiseIndTopIso` is the generator map at `1`: `v ↦ ⟦1 ⊗ₜ v⟧`. -/
@[simp↓]
theorem legwiseIndTopIso_inv_app_hom_apply (v : V) :
    ((legwiseIndTopIso.{u, v, v', w, t} k I p).inv.app V).hom v = legwiseMk p V 1 v := by
  have h := legwiseIndTopIso_hom_app_hom_mk p V 1 v
  rw [show (fun i ↦ p ⟨(1 : I → L) i, Subgroup.mem_top _⟩) = 1 from funext fun _ ↦ map_one p,
    inv_one, map_one, one_apply_eq_self] at h
  rw [← inv_hom_apply _ _ ((legwiseIndTopIso.{u, v, v', w, t} k I p).app V) (legwiseMk p V 1 v)]
  exact congrArg _ h.symm

end Top

section SemidirectProduct

variable {N : Type v₁} {N' : Type v₂} {W : Type v₃} [Group N] [Group N'] [Group W]
  {φ : W →* MulAut N} {H : Subgroup W}
  {ψ : H →* MulAut N'} (q : N →* N') (hq : ∀ (h : H) (n : N), q (φ h n) = ψ h (q n))

-- Simplify before `finrank_legwiseInd` exposes the index of the comap.
/-- Let `W` act on `N` and `H ≤ W` on `N'`, and let `q : N →* N'` be `H`-equivariant. Inflating
a representation of `(N' ⋊ H)^I` on a free module `V` to `(N ⋊ H)^I` and inducing up to
`(N ⋊ W)^I` multiplies its `finrank` by `[W : H]^|I|`. -/
@[simp↓ high]
theorem finrank_legwiseInd_comapRightHomMap [Nontrivial k] [Fintype I]
    (V : Rep.{w} k (I → N' ⋊[ψ] H)) [Module.Free k V] :
    Module.finrank k ((legwiseInd k (SemidirectProduct.comapRightHomMap q hq) I).obj V) =
      H.index ^ Fintype.card I * Module.finrank k V := by
  rw [finrank_legwiseInd,
    Subgroup.index_comap_of_surjective _ SemidirectProduct.rightHom_surjective]

/-- The action of the normal factor `N^I` on the representation induced from `(N ⋊ H)^I` to
`(N ⋊ W)^I`: on the generators of `g : I → W`, the element `n` acts through `q (g i · n i)` on each
leg `i`. If `N` has a factor `N'` for each coset of `H`, permuted by `W`, and `q` is the projection
to the factor of `H`, then `N^I` acts on these generators through one factor on each leg. -/
theorem legwiseInd_comapRightHomMap_ρ_inl_mk (V : Rep.{w} k (I → N' ⋊[ψ] H)) (n : I → N)
    (g : I → W) (v : V) :
    ((legwiseInd k (SemidirectProduct.comapRightHomMap q hq) I).obj V).ρ
        (fun i ↦ SemidirectProduct.inl (n i))
        (legwiseMk _ V (fun i ↦ SemidirectProduct.inr (g i)) v) =
      legwiseMk _ V (fun i ↦ SemidirectProduct.inr (g i))
        (V.ρ (fun i ↦ SemidirectProduct.inl (q (φ (g i) (n i)))) v) := by
  let x : (H.comap (SemidirectProduct.rightHom : N ⋊[φ] W →* W)).legwise I :=
    ⟨fun i ↦ SemidirectProduct.inl (φ (g i) (n i)), fun _ _ ↦ by simp⟩
  have h := indV_mk_apply_eq_ind (Subgroup.legwise _ I).subtype
    (V.ρ.comp ((SemidirectProduct.comapRightHomMap q hq).legwise I)) x
    (fun i ↦ SemidirectProduct.inr (g i)) v
  have hx : (SemidirectProduct.comapRightHomMap q hq).legwise I x =
      fun i ↦ SemidirectProduct.inl (q (φ (g i) (n i))) :=
    funext fun i ↦ SemidirectProduct.ext (by simp [x]) (Subtype.ext (by simp [x]))
  have hs : (fun i ↦ (SemidirectProduct.inr (g i) : N ⋊[φ] W))⁻¹ *
      (Subgroup.legwise _ I).subtype x * (fun i ↦ SemidirectProduct.inr (g i)) =
        fun i ↦ SemidirectProduct.inl (n i) :=
    funext fun i ↦ by simp [x, SemidirectProduct.inl_aut, mul_assoc]
  rw [hs, MonoidHom.comp_apply, hx] at h
  exact h.symm

end SemidirectProduct

end Rep
