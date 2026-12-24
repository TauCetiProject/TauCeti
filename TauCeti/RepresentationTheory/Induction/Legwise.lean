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

/-!
# Legwise induction and fusion

Let `P` be a subgroup of a group `L`, let `p : P →* Q` be a homomorphism, and let `I` be a set of
legs. A representation `V` of `Q^I` is inflated along `p^I : P^I → Q^I` and induced up to `L^I`:

`Ind_{P^I}^{L^I} (V ∘ p^I)`.

This is the *legwise induction* of `V`. If `I` is finite and `P` has finite index, its rank is
`[L : P]^|I| · rank V`.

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
(`TauCeti.mackeyComap_funLeftMonoidHom`). If `ζ` is surjective, then the summand of `1`, in which
fused legs have the same lift, is the legwise induction of the fused representation. The map
`Rep.legwiseFusion` is its inclusion. For `V ≠ 0` it is an isomorphism only if `P = L` or no legs
are fused; the other summands have total rank `([L : P]^|I| - [L : P]^|J|) · rank V`.

## Main definitions

* `Rep.legwiseInd k p I`: legwise induction, as a functor from representations of `I → Q` to
  representations of `I → L`.
* `Rep.legwiseFusion k p ζ`: the natural map from the legwise induction of a fused representation to
  the restriction of the legwise induction.
* `Rep.legwiseFusionRetraction`: its retraction, for surjective `ζ`.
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

namespace TauCeti

section Group

variable {L Q : Type*} [Group L] [Group Q] {P : Subgroup L} (p : P →* Q) {I J : Type*}

variable (P I) in
/-- The subgroup `P^I` of `L^I`. -/
abbrev legwiseSubgroup : Subgroup (I → L) :=
  Subgroup.pi Set.univ fun _ ↦ P

variable (I) in
/-- The homomorphism `p^I : P^I →* Q^I`, applying `p : P →* Q` on each leg. -/
def legwiseHom : legwiseSubgroup P I →* (I → Q) :=
  (p.compLeft I).comp (Subgroup.piEquiv fun _ ↦ P).toMonoidHom

@[simp]
theorem legwiseHom_apply (x : legwiseSubgroup P I) (i : I) :
    legwiseHom p I x i = p ⟨(x : I → L) i, x.property i (Set.mem_univ i)⟩ :=
  congrArg p (Subtype.ext (Subgroup.coe_piEquiv_apply _ x i))

variable (P) in
/-- The homomorphism `P^J →* P^I`, `x ↦ x ∘ ζ`, attached to a map of legs `ζ : I → J`. -/
def legwiseSubgroupMap (ζ : I → J) : legwiseSubgroup P J →* legwiseSubgroup P I :=
  ((funLeftMonoidHom L ζ).comp (legwiseSubgroup P J).subtype).codRestrict _ fun x i _ ↦ by
    simpa using x.property (ζ i) (Set.mem_univ _)

@[simp]
theorem coe_legwiseSubgroupMap_apply (ζ : I → J) (x : legwiseSubgroup P J) :
    (legwiseSubgroupMap P ζ x : I → L) = (x : J → L) ∘ ζ :=
  funLeftMonoidHom_apply L ζ x

/-- Applying `p` on each leg commutes with fusion of legs. -/
theorem legwiseHom_legwiseSubgroupMap (ζ : I → J) (x : legwiseSubgroup P J) :
    legwiseHom p I (legwiseSubgroupMap P ζ x) = funLeftMonoidHom Q ζ (legwiseHom p J x) := by
  ext i
  simp

/-- The subgroup of `L^J` that carries the Mackey summand of `s : L^I` along `l ↦ l ∘ ζ`: on the leg
`j` it is the intersection of the conjugates `s i P (s i)⁻¹` over the legs `i` fused into `j`. -/
theorem mackeyComap_funLeftMonoidHom (ζ : I → J) (s : I → L) :
    mackeyComap (funLeftMonoidHom L ζ) s (legwiseSubgroup P I) =
      Subgroup.pi Set.univ fun j ↦ ⨅ i : {i // ζ i = j}, MulAut.conj (s i) • P := by
  ext l
  simp [Subgroup.mem_pi, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    Subgroup.mem_iInf]

/-- If `ζ` is surjective, the subgroup of `L^J` that carries the summand of `1` is `P^J`. -/
theorem mackeyComap_funLeftMonoidHom_one {ζ : I → J} (hζ : Function.Surjective ζ) :
    mackeyComap (funLeftMonoidHom L ζ) 1 (legwiseSubgroup P I) = legwiseSubgroup P J := by
  ext l
  simp [Subgroup.mem_pi, hζ.forall]

end Group

end TauCeti

namespace Rep

open TauCeti

universe u v w t

variable (k : Type u) [CommRing k] {L Q : Type v} [Group L] [Group Q] {P : Subgroup L}
  (p : P →* Q) {I J : Type t}

variable (I) in
/-- **Legwise induction**: inflate a representation of `Q^I` along `p^I : P^I →* Q^I` and induce it
from `P^I` up to `L^I`. -/
noncomputable abbrev legwiseInd : Rep.{w} k (I → Q) ⥤ Rep.{max u (max t v) w} k (I → L) :=
  resFunctor (legwiseHom p I) ⋙ indFunctor k (legwiseSubgroup P I).subtype

variable {k}

/-- **The rank of a legwise induction** is `[L : P]^|I|` times the rank of the representation. -/
theorem finrank_legwiseInd {k : Type u} [Field k] [Fintype I] [P.FiniteIndex]
    (V : Rep.{w} k (I → Q)) :
    Module.finrank k ((legwiseInd k p I).obj V) = P.index ^ Fintype.card I * Module.finrank k V :=
  (Representation.finrank_indV _).trans (by rw [Subgroup.index_pi, Finset.prod_const]; rfl)

/-- The generator map `v ↦ ⟦l ⊗ₜ v⟧` of the legwise induction of `V`, for `l : I → L`. -/
noncomputable abbrev legwiseMk (V : Rep.{w} k (I → Q)) (l : I → L) :
    V →ₗ[k] (legwiseInd k p I).obj V :=
  IndV.mk (legwiseSubgroup P I).subtype (V.ρ.comp (legwiseHom p I)) l

/-- Legwise induction of a morphism on generators: `⟦l ⊗ₜ v⟧ ↦ ⟦l ⊗ₜ φ v⟧`. -/
theorem legwiseInd_map_hom_mk {V W : Rep.{w} k (I → Q)} (φ : V ⟶ W) (l : I → L) (v : V) :
    ((legwiseInd k p I).map φ).hom (legwiseMk p V l v) = legwiseMk p W l (φ.hom v) :=
  indMap_hom_mk (legwiseSubgroup P I).subtype ((resFunctor (legwiseHom p I)).map φ) l v

/-- Morphisms out of a legwise induction are determined by the generators. -/
theorem legwiseInd_hom_ext {V : Rep.{w} k (I → Q)} {W : Rep.{max u (max t v) w} k (I → L)}
    {φ ψ : (legwiseInd k p I).obj V ⟶ W}
    (h : ∀ l v, φ.hom (legwiseMk p V l v) = ψ.hom (legwiseMk p V l v)) : φ = ψ :=
  hom_ext (IntertwiningMap.ext (IndV.hom_ext _ _ fun l ↦ LinearMap.ext fun v ↦ h l v))

/-- The generator maps of a legwise induction are injective. -/
theorem legwiseMk_injective (V : Rep.{w} k (I → Q)) (g : I → L) :
    Function.Injective (legwiseMk p V g) := by
  intro v v' h
  refine IndV.mk_one_injective (legwiseSubgroup P I).subtype_injective
    (V.ρ.comp (legwiseHom p I)) ?_
  have h' := congrArg (((legwiseInd k p I).obj V).ρ g) h
  have e (v : V) : ((legwiseInd k p I).obj V).ρ g (legwiseMk p V g v) = legwiseMk p V 1 v :=
    (ind_mk _ _ g g v).trans (by rw [mul_inv_cancel])
  rwa [e, e] at h'

section Fusion

variable (ζ : I → J)

/-- The generator map at `1` is equivariant for `P^J`, acting through `x ↦ x ∘ ζ`. -/
private theorem legwiseFusion_aux (V : Rep.{w} k (I → Q)) (x : legwiseSubgroup P J) :
    legwiseMk p V 1 ∘ₗ ((V.ρ.comp (funLeftMonoidHom Q ζ)).comp (legwiseHom p J)) x =
      ((((legwiseInd k p I).obj V).ρ.comp (funLeftMonoidHom L ζ))
        ((legwiseSubgroup P J).subtype x)) ∘ₗ legwiseMk p V 1 := by
  refine LinearMap.ext fun v ↦ ?_
  have h := ind_apply_map_mk_one (legwiseSubgroup P I).subtype (V.ρ.comp (legwiseHom p I))
    (legwiseSubgroupMap P ζ x) v
  rw [Subgroup.subtype_apply, coe_legwiseSubgroupMap_apply, MonoidHom.comp_apply,
    legwiseHom_legwiseSubgroupMap, ← funLeftMonoidHom_apply L ζ] at h
  exact h.symm

/-- The components of `Rep.legwiseFusion`. -/
private noncomputable def legwiseFusionApp (V : Rep.{w} k (I → Q)) :
    (legwiseInd k p J).obj ((resFunctor (funLeftMonoidHom Q ζ)).obj V) ⟶
      (resFunctor (funLeftMonoidHom L ζ)).obj ((legwiseInd k p I).obj V) :=
  ofHom ⟨IndV.lift (legwiseSubgroup P J).subtype
      (τ := ((legwiseInd k p I).obj V).ρ.comp (funLeftMonoidHom L ζ)) (legwiseMk p V 1)
      (legwiseFusion_aux p ζ V),
    IndV.lift_comp_ind _ _ (legwiseFusion_aux p ζ V)⟩

private theorem legwiseFusionApp_hom_mk (V : Rep.{w} k (I → Q)) (l : J → L) (v : V) :
    (legwiseFusionApp p ζ V).hom
        (legwiseMk p ((resFunctor (funLeftMonoidHom Q ζ)).obj V) l v) =
      legwiseMk p V (l ∘ ζ) v := by
  refine (IndV.lift_mk _ _ (legwiseFusion_aux p ζ V) l v).trans ?_
  rw [MonoidHom.comp_apply, map_inv]
  exact (ind_mk _ _ _ _ v).trans (by rw [inv_inv, one_mul, funLeftMonoidHom_apply])

variable (k) in
/-- **The fusion map** of a map of legs `ζ : I → J`: from the legwise induction of the fused
representation `V ∘ ζ^*` of `Q^J` to the restriction along `L^J → L^I` of the legwise induction of
`V`. It is `⟦l ⊗ₜ v⟧ ↦ ⟦l ∘ ζ ⊗ₜ v⟧` (`Rep.legwiseFusion_app_hom_mk`), and is natural in `V`. It is
an isomorphism only in degenerate cases (`Rep.isIso_legwiseFusion_app_iff`). -/
noncomputable def legwiseFusion :
    resFunctor.{w} (funLeftMonoidHom Q ζ) ⋙ legwiseInd k p J ⟶
      legwiseInd k p I ⋙ resFunctor (funLeftMonoidHom L ζ) where
  app V := legwiseFusionApp p ζ V
  naturality V W φ := by
    refine legwiseInd_hom_ext p fun l v ↦ ?_
    -- Composition in `Rep` is sealed, so both sides are restated on the generator `⟦l ⊗ₜ v⟧`.
    change (legwiseFusionApp p ζ W).hom
        (((legwiseInd k p J).map ((resFunctor (funLeftMonoidHom Q ζ)).map φ)).hom
          (legwiseMk p ((resFunctor (funLeftMonoidHom Q ζ)).obj V) l v)) =
      ((legwiseInd k p I).map φ).hom ((legwiseFusionApp p ζ V).hom
        (legwiseMk p ((resFunctor (funLeftMonoidHom Q ζ)).obj V) l v))
    have h₁ := legwiseInd_map_hom_mk p ((resFunctor (funLeftMonoidHom Q ζ)).map φ) l v
    rw [legwiseFusionApp_hom_mk p ζ V l v]
    exact ((congrArg _ h₁).trans (legwiseFusionApp_hom_mk p ζ W l (φ.hom v))).trans
      (legwiseInd_map_hom_mk p φ (l ∘ ζ) v).symm

/-- The fusion map on generators: `⟦l ⊗ₜ v⟧ ↦ ⟦l ∘ ζ ⊗ₜ v⟧`. -/
theorem legwiseFusion_app_hom_mk (V : Rep.{w} k (I → Q)) (l : J → L) (v : V) :
    ((legwiseFusion k p ζ).app V).hom
        (legwiseMk p ((resFunctor (funLeftMonoidHom Q ζ)).obj V) l v) =
      legwiseMk p V (l ∘ ζ) v :=
  legwiseFusionApp_hom_mk p ζ V l v

variable {ζ} (hζ : Function.Surjective ζ)

include hζ in
private theorem summandToLegwise_aux (V : Rep.{w} k (I → Q))
    (m : mackeyComap (funLeftMonoidHom L ζ) 1 (legwiseSubgroup P I)) :
    legwiseMk p ((resFunctor (funLeftMonoidHom Q ζ)).obj V) 1 ∘ₗ
        ((V.ρ.comp (legwiseHom p I)).comp (mackeyComapToH (funLeftMonoidHom L ζ) 1 _)) m =
      ((legwiseInd k p J).obj ((resFunctor (funLeftMonoidHom Q ζ)).obj V)).ρ
        ((mackeyComap (funLeftMonoidHom L ζ) 1 (legwiseSubgroup P I)).subtype m) ∘ₗ
          legwiseMk p ((resFunctor (funLeftMonoidHom Q ζ)).obj V) 1 := by
  have hm : (m : J → L) ∈ legwiseSubgroup P J :=
    (mackeyComap_funLeftMonoidHom_one hζ).le m.property
  have h : mackeyComapToH (funLeftMonoidHom L ζ) 1 (legwiseSubgroup P I) m =
      legwiseSubgroupMap P ζ ⟨m, hm⟩ := Subtype.ext (by simp)
  refine LinearMap.ext fun v ↦ ?_
  have key := ind_apply_map_mk_one (legwiseSubgroup P J).subtype
    ((V.ρ.comp (funLeftMonoidHom Q ζ)).comp (legwiseHom p J)) ⟨m, hm⟩ v
  rw [LinearMap.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, h,
    legwiseHom_legwiseSubgroupMap]
  exact key.symm

/-- The map from the Mackey summand of `1` to the legwise induction of the fused representation that
is the identity on generators. -/
private noncomputable def summandToLegwise (V : Rep.{w} k (I → Q)) :
    mackeyComapSummand (funLeftMonoidHom L ζ) 1 ((resFunctor (legwiseHom p I)).obj V) ⟶
      (legwiseInd k p J).obj ((resFunctor (funLeftMonoidHom Q ζ)).obj V) :=
  ofHom ⟨IndV.lift _ _ (summandToLegwise_aux p hζ V),
    IndV.lift_comp_ind _ _ (summandToLegwise_aux p hζ V)⟩

/-- For a surjective map of legs `ζ`, the retraction of the fusion map: the projection of the
restriction of the legwise induction of `V` to the Mackey summand in which fused legs have the same
lift. Its kernel is the sum of the other Mackey summands. -/
noncomputable def legwiseFusionRetraction (V : Rep.{w} k (I → Q)) :
    (legwiseInd k p I ⋙ resFunctor (funLeftMonoidHom L ζ)).obj V ⟶
      (resFunctor (funLeftMonoidHom Q ζ) ⋙ legwiseInd k p J).obj V :=
  mackeyComapRetraction (funLeftMonoidHom L ζ) 1 ((resFunctor (legwiseHom p I)).obj V) ≫
    summandToLegwise p hζ V

/-- The retraction sends `⟦x (l ∘ ζ) ⊗ₜ v⟧`, for `x ∈ P^I`, to `⟦l ⊗ₜ p(x)⁻¹ v⟧`. -/
theorem legwiseFusionRetraction_hom_mk (V : Rep.{w} k (I → Q)) (x : legwiseSubgroup P I)
    (l : J → L) (v : V) :
    (legwiseFusionRetraction p hζ V).hom (legwiseMk p V ((x : I → L) * l ∘ ζ) v) =
      legwiseMk p ((resFunctor (funLeftMonoidHom Q ζ)).obj V) l (V.ρ (legwiseHom p I x)⁻¹ v) := by
  have h := mackeyComapRetraction_hom_apply_mk (funLeftMonoidHom L ζ) 1
    ((resFunctor (legwiseHom p I)).obj V) x l v
  rw [inv_one, mul_one, funLeftMonoidHom_apply] at h
  refine (congrArg (summandToLegwise p hζ V).hom h).trans
    ((IndV.lift_mk _ _ (summandToLegwise_aux p hζ V) l _).trans ?_)
  refine (ind_mk _ _ _ _ _).trans ?_
  rw [inv_inv, one_mul, ← map_inv]
  rfl

/-- The retraction is zero on `⟦g ⊗ₜ v⟧` if `g` is not in `P^I · (L^J ∘ ζ)`, that is, if no lift of
the legs in `J` induces the cosets of `g`. -/
theorem legwiseFusionRetraction_hom_mk_eq_zero (V : Rep.{w} k (I → Q)) {g : I → L}
    (hg : ¬∃ l : J → L, ∀ i, g i * (l (ζ i))⁻¹ ∈ P) (v : V) :
    (legwiseFusionRetraction p hζ V).hom (legwiseMk p V g v) = 0 := by
  have h := mackeyComapRetraction_hom_apply_mk_of_ne (funLeftMonoidHom L ζ) 1
    ((resFunctor (legwiseHom p I)).obj V) (g := g) (fun e ↦ hg ?_) v
  · exact (congrArg (summandToLegwise p hζ V).hom h).trans (map_zero _)
  · obtain ⟨_, ⟨l, rfl⟩, x, hx, e⟩ := DoubleCoset.eq.mp e
    refine ⟨l, fun i ↦ ?_⟩
    have e' : (1 : L) = l (ζ i) * (g i)⁻¹ * x i := by simpa using congrFun e i
    have hx' : x i = g i * (l (ζ i))⁻¹ := by
      rw [eq_inv_of_mul_eq_one_right e'.symm, mul_inv_rev, inv_inv]
    exact hx' ▸ hx i (Set.mem_univ i)

/-- For surjective `ζ`, the fusion map is a split monomorphism. -/
@[reassoc (attr := simp)]
theorem legwiseFusion_app_legwiseFusionRetraction (V : Rep.{w} k (I → Q)) :
    (legwiseFusion k p ζ).app V ≫ legwiseFusionRetraction p hζ V = 𝟙 _ := by
  refine legwiseInd_hom_ext p fun l v ↦ ?_
  refine (congrArg (legwiseFusionRetraction p hζ V).hom (legwiseFusion_app_hom_mk p ζ V l v)).trans
    ?_
  have h := legwiseFusionRetraction_hom_mk p hζ V 1 l v
  rw [Subgroup.coe_one, one_mul, map_one, inv_one, map_one] at h
  exact h

include hζ in
/-- For surjective `ζ`, the fusion map is injective. -/
theorem legwiseFusion_app_injective (V : Rep.{w} k (I → Q)) :
    Function.Injective ((legwiseFusion k p ζ).app V).hom :=
  Function.LeftInverse.injective (g := (legwiseFusionRetraction p hζ V).hom) fun x ↦
    congr($(legwiseFusion_app_legwiseFusionRetraction p hζ V).hom x)

omit [Group Q] in
/-- Each tuple of cosets indexed by `I` comes from a tuple indexed by `J` exactly if there is only
one coset or no legs are fused. -/
private theorem forall_exists_lift_iff :
    (∀ g : I → L, ∃ l : J → L, ∀ i, g i * (l (ζ i))⁻¹ ∈ P) ↔ P = ⊤ ∨ Function.Injective ζ := by
  classical
  constructor
  · refine fun h ↦ or_iff_not_imp_right.mpr fun hinj ↦ (Subgroup.eq_top_iff' P).mpr fun x ↦ ?_
    obtain ⟨i, i', hi, hne⟩ := Function.not_injective_iff.mp hinj
    obtain ⟨l, hl⟩ := h (Pi.mulSingle i x)
    have h₁ := hl i
    have h₂ := hl i'
    rw [Pi.mulSingle_eq_same] at h₁
    rw [Pi.mulSingle_eq_of_ne hne.symm, one_mul, ← hi] at h₂
    exact (P.mul_mem_cancel_right h₂).mp h₁
  · rintro (rfl | hinj) g
    · exact ⟨1, fun i ↦ Subgroup.mem_top _⟩
    · exact ⟨Function.extend ζ g 1, fun i ↦ by simp [hinj.extend_apply]⟩

variable (ζ) in
/-- The fusion map is surjective if `P = L` or no legs are fused. -/
theorem legwiseFusion_app_surjective (V : Rep.{w} k (I → Q)) (h : P = ⊤ ∨ Function.Injective ζ) :
    Function.Surjective ((legwiseFusion k p ζ).app V).hom := by
  intro y
  -- Read `y` in the carrier of the induced representation, which is the same type.
  change IndV (legwiseSubgroup P I).subtype (V.ρ.comp (legwiseHom p I)) at y
  induction y using IndV.induction_on with
  | add y z hy hz =>
    obtain ⟨y, rfl⟩ := hy
    obtain ⟨z, rfl⟩ := hz
    exact ⟨y + z, map_add _ _ _⟩
  | mk g v =>
    obtain ⟨l, hl⟩ := forall_exists_lift_iff.mpr h g
    let x : legwiseSubgroup P I := ⟨g * (l ∘ ζ)⁻¹, fun i _ ↦ hl i⟩
    refine ⟨legwiseMk p ((resFunctor (funLeftMonoidHom Q ζ)).obj V) l
      (V.ρ (legwiseHom p I x⁻¹) v), (legwiseFusion_app_hom_mk p ζ V l _).trans ?_⟩
    refine (IndV.mk_map_mul (legwiseSubgroup P I).subtype (V.ρ.comp (legwiseHom p I))
      x (l ∘ ζ) v).symm.trans ?_
    rw [Subgroup.subtype_apply, inv_mul_cancel_right]

include hζ in
/-- **Legwise induction does not commute with fusion.** For a surjective map of legs `ζ` and a
nonzero representation `V`, the fusion map is an isomorphism if and only if `P = L` or no two legs
are fused. -/
theorem isIso_legwiseFusion_app_iff (V : Rep.{w} k (I → Q)) [Nontrivial V] :
    IsIso ((legwiseFusion k p ζ).app V) ↔ P = ⊤ ∨ Function.Injective ζ := by
  refine ⟨fun hiso ↦ forall_exists_lift_iff.mp ?_, fun h ↦ ?_⟩
  · by_contra! ⟨g, hg⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hr : IsIso (legwiseFusionRetraction p hζ V) :=
      IsIso.of_isIso_fac_left (legwiseFusion_app_legwiseFusionRetraction p hζ V)
    refine hv (legwiseMk_injective p V g ?_)
    refine (mono_iff_injective (legwiseFusionRetraction p hζ V)).mp inferInstance ?_
    rw [map_zero (legwiseMk p V g)]
    exact (legwiseFusionRetraction_hom_mk_eq_zero p hζ V (by simpa using hg) v).trans
      (map_zero _).symm
  · have := (mono_iff_injective _).mpr (legwiseFusion_app_injective p hζ V)
    have := (epi_iff_surjective _).mpr (legwiseFusion_app_surjective p ζ V h)
    exact isIso_of_mono_of_epi _

/-- **The rank of the other lifts.** The complement of the summand in which fused legs have the same
lift has rank `([L : P]^|I| - [L : P]^|J|) · rank V`. -/
theorem finrank_ker_legwiseFusionRetraction {k : Type u} [Field k] [Fintype I] [Fintype J]
    [P.FiniteIndex] (V : Rep.{w} k (I → Q)) :
    Module.finrank k (LinearMap.ker (legwiseFusionRetraction p hζ V).hom.toLinearMap) =
      (P.index ^ Fintype.card I - P.index ^ Fintype.card J) * Module.finrank k V := by
  have hsurj : Function.Surjective (legwiseFusionRetraction p hζ V).hom :=
    Function.RightInverse.surjective (g := ((legwiseFusion k p ζ).app V).hom) fun x ↦
      congr($(legwiseFusion_app_legwiseFusionRetraction p hζ V).hom x)
  by_cases hV : FiniteDimensional k V
  · have : FiniteDimensional k
        ((legwiseInd k p I ⋙ resFunctor (funLeftMonoidHom L ζ)).obj V) :=
      Representation.finite_indV (V.ρ.comp (legwiseHom p I))
    have h := LinearMap.finrank_range_add_finrank_ker
      (legwiseFusionRetraction p hζ V).hom.toLinearMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h
    have hJ := finrank_legwiseInd p ((resFunctor (funLeftMonoidHom Q ζ)).obj V)
    have hI := finrank_legwiseInd p V
    rw [Nat.sub_mul]
    exact Nat.eq_sub_of_add_eq' ((congrArg (· + _) hJ.symm).trans (h.trans hI))
  · rw [Module.finrank_of_not_finite hV, mul_zero]
    by_cases hg : ∀ g : I → L, ∃ l : J → L, ∀ i, g i * (l (ζ i))⁻¹ ∈ P
    · have hs := legwiseFusion_app_surjective p ζ V (forall_exists_lift_iff.mp hg)
      have hli : Function.LeftInverse (legwiseFusionRetraction p hζ V).hom
          ((legwiseFusion k p ζ).app V).hom := fun x ↦
        congr($(legwiseFusion_app_legwiseFusionRetraction p hζ V).hom x)
      have hinj : Function.Injective (legwiseFusionRetraction p hζ V).hom :=
        (hli.rightInverse_of_surjective hs).injective
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
    · obtain ⟨g, hg⟩ := not_forall.mp hg
      refine Module.finrank_of_not_finite fun hfin ↦ hV ?_
      let F : V →ₗ[k] LinearMap.ker (legwiseFusionRetraction p hζ V).hom.toLinearMap :=
        (legwiseMk p V g).codRestrict _ fun v ↦
          LinearMap.mem_ker.mpr (legwiseFusionRetraction_hom_mk_eq_zero p hζ V hg v)
      exact FiniteDimensional.of_injective F fun v v' h ↦
        legwiseMk_injective p V g (congrArg Subtype.val h)

end Fusion

section Top

variable (p : (⊤ : Subgroup L) →* Q) (V : Rep.{max u v t w} k (I → Q))

/-- For `P = L`, the identity of `V` is equivariant for `L^I`. -/
private theorem legwiseIndTop_aux (x : legwiseSubgroup (⊤ : Subgroup L) I) :
    LinearMap.id ∘ₗ (V.ρ.comp (legwiseHom p I)) x =
      (V.ρ.comp ((p.comp Subgroup.topEquiv.symm.toMonoidHom).compLeft I))
        ((legwiseSubgroup ⊤ I).subtype x) ∘ₗ LinearMap.id := by
  have h : legwiseHom p I x = (p.comp Subgroup.topEquiv.symm.toMonoidHom).compLeft I
      ((legwiseSubgroup ⊤ I).subtype x) := funext fun i ↦ legwiseHom_apply p x i
  rw [MonoidHom.comp_apply, h]
  rfl

/-- The components of `Rep.legwiseIndTopIso`. -/
private noncomputable def legwiseIndTopHom :
    (legwiseInd k p I).obj V ⟶
      (resFunctor ((p.comp Subgroup.topEquiv.symm.toMonoidHom).compLeft I)).obj V :=
  ofHom ⟨IndV.lift _ _ (legwiseIndTop_aux p V), IndV.lift_comp_ind _ _ (legwiseIndTop_aux p V)⟩

private theorem legwiseIndTopHom_mk (l : I → L) (v : V) :
    (legwiseIndTopHom p V).hom (legwiseMk p V l v) =
      V.ρ (fun i ↦ p ⟨l i, Subgroup.mem_top _⟩)⁻¹ v := by
  refine (IndV.lift_mk _ _ (legwiseIndTop_aux p V) l v).trans ?_
  rw [MonoidHom.comp_apply, map_inv]
  rfl

private theorem isIso_legwiseIndTopHom : IsIso (legwiseIndTopHom p V) := by
  have hinj : Function.LeftInverse (legwiseMk p V 1) (legwiseIndTopHom p V).hom := by
    refine LinearMap.congr_fun (f := legwiseMk p V 1 ∘ₗ (legwiseIndTopHom p V).hom.toLinearMap)
      (g := LinearMap.id) (IndV.hom_ext _ _ fun l ↦ LinearMap.ext fun v ↦ ?_)
    refine (congrArg (legwiseMk p V 1) (legwiseIndTopHom_mk p V l v)).trans ?_
    let x : legwiseSubgroup (⊤ : Subgroup L) I := ⟨l, fun i _ ↦ Subgroup.mem_top _⟩
    have h := IndV.mk_one_apply_eq_mk_inv (legwiseSubgroup ⊤ I).subtype
      (V.ρ.comp (legwiseHom p I)) x⁻¹ v
    rw [← map_inv, inv_inv] at h
    have hx : legwiseHom p I x = fun i ↦ p ⟨l i, Subgroup.mem_top _⟩ :=
      funext fun i ↦ legwiseHom_apply p x i
    rwa [MonoidHom.comp_apply, (legwiseHom p I).map_inv, hx] at h
  have hsurj : Function.Surjective (legwiseIndTopHom p V).hom := fun v ↦
    ⟨legwiseMk p V 1 v, (legwiseIndTopHom_mk p V 1 v).trans (by
      have h : (fun i : I ↦ p ⟨(1 : I → L) i, Subgroup.mem_top _⟩) = 1 :=
        funext fun _ ↦ map_one p
      rw [h, inv_one, map_one]
      rfl)⟩
  have := (mono_iff_injective _).mpr hinj.injective
  have := (epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _

variable (k I) in
/-- **The case `P = L`**: legwise induction is restriction along `L^I →* Q^I`, by
`⟦l ⊗ₜ v⟧ ↦ p(l)⁻¹ v` (`Rep.legwiseIndTopIso_hom_app_hom_mk`). -/
noncomputable def legwiseIndTopIso :
    legwiseInd.{u, v, max u v t w, t} k p I ≅
      resFunctor ((p.comp Subgroup.topEquiv.symm.toMonoidHom).compLeft I) :=
  haveI := isIso_legwiseIndTopHom.{u, v, w, t} (k := k) (I := I) p
  NatIso.ofComponents (fun V ↦ asIso (legwiseIndTopHom p V)) fun {V W} φ ↦ by
    refine legwiseInd_hom_ext p fun l v ↦ ?_
    -- Composition in `Rep` is sealed, so both sides are restated on the generator `⟦l ⊗ₜ v⟧`.
    change (legwiseIndTopHom p W).hom (((legwiseInd k p I).map φ).hom (legwiseMk p V l v)) =
      φ.hom ((legwiseIndTopHom p V).hom (legwiseMk p V l v))
    rw [legwiseInd_map_hom_mk p φ l v]
    refine (legwiseIndTopHom_mk p W l _).trans (Eq.trans ?_
      (congrArg φ.hom (legwiseIndTopHom_mk p V l v)).symm)
    exact (hom_comm_apply φ _ v).symm

/-- The isomorphism `Rep.legwiseIndTopIso` on generators: `⟦l ⊗ₜ v⟧ ↦ p(l)⁻¹ v`. -/
theorem legwiseIndTopIso_hom_app_hom_mk (l : I → L) (v : V) :
    ((legwiseIndTopIso.{u, v, w, t} k I p).hom.app V).hom (legwiseMk p V l v) =
      V.ρ (fun i ↦ p ⟨l i, Subgroup.mem_top _⟩)⁻¹ v :=
  legwiseIndTopHom_mk p V l v

end Top

section SemidirectProduct

variable {N N' W : Type v} [Group N] [Group N'] [Group W] {φ : W →* MulAut N} {H : Subgroup W}
  {ψ : H →* MulAut N'} (q : N →* N') (hq : ∀ (h : H) (n : N), q (φ h n) = ψ h (q n))

/-- Let `W` act on `N` and `H ≤ W` on `N'`, and let `q : N →* N'` be `H`-equivariant. A
representation `V` of `(N' ⋊ H)^I`, inflated to `(N ⋊ H)^I` and induced up to `(N ⋊ W)^I`, has rank
`[W : H]^|I| · rank V`. -/
theorem finrank_legwiseInd_comapRightHomMap {k : Type u} [Field k] [Fintype I] [H.FiniteIndex]
    (V : Rep.{w} k (I → N' ⋊[ψ] H)) :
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
  let x : legwiseSubgroup (H.comap (SemidirectProduct.rightHom : N ⋊[φ] W →* W)) I :=
    ⟨fun i ↦ SemidirectProduct.inl (φ (g i) (n i)), fun _ _ ↦ by simp⟩
  have h := indV_mk_apply_eq_ind (legwiseSubgroup _ I).subtype
    (V.ρ.comp (legwiseHom (SemidirectProduct.comapRightHomMap q hq) I)) x
    (fun i ↦ SemidirectProduct.inr (g i)) v
  have hx : legwiseHom (SemidirectProduct.comapRightHomMap q hq) I x =
      fun i ↦ SemidirectProduct.inl (q (φ (g i) (n i))) :=
    funext fun i ↦ SemidirectProduct.ext (by simp [x]) (Subtype.ext (by simp [x]))
  have hs : (fun i ↦ (SemidirectProduct.inr (g i) : N ⋊[φ] W))⁻¹ *
      (legwiseSubgroup _ I).subtype x * (fun i ↦ SemidirectProduct.inr (g i)) =
        fun i ↦ SemidirectProduct.inl (n i) :=
    funext fun i ↦ by simp [x, SemidirectProduct.inl_aut, mul_assoc]
  rw [hs, MonoidHom.comp_apply, hx] at h
  exact h.symm

end SemidirectProduct

end Rep
