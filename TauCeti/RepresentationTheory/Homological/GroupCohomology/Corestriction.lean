/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Codex
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.RepresentationTheory.FiniteIndex
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Shapiro
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Corestriction in group cohomology

Let `S` be a subgroup of finite index in a group `G` and `A` a `G`-representation. The
**corestriction** (or transfer) is the map

`cor : Hⁿ(S, Res_S A) ⟶ Hⁿ(G, A)`

in every degree `n`, going the opposite way to restriction. It is defined through Shapiro's lemma
as the composite

`Hⁿ(S, Res_S A) ≅ Hⁿ(G, Coind_S^G Res_S A) ⟶ Hⁿ(G, A)`

of the inverse of Mathlib's Shapiro isomorphism `groupCohomology.coindIso` and the map induced by
the trace `Coind_S^G Res_S A ⟶ A`, `f ↦ ∑ g⁻¹ • f g` over representatives of the right cosets of
`S`, which is the counit of the finite-index adjunction `Rep.coindResAdjunction`. The finiteness of
the index is used only for the trace.

The basic properties are proved here in every degree: corestriction is natural in the
coefficients, and corestriction after restriction is multiplication by the index,
`cor ∘ res = [G : S]`. The latter is obtained by identifying Shapiro's isomorphism with
restriction followed by evaluation at `1`
(`TauCeti.groupCohomology.coindIso_hom`): restriction then becomes the map induced by the unit
`A ⟶ Coind_S^G Res_S A`, and the unit followed by the trace is `[G : S]`. Corestriction is also
natural in the group, for homomorphisms `f : G' →* G` inducing a bijection of the cosets of
`f⁻¹(S)` onto those of `S`, such as isomorphisms. Finally, corestriction is transitive along a
tower `A ↪ B ↪ C` of embeddings with images of finite index.

Corestriction is the map along which cohomological invariants are pushed from a subgroup to the
whole group; in class field theory it is the cohomological counterpart of the norm, and the
normalization `cor ∘ res = [G : S]` is what relates the invariants of a layer to those of its
restrictions.

## Main definitions

* `TauCeti.groupCohomology.corestrictionNatTrans k S n`: corestriction, as a natural
  transformation from `A ↦ Hⁿ(S, Res_S A)` to `A ↦ Hⁿ(G, A)`.
* `TauCeti.groupCohomology.corestriction S A n`: its component at `A`.

## Main results

* `TauCeti.groupCohomology.coindIso_hom_comp_corestriction`: read through Shapiro's isomorphism,
  corestriction is the map induced by the trace.
* `TauCeti.groupCohomology.map_comp_corestriction`: corestriction is natural in the coefficients.
* `TauCeti.groupCohomology.map_comp_corestriction_of_surjective_quotient`: corestriction is
  natural for compatible pairs `(f, φ)` such that `f : G' →* G` induces a bijection of the cosets
  of `f⁻¹(S)` onto those of `S`.
* `TauCeti.groupCohomology.map_subtype_id_comp_corestriction`: corestriction after restriction is
  multiplication by `[G : S]`.
* `TauCeti.groupCohomology.index_nsmul_eq_zero_of_map_eq_zero`: a class whose restriction to `S`
  vanishes is killed by `[G : S]`.
* `TauCeti.groupCohomology.eq_zero_of_nsmul_eq_zero_of_map_eq_zero`,
  `TauCeti.groupCohomology.map_subtype_injective_of_bijective_nsmul`,
  `TauCeti.groupCohomology.map_subtype_injective_of_coprime`, and
  `TauCeti.groupCohomology.map_subtype_injective_of_coprime_natCard`: injectivity of restriction
  when `[G : S]` acts bijectively on `A` or is prime to an annihilator (or `Nat.card A`).
* `groupCohomology.natCard_nsmul_eq_zero`: positive-degree cohomology of a group is killed by
  `Nat.card G`.
* `groupCohomology.subsingleton_of_isUnit_natCard`: positive-degree cohomology of a group
  vanishes when `Nat.card G` is a unit of the coefficient ring.
* `groupCohomology.subsingleton_of_bijective_nsmul`: positive-degree cohomology of a group
  vanishes when multiplication by `Nat.card G` is bijective on the coefficients.
* `groupCohomology.isIso_δ_of_bijective_nsmul`: the connecting homomorphisms of a short exact
  sequence are isomorphisms in positive degree when multiplication by `Nat.card G` is
  bijective on the middle term.
* `groupCohomology.zmultiples_map_subtype_eq_top`: a class of full `p`-order restricts to a
  generator on a `p`-subgroup whose cohomology has the order of the subgroup.
* `TauCeti.groupCohomology.corestriction_trans`: corestriction from `A` to `B` followed by
  corestriction from `B` to `C` is corestriction from `A` to `C`.

* `TauCeti.groupCohomology.δ_comp_corestriction`: corestriction commutes with the connecting
  maps in every ordinary cohomological degree.
* `Rep.H0Iso_inv_comp_corestriction_comp_H0Iso_hom`: degree-zero corestriction is the relative
  norm on invariants under the canonical ordinary degree-zero comparison.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter III, §9.
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  der mathematischen Wissenschaften 323, Springer (2008), Chapter I, §5.
-/

public section

open CategoryTheory Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable (k : Type u) {G : Type u} [CommRing k] [Group G] (S : Subgroup G) [S.FiniteIndex]

open scoped Classical in
/-- The composite of the inverse of Shapiro's isomorphism with the map induced by the trace, for a
single representation. This is the component of `corestrictionNatTrans`. -/
private noncomputable def corestrictionApp (A : Rep.{u} k G) (n : ℕ) :
    groupCohomology (res S.subtype A) n ⟶ groupCohomology A n :=
  (coindIso (res S.subtype A) n).inv ≫
    map (MonoidHom.id G) ((coindResAdjunction.{u, u, u} k S).counit.app A) n

variable {k}

private theorem map_comp_corestrictionApp {A B : Rep.{u} k G} (φ : A ⟶ B) (n : ℕ) :
    map (MonoidHom.id S) ((resFunctor S.subtype).map φ) n ≫ corestrictionApp k S B n =
      corestrictionApp k S A n ≫ map (MonoidHom.id G) φ n := by
  classical
  have hinv : map (MonoidHom.id S) ((resFunctor S.subtype).map φ) n ≫
      (coindIso (res S.subtype B) n).inv = (coindIso (res S.subtype A) n).inv ≫
        map (MonoidHom.id G) ((coindFunctor k S.subtype).map ((resFunctor S.subtype).map φ)) n := by
    rw [Iso.comp_inv_eq, Category.assoc, coindIso_hom_naturality, Iso.inv_hom_id_assoc]
  rw [corestrictionApp, corestrictionApp, ← Category.assoc, hinv, Category.assoc, Category.assoc,
    ← map_id_comp, ← map_id_comp]
  exact congrArg _ (congrArg (map (MonoidHom.id G) · n)
    ((coindResAdjunction.{u, u, u} k S).counit.naturality φ))

variable (k)

/-- **Corestriction in group cohomology**, natural in the coefficients: for a finite-index subgroup
`S ≤ G`, the map `Hⁿ(S, Res_S A) ⟶ Hⁿ(G, A)` obtained from Shapiro's isomorphism
`Hⁿ(S, Res_S A) ≅ Hⁿ(G, Coind_S^G Res_S A)` and the trace `Coind_S^G Res_S A ⟶ A`. -/
noncomputable def corestrictionNatTrans (n : ℕ) :
    resFunctor.{u} S.subtype ⋙ functor k S n ⟶ functor k G n where
  app A := corestrictionApp k S A n
  naturality _ _ φ := map_comp_corestrictionApp S φ n

variable {k}

/-- **Corestriction** `Hⁿ(S, Res_S A) ⟶ Hⁿ(G, A)` along a finite-index subgroup `S ≤ G`. -/
noncomputable def corestriction (A : Rep.{u} k G) (n : ℕ) :
    groupCohomology (res S.subtype A) n ⟶ groupCohomology A n :=
  (corestrictionNatTrans k S n).app A

/-- The component at `A` of the corestriction natural transformation is `corestriction S A n`. -/
@[simp]
theorem corestrictionNatTrans_app (A : Rep.{u} k G) (n : ℕ) :
    (corestrictionNatTrans k S n).app A = corestriction S A n := (rfl)

open scoped Classical in
/-- **Corestriction through Shapiro's lemma.** Precomposed with Shapiro's isomorphism
`Hⁿ(G, Coind_S^G Res_S A) ≅ Hⁿ(S, Res_S A)`, corestriction is the map induced by the trace
`Coind_S^G Res_S A ⟶ A`, the counit of `Rep.coindResAdjunction`. -/
theorem coindIso_hom_comp_corestriction (A : Rep.{u} k G) (n : ℕ) :
    (coindIso (res S.subtype A) n).hom ≫ corestriction S A n =
      map (MonoidHom.id G) ((coindResAdjunction.{u, u, u} k S).counit.app A) n :=
  Iso.hom_inv_id_assoc _ _

/-- **Corestriction is natural in the coefficients.** -/
@[reassoc, elementwise]
theorem map_comp_corestriction {A B : Rep.{u} k G} (φ : A ⟶ B) (n : ℕ) :
    map (MonoidHom.id S) ((resFunctor S.subtype).map φ) n ≫ corestriction S B n =
      corestriction S A n ≫ map (MonoidHom.id G) φ n :=
  map_comp_corestrictionApp S φ n

/-- **Corestriction after restriction is multiplication by the index**: for a finite-index
subgroup `S ≤ G`, the composite `Hⁿ(G, A) ⟶ Hⁿ(S, Res_S A) ⟶ Hⁿ(G, A)` of restriction and
corestriction is `[G : S]` times the identity, in every degree `n`. -/
@[reassoc, elementwise]
theorem map_subtype_id_comp_corestriction (A : Rep.{u} k G) (n : ℕ) :
    map S.subtype (𝟙 (res S.subtype A)) n ≫ corestriction S A n = S.index • 𝟙 _ := by
  classical
  -- The functor `Hⁿ(G, -)` is the composite of two additive functors.
  have hsmul : map (MonoidHom.id G) (S.index • 𝟙 A) n =
      (HomologicalComplex.homologyFunctor _ _ n).map ((cochainsFunctor k G).map (S.index • 𝟙 A)) :=
    rfl
  rw [← map_unit_comp_coindIso_hom, Category.assoc, coindIso_hom_comp_corestriction, ← map_id_comp,
    TauCeti.Rep.resCoindAdjunction_unit_app_comp_coindResAdjunction_counit_app, hsmul,
    CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_nsmul,
      CategoryTheory.Functor.map_id]
  exact congrArg (S.index • ·) (CategoryTheory.Functor.map_id _ _)

omit [S.FiniteIndex] in
/-- A class in `Hⁿ(G, A)` whose restriction to the subgroup `S` vanishes is killed by the index of
`S` (when `S` has infinite index, `S.index = 0` and the statement is trivial). -/
theorem index_nsmul_eq_zero_of_map_eq_zero {A : Rep.{u} k G} {n : ℕ} {x : groupCohomology A n}
    (h : map S.subtype (𝟙 (res S.subtype A)) n x = 0) : S.index • x = 0 := by
  by_cases hS : S.FiniteIndex
  · rw [← map_subtype_id_comp_corestriction_apply S A n x, h, map_zero]
  · rw [S.not_finiteIndex_iff.1 hS, zero_smul]

omit [S.FiniteIndex] in
/-- An element of `Hⁿ(G, A)` annihilated by `m : ℕ` prime to `[G : S]` whose restriction to `S`
vanishes is zero. -/
theorem eq_zero_of_nsmul_eq_zero_of_map_eq_zero {A : Rep.{u} k G} {n m : ℕ}
    (hcop : Nat.Coprime S.index m) {x : groupCohomology A n} (hx : m • x = 0)
    (h : map S.subtype (𝟙 (res S.subtype A)) n x = 0) : x = 0 :=
  (nsmul_eq_zero_iff_of_coprime hcop).1 ⟨index_nsmul_eq_zero_of_map_eq_zero S h, hx⟩

omit [S.FiniteIndex] in
/-- Restriction `Hⁿ(G, A) ⟶ Hⁿ(S, Res_S A)` is injective in every degree `n` when multiplication
by `[G : S]` is bijective on `A`. -/
theorem map_subtype_injective_of_bijective_nsmul {A : Rep.{u} k G}
    (hA : Function.Bijective fun a : A ↦ S.index • a) (n : ℕ) :
    Function.Injective (map S.subtype (𝟙 (res S.subtype A)) n) :=
  (injective_iff_map_eq_zero _).2 fun _ hx ↦
    (nsmul_bijective hA n).1 ((index_nsmul_eq_zero_of_map_eq_zero S hx).trans (nsmul_zero _).symm)

omit [S.FiniteIndex] in
/-- Restriction `Hⁿ(G, A) ⟶ Hⁿ(S, Res_S A)` is injective in every degree `n` when `A` is
annihilated by a natural number `m` prime to `[G : S]`. -/
theorem map_subtype_injective_of_coprime {A : Rep.{u} k G} {m : ℕ}
    (hA : ∀ a : A, m • a = 0) (hcop : Nat.Coprime S.index m) (n : ℕ) :
    Function.Injective (map S.subtype (𝟙 (res S.subtype A)) n) :=
  (injective_iff_map_eq_zero _).2 fun x hx ↦
    eq_zero_of_nsmul_eq_zero_of_map_eq_zero S hcop
      (nsmul_eq_zero_of_forall_nsmul_eq_zero hA x) hx

omit [S.FiniteIndex] in
/-- Restriction `Hⁿ(G, A) ⟶ Hⁿ(S, Res_S A)` is injective in every degree `n` when `[G : S]` is
prime to `Nat.card A`. -/
theorem map_subtype_injective_of_coprime_natCard {A : Rep.{u} k G}
    (hcop : Nat.Coprime S.index (Nat.card A)) (n : ℕ) :
    Function.Injective (map S.subtype (𝟙 (res S.subtype A)) n) :=
  map_subtype_injective_of_coprime S (fun _ ↦ card_nsmul_eq_zero') hcop n

omit [S.FiniteIndex] in
/-- Restriction `Hⁿ(G, A) ⟶ Hⁿ(S, Res_S A)` is injective in every degree `n` when the underlying
additive group of `A` is a `p`-group (possibly infinite) and `p` is coprime to `[G : S]`. -/
theorem map_subtype_injective_of_isAddPGroup {p : ℕ} {A : Rep.{u} k G}
    (hA : IsAddPGroup p A) (hcop : p.Coprime S.index) (n : ℕ) :
    Function.Injective (map S.subtype (𝟙 (res S.subtype A)) n) :=
  map_subtype_injective_of_bijective_nsmul S (hA.nsmulEquiv hcop).bijective n

/-- Corestriction from a finite-index subgroup commutes with the connecting maps of
any short exact sequence of representations, in every ordinary cohomological degree. -/
@[reassoc]
theorem δ_comp_corestriction {X : ShortComplex (Rep k G)} (hX : X.ShortExact)
    (i j : ℕ) (hij : i + 1 = j) :
    δ ((Rep.shortExact_res S.subtype).2 hX) i j hij ≫ corestriction S X.X₁ j =
      corestriction S X.X₃ i ≫ δ hX i j hij := by
  classical
  let hRes := (Rep.shortExact_res S.subtype).2 hX
  have hSh := δ_comp_coindIso_hom S hRes i j hij
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₃] at hSh
  rw [← cancel_epi (groupCohomology.coindIso (res S.subtype X.X₃) i).hom,
    ← reassoc_of% hSh, coindIso_hom_comp_corestriction,
    reassoc_of% (coindIso_hom_comp_corestriction S X.X₃ i)]
  exact _root_.groupCohomology.δ_naturality (hRes.map_of_exact (coindFunctor k S.subtype)) hX
    { τ₁ := (coindResAdjunction k S).counit.app X.X₁
      τ₂ := (coindResAdjunction k S).counit.app X.X₂
      τ₃ := (coindResAdjunction k S).counit.app X.X₃
      comm₁₂ := ((coindResAdjunction k S).counit.naturality X.f).symm
      comm₂₃ := ((coindResAdjunction k S).counit.naturality X.g).symm } i j hij

/-! ### Naturality in the group -/

section Naturality

variable {S} {G' : Type u} [Group G'] {S' : Subgroup G'} {f : G' →* G} {f' : S' →* S}
  {A : Rep.{u} k G} {A' : Rep.{u} k G'}

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

omit [S.FiniteIndex] in
/-- For a compatible pair `(f, φ)` and a homomorphism `f' : S' →* S` lying over `f`, the map
`Res_f Coind_S^G Res_S A ⟶ Coind_{S'}^{G'} Res_{S'} A'`, `F ↦ (x ↦ φ (F (f x)))`. Shapiro's
isomorphisms carry the map it induces on cohomology to the map of the pair `(f', φ)`
(`coindIso_hom_comp_map`). -/
private noncomputable def coindPullback (hf' : ∀ x, (f' x : G) = f x) (φ : res f A ⟶ A') :
    res f (coind S.subtype (res S.subtype A)) ⟶ coind S'.subtype (res S'.subtype A') :=
  Rep.ofHom
    { toFun F := ⟨fun x ↦ φ.hom (F.val (f x)), fun s x ↦ by
        have hF := F.property (f' s) (f x)
        simp only [Subgroup.coe_subtype, res_obj_ρ, MonoidHom.coe_comp, Function.comp_apply,
          hf'] at hF ⊢
        rw [map_mul, hF]
        exact Rep.hom_comm_apply φ s _⟩
      map_add' F F' := by
        ext x
        simp
      map_smul' c F := by
        ext x
        simp
      isIntertwining' y := by
        ext F x
        simp }

omit [S.FiniteIndex] in
private theorem coindPullback_hom_apply (hf' : ∀ x, (f' x : G) = f x) (φ : res f A ⟶ A')
    (F : coind S.subtype (res S.subtype A)) (x : G') :
    ((coindPullback hf' φ).hom F).val x = φ.hom (F.val (f x)) :=
  (rfl)

omit [S.FiniteIndex] in
/-- Shapiro's isomorphisms intertwine the map of the pair `(f', φ')` with the map induced by
`coindPullback`. -/
private theorem coindIso_hom_comp_map (hf' : ∀ x, (f' x : G) = f x) (φ : res f A ⟶ A')
    (φ' : res f' (res S.subtype A) ⟶ res S'.subtype A')
    (hφ : φ'.hom.toLinearMap = φ.hom.toLinearMap) (n : ℕ) :
    (groupCohomology.coindIso (res S.subtype A) n).hom ≫ map f' φ' n =
      map f (coindPullback hf' φ) n ≫ (groupCohomology.coindIso (res S'.subtype A') n).hom := by
  rw [coindIso_hom, coindIso_hom, ← map_comp, ← map_comp]
  refine map_congr (MonoidHom.ext fun x ↦ hf' x) ?_ n
  ext F
  simp only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, LinearMap.comp_apply,
    Representation.IntertwiningMap.toLinearMap_apply]
  -- Both sides evaluate at `1`.
  have h₁ := resCoindAdjunction_counit_app_hom_apply S.subtype (res S.subtype A) F
  have h₂ := resCoindAdjunction_counit_app_hom_apply S'.subtype (res S'.subtype A')
    ((coindPullback hf' φ).hom F)
  rw [h₁, h₂, coindPullback_hom_apply, map_one]
  exact LinearMap.congr_fun hφ _

open scoped Classical in
/-- When `f` induces a bijection of the right cosets of `S'` onto those of `S`, `coindPullback`
followed by the trace for `S'` is the trace for `S` followed by `φ`. -/
private theorem coindPullback_comp_counit [S'.FiniteIndex] (hf' : ∀ x, (f' x : G) = f x)
    (hS : S.comap f ≤ S') (hsurj : Function.Surjective fun x : G' ↦ (f x : G ⧸ S))
    (φ : res f A ⟶ A') :
    coindPullback hf' φ ≫ (coindResAdjunction k S').counit.app A' =
      (resFunctor f).map ((coindResAdjunction k S).counit.app A) ≫ φ := by
  ext F
  simp only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, LinearMap.comp_apply,
    Representation.IntertwiningMap.toLinearMap_apply]
  have h₁ := Subgroup.coindResAdjunction_counit_app_hom_apply S A F
  have h₂ := Subgroup.coindResAdjunction_counit_app_hom_apply S' A' ((coindPullback hf' φ).hom F)
  have hΨ (x : G') : ((coindPullback hf' φ).hom F).val x = φ.hom (F.val (f x)) :=
    coindPullback_hom_apply hf' φ F x
  rw [h₁, h₂, map_sum]
  simp only [hΨ]
  -- The summand `y ↦ y⁻¹ • F y` of the trace depends only on the right coset `S y`.
  have hT (y y' : G) (h : QuotientGroup.rightRel S y y') :
      A.ρ y⁻¹ (F.val y) = A.ρ y'⁻¹ (F.val y') := by
    rw [QuotientGroup.rightRel_apply] at h
    have hF := F.property ⟨y' * y⁻¹, h⟩ y
    simp only [Subgroup.coe_subtype, res_obj_ρ, inv_mul_cancel_right] at hF
    rw [hF, ← mul_apply_eq_comp, MonoidHom.comp_apply, Subgroup.coe_subtype, ← map_mul]
    congr 2
    group
  -- `f` induces a bijection of the right cosets of `S'` onto those of `S`.
  let e : Quotient (QuotientGroup.rightRel S') → Quotient (QuotientGroup.rightRel S) :=
    Quotient.map' f fun a b h ↦ by
      rw [QuotientGroup.rightRel_apply] at h ⊢
      rw [← map_inv, ← map_mul, ← hf' ⟨_, h⟩]
      exact (f' ⟨_, h⟩).property
  have he : Function.Bijective e := by
    refine ⟨fun q₁ q₂ h ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := Quotient.mk''_surjective q₁
      obtain ⟨b, rfl⟩ := Quotient.mk''_surjective q₂
      refine Quotient.sound' ?_
      have h' := Quotient.exact' h
      rw [QuotientGroup.rightRel_apply] at h' ⊢
      refine hS ?_
      rw [Subgroup.mem_comap, map_mul, map_inv]
      exact h'
    · obtain ⟨g, rfl⟩ := Quotient.mk''_surjective q
      obtain ⟨x, hx⟩ := hsurj ((g⁻¹ : G) : G ⧸ S)
      refine ⟨Quotient.mk'' x⁻¹, Quotient.sound' ?_⟩
      rw [QuotientGroup.rightRel_apply, map_inv, inv_inv]
      simpa [mul_inv_rev] using inv_mem (QuotientGroup.eq.1 hx)
  refine Fintype.sum_bijective e he _ _ fun q ↦ ?_
  have heq : e q = Quotient.mk'' (f q.out) := by
    conv_lhs => rw [← Quotient.out_eq' q]
    rfl
  have hq : QuotientGroup.rightRel S (f q.out) (e q).out :=
    Quotient.exact' (heq.symm.trans (Quotient.out_eq' (e q)).symm)
  rw [← hT _ _ hq, ← map_inv]
  exact (Rep.hom_comm_apply φ q.out⁻¹ _).symm

/-- **Corestriction is natural in the group.** Let `f : G' →* G` be a homomorphism, `S ≤ G` a
subgroup of finite index and `S' ≤ G'` a subgroup with `f⁻¹(S) ≤ S'`, such that `f` induces a
surjection `G' → G ⧸ S`. Let `f' : S' →* S` agree with `f`, so that `S' = f⁻¹(S)` and `f` induces
a bijection of the cosets of `S'` onto those of `S`. Let `φ : Res_f A ⟶ A'` be a compatible
coefficient map and `φ'` the same linear map, seen as a compatible coefficient map for `f'`. Then
corestriction commutes with the maps of the pairs `(f', φ')` and `(f, φ)`, in every degree:

`cor_{S'} ∘ (f', φ')^* = (f, φ)^* ∘ cor_S : Hⁿ(S, Res_S A) ⟶ Hⁿ(G', A')`.

The hypotheses hold for an isomorphism `f`, such as conjugation by an element of an ambient group
(`Subgroup.groupCohomologyConj_comp_corestriction`), for a surjection `f`, such as the quotient map
of inflation, and for the inclusion of a subgroup `K` with `K S = G`. The homomorphism `f'` and the
map `φ'` are taken as hypotheses on their values, so that the statement applies to any
presentation of them. -/
@[reassoc]
theorem map_comp_corestriction_of_surjective_quotient [S'.FiniteIndex]
    (hf' : ∀ x, (f' x : G) = f x) (hS : S.comap f ≤ S')
    (hsurj : Function.Surjective fun x : G' ↦ (f x : G ⧸ S)) (φ : res f A ⟶ A')
    (φ' : res f' (res S.subtype A) ⟶ res S'.subtype A')
    (hφ : φ'.hom.toLinearMap = φ.hom.toLinearMap) (n : ℕ) :
    map f' φ' n ≫ corestriction S' A' n = corestriction S A n ≫ map f φ n := by
  classical
  -- Precompose with Shapiro's isomorphism for `S`, which turns both corestrictions into traces.
  rw [← cancel_epi (groupCohomology.coindIso (res S.subtype A) n).hom,
    reassoc_of% (coindIso_hom_comp_corestriction S A n),
    reassoc_of% (coindIso_hom_comp_map hf' φ φ' hφ n), coindIso_hom_comp_corestriction,
    ← map_comp, ← map_comp]
  refine map_congr (MonoidHom.ext fun x ↦ rfl) ?_ n
  have h := congrArg (fun ψ ↦ ψ.hom.toLinearMap) (coindPullback_comp_counit hf' hS hsurj φ)
  simpa only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap] using h

end Naturality

/-! ### Transitivity -/

section Transitivity

variable {A B C : Type u} [Group A] [Group B] [Group C] (φ₁ : A →* B) (φ₂ : B →* C)
  (M : Rep.{u} k C)

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- The `C`-representation `Coind_{A}^{C} Res_{A} M` along `φ₂.comp φ₁`, realized on the range. -/
private noncomputable abbrev coindComp : Rep k C :=
  coind (φ₂.comp φ₁).range.subtype (res (φ₂.comp φ₁).range.subtype M)

/-- Evaluation at `1`, the counit of restriction–coinduction along `(φ₂.comp φ₁).range`, read on
`φ₁.range`. -/
private noncomputable def evalOne : res φ₁.range.subtype (res φ₂ (coindComp φ₁ φ₂ M)) ⟶
    res φ₁.range.subtype (res φ₂ M) :=
  (resFunctor (MonoidHom.rangeCompHom φ₁ φ₂)).map
    ((resCoindAdjunction k (φ₂.comp φ₁).range.subtype).counit.app
      (res (φ₂.comp φ₁).range.subtype M))

/-- Restriction of functions along `φ₂`, `Res_B Coind_A^C ⟶ Coind_A^B`. -/
private noncomputable def restrictCoind : res φ₂ (coindComp φ₁ φ₂ M) ⟶
    coind φ₁.range.subtype (res φ₁.range.subtype (res φ₂ M)) :=
  (resCoindAdjunction k φ₁.range.subtype).homEquiv _ _ (evalOne φ₁ φ₂ M)

private theorem res_map_restrictCoind_comp_counit :
    (resFunctor φ₁.range.subtype).map (restrictCoind φ₁ φ₂ M) ≫
      (resCoindAdjunction k φ₁.range.subtype).counit.app _ = evalOne φ₁ φ₂ M :=
  ((resCoindAdjunction k φ₁.range.subtype).homEquiv_counit _ _ _).symm.trans
    (Equiv.symm_apply_apply _ _)

private theorem evalOne_hom_apply (f : coindComp φ₁ φ₂ M) :
    (evalOne φ₁ φ₂ M).hom f = f.val 1 :=
  rfl

private theorem restrictCoind_hom_apply_coe (f : coindComp φ₁ φ₂ M) (b : B) :
    ((restrictCoind φ₁ φ₂ M).hom f).val b = f.val (φ₂ b) := by
  have h := congrArg
    (fun g : res φ₁.range.subtype (res φ₂ (coindComp φ₁ φ₂ M)) ⟶
        res φ₁.range.subtype (res φ₂ M) =>
      g.hom ((res φ₂ (coindComp φ₁ φ₂ M)).ρ b f))
    (res_map_restrictCoind_comp_counit φ₁ φ₂ M)
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.resMap_hom_apply,
    hom_comm_apply, Rep.resCoindAdjunction_counit_app_hom_apply,
    evalOne_hom_apply] at h
  simpa only [res_obj_ρ, MonoidHom.coe_comp, Function.comp_apply, Rep.of_ρ,
    Representation.coe_coind_apply, one_mul] using h

open scoped Classical in
/-- The trace of `φ₁.range` after `restrictCoind`, a `B`-equivariant map
`Res_B Coind_A^C ⟶ Res_B M`. -/
private noncomputable def traceRestrict [φ₁.range.FiniteIndex] :
    res φ₂ (coindComp φ₁ φ₂ M) ⟶ res φ₂ M :=
  restrictCoind φ₁ φ₂ M ≫ (coindResAdjunction.{u, u, u} k φ₁.range).counit.app (res φ₂ M)

/-- `traceRestrict`, read as a map of representations of `φ₂.range`. -/
private noncomputable def traceRestrictRange [φ₁.range.FiniteIndex] :
    res φ₂.range.subtype (coindComp φ₁ φ₂ M) ⟶ res φ₂.range.subtype M :=
  Rep.ofHom ⟨(traceRestrict φ₁ φ₂ M).hom.toLinearMap, fun s => by
    obtain ⟨b, hb⟩ := s.property
    ext v
    have := hom_comm_apply (traceRestrict φ₁ φ₂ M) b v
    simp only [res_obj_ρ, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, ← hb,
      LinearMap.coe_comp] at this ⊢
    exact this⟩

private theorem traceRestrictRange_hom_apply [φ₁.range.FiniteIndex]
    (f : coindComp φ₁ φ₂ M) :
    (traceRestrictRange φ₁ φ₂ M).hom f = (traceRestrict φ₁ φ₂ M).hom f :=
  rfl

/-- The `C`-equivariant map `Coind_A^C ⟶ Coind_B^C` adjoint to `traceRestrictRange`. -/
private noncomputable def coindTrace [φ₁.range.FiniteIndex] :
    coindComp φ₁ φ₂ M ⟶ coind φ₂.range.subtype (res φ₂.range.subtype M) :=
  (resCoindAdjunction k φ₂.range.subtype).homEquiv _ _ (traceRestrictRange φ₁ φ₂ M)

private theorem res_map_coindTrace_comp_counit [φ₁.range.FiniteIndex] :
    (resFunctor φ₂.range.subtype).map (coindTrace φ₁ φ₂ M) ≫
      (resCoindAdjunction k φ₂.range.subtype).counit.app _ = traceRestrictRange φ₁ φ₂ M :=
  ((resCoindAdjunction k φ₂.range.subtype).homEquiv_counit _ _ _).symm.trans
    (Equiv.symm_apply_apply _ _)

open scoped Classical in
private theorem coindTrace_hom_apply_coe [φ₁.range.FiniteIndex] (f : coindComp φ₁ φ₂ M)
    (c : C) : ((coindTrace φ₁ φ₂ M).hom f).val c =
      ∑ q : Quotient (QuotientGroup.rightRel φ₁.range), M.ρ (φ₂ q.out)⁻¹ (f.val (φ₂ q.out * c))
          := by
  have h := congrArg
    (fun g : res φ₂.range.subtype (coindComp φ₁ φ₂ M) ⟶
        res φ₂.range.subtype M => g.hom ((coindComp φ₁ φ₂ M).ρ c f))
    (res_map_coindTrace_comp_counit φ₁ φ₂ M)
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.resMap_hom_apply,
    hom_comm_apply, Rep.resCoindAdjunction_counit_app_hom_apply,
    traceRestrictRange_hom_apply] at h
  have h' : ((coindTrace φ₁ φ₂ M).hom f).val c =
      (traceRestrict φ₁ φ₂ M).hom ((coindComp φ₁ φ₂ M).ρ c f) := by
    simpa only [Rep.of_ρ, Representation.coe_coind_apply, one_mul] using h
  rw [h', traceRestrict, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Subgroup.coindResAdjunction_counit_app_hom_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [restrictCoind_hom_apply_coe]
  simp only [res_obj_ρ, MonoidHom.coe_comp, Function.comp_apply, map_inv]
  rfl

open scoped Classical in
/-- The trace of `(φ₂.comp φ₁).range` is the trace of `φ₂.range` after `coindTrace`: the double
sum over the cosets of `φ₁.range` in `B` and of `φ₂.range` in `C` is a sum over the cosets of
`(φ₂.comp φ₁).range` in `C`. -/
private theorem coindTrace_comp_counit [φ₁.range.FiniteIndex] [φ₂.range.FiniteIndex]
    (h₂ : Function.Injective φ₂) :
    letI := MonoidHom.finiteIndex_range_comp φ₁ φ₂
    coindTrace φ₁ φ₂ M ≫ (coindResAdjunction.{u, u, u} k φ₂.range).counit.app M =
      (coindResAdjunction.{u, u, u} k (φ₂.comp φ₁).range).counit.app M := by
  let _ := MonoidHom.finiteIndex_range_comp φ₁ φ₂
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_))
  simp only [Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  rw [Subgroup.coindResAdjunction_counit_app_hom_apply,
    Subgroup.coindResAdjunction_counit_app_hom_apply]
  -- The summand `c ↦ c⁻¹ • f c` of the trace is constant on the cosets of `(φ₂.comp φ₁).range`.
  let F : C → M := fun c => M.ρ c⁻¹ (f.val c)
  have hF (x : C) :
      F x = F (Quotient.mk (QuotientGroup.rightRel (φ₂.comp φ₁).range) x).out := by
    obtain ⟨_, ⟨a, rfl⟩, hs⟩ :=
      Subgroup.exists_mul_out_eq (φ₂.comp φ₁).range x
    conv_lhs => rw [← hs]
    have := f.property ⟨(φ₂.comp φ₁) a, MonoidHom.mem_range.2 ⟨a, rfl⟩⟩
      (Quotient.mk (QuotientGroup.rightRel (φ₂.comp φ₁).range) x).out
    simp only [F, Subgroup.coe_subtype] at this ⊢
    rw [this]
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, ← _root_.mul_apply_eq_comp, ← map_mul,
      mul_inv_rev, inv_mul_cancel_right]
  calc _ = ∑ x : Quotient (QuotientGroup.rightRel φ₂.range) ×
        Quotient (QuotientGroup.rightRel φ₁.range), F (φ₂ x.2.out * x.1.out) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [coindTrace_hom_apply_coe, map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [F, ← _root_.mul_apply_eq_comp, ← map_mul, mul_inv_rev]
    _ = _ := Fintype.sum_bijective _
      (MonoidHom.mk_mul_out_bijective φ₁ φ₂ (by simp [φ₂.ker_eq_bot h₂]))
      _ _ fun _ => hF _

/-- Read on `A` through `MonoidHom.ofInjective`, Shapiro's isomorphism for `(φ₂.comp φ₁).range`
is the map induced by `restrictCoind` followed by Shapiro's isomorphism for `φ₁.range`. -/
private theorem coindIso_hom_comp_mapIso_ofInjective {φ₁ : A →* B} {φ₂ : B →* C}
    (h₁ : Function.Injective φ₁) (h₂ : Function.Injective φ₂) (n : ℕ) :
    (coindIso (res (φ₂.comp φ₁).range.subtype M) n).hom ≫
      (mapIso (B := res φ₁ (res φ₂ M)) (A := res (φ₂.comp φ₁).range.subtype M)
        (MonoidHom.ofInjective (h₂.comp h₁)) (LinearEquiv.refl k M)
        (fun _ => LinearMap.ext fun _ => rfl) n).inv ≫
      (mapIso (B := res φ₁ (res φ₂ M)) (A := res φ₁.range.subtype (res φ₂ M))
        (MonoidHom.ofInjective h₁) (LinearEquiv.refl k M)
        (fun _ => LinearMap.ext fun _ => rfl) n).hom =
      map φ₂ (restrictCoind φ₁ φ₂ M) n ≫ (coindIso (res φ₁.range.subtype (res φ₂ M)) n).hom := by
  -- The right side first: `simp` would put `(resFunctor _).map` into `resMap` form, which
  -- `res_map_restrictCoind_comp_counit` no longer matches. The left side is cheaper by `simp`.
  -- `conv_rhs` keeps `rw` from re-checking the left side after every step.
  conv_rhs => rw [coindIso_hom φ₁.range, ← map_comp, res_map_restrictCoind_comp_counit]
  simp only [coindIso_hom, mapIso_hom, mapIso_inv, ← map_comp]
  refine map_congr ?_ ?_ n
  · ext a
    exact congrArg φ₂ (MonoidHom.apply_ofInjective_symm h₁ a)
  · exact LinearMap.ext fun _ => rfl

open scoped Classical in
/-- The trace of `φ₁.range` after `restrictCoind`, read on `C` through `MonoidHom.ofInjective`, is
the map induced by `coindTrace` followed by Shapiro's isomorphism for `φ₂.range`. -/
private theorem map_restrictCoind_comp_map_counit_comp_mapIso {φ₁ : A →* B} {φ₂ : B →* C}
    [φ₁.range.FiniteIndex] (h₂ : Function.Injective φ₂) (n : ℕ) :
    map φ₂ (restrictCoind φ₁ φ₂ M) n ≫
      map (MonoidHom.id B) ((coindResAdjunction.{u, u, u} k φ₁.range).counit.app (res φ₂ M)) n ≫
      (mapIso (B := res φ₂ M) (A := res φ₂.range.subtype M) (MonoidHom.ofInjective h₂)
        (LinearEquiv.refl k M) (fun _ => LinearMap.ext fun _ => rfl) n).hom =
      map (MonoidHom.id C) (coindTrace φ₁ φ₂ M) n ≫ (coindIso (res φ₂.range.subtype M) n).hom := by
  -- The right side first, as in `coindIso_hom_comp_mapIso_ofInjective`.
  conv_rhs => rw [coindIso_hom φ₂.range, ← map_comp, res_map_coindTrace_comp_counit]
  simp only [mapIso_hom, ← map_comp]
  refine map_congr ?_ ?_ n
  · ext a
    exact MonoidHom.apply_ofInjective_symm h₂ a
  · exact LinearMap.ext fun _ => rfl

/-- **Transitivity of corestriction.** Let `φ₁ : A →* B` and `φ₂ : B →* C` be injective with
images of finite index, and let `φ₃ = φ₂.comp φ₁`. Identify each group with its image through
`MonoidHom.ofInjective`. Then corestriction from `A` to `B`, followed by corestriction from `B`
to `C`, is corestriction from `A` to `C`:

`Hⁿ(A, M) ⟶ Hⁿ(B, M) ⟶ Hⁿ(C, M)` equals `Hⁿ(A, M) ⟶ Hⁿ(C, M)`.

The composite `φ₃` is a separate argument, related to `φ₂.comp φ₁` by the equation `h`, so the
statement applies when the composite is only propositionally equal to a given homomorphism. This
is the transitivity result described in Brown, Chapter III, §9, and Neukirch--Schmidt--Wingberg,
Chapter I, §5. -/
theorem corestriction_trans {φ₁ : A →* B} {φ₂ : B →* C} {φ₃ : A →* C}
    (h₁ : Function.Injective φ₁) (h₂ : Function.Injective φ₂) (h : φ₂.comp φ₁ = φ₃)
    [φ₁.range.FiniteIndex] [φ₂.range.FiniteIndex] (M : Rep.{u} k C)
    (n : ℕ) :
    letI : φ₃.range.FiniteIndex := h ▸ MonoidHom.finiteIndex_range_comp φ₁ φ₂
    (mapIso (B := res φ₁ (res φ₂ M)) (A := res φ₁.range.subtype (res φ₂ M))
        (MonoidHom.ofInjective h₁) (LinearEquiv.refl k M)
        (fun _ => LinearMap.ext fun _ => rfl) n).hom ≫
      corestriction φ₁.range (res φ₂ M) n ≫
      (mapIso (B := res φ₂ M) (A := res φ₂.range.subtype M)
        (MonoidHom.ofInjective h₂) (LinearEquiv.refl k M)
        (fun _ => LinearMap.ext fun _ => rfl) n).hom ≫
      corestriction φ₂.range M n =
    (mapIso (B := res φ₁ (res φ₂ M)) (A := res φ₃.range.subtype M)
        (MonoidHom.ofInjective (h ▸ h₂.comp h₁ : Function.Injective φ₃)) (LinearEquiv.refl k M)
        (fun _ => by subst h; exact LinearMap.ext fun _ => rfl) n).hom ≫
      corestriction φ₃.range M n := by
  subst h
  -- Move the identification for the composite, read on `A`, to the left, and precompose with
  -- Shapiro's isomorphism for the composite.
  -- (`groupCohomology.coindIso` is qualified: `Rep.coindIso` is also in scope.)
  rw [← Iso.inv_comp_eq,
    ← cancel_epi (groupCohomology.coindIso (res (φ₂.comp φ₁).range.subtype M) n).hom,
    coindIso_hom_comp_corestriction]
  -- Pass through Shapiro for `φ₁.range`, then for `φ₂.range`, and compare the two traces.
  conv_lhs => rw [reassoc_of% coindIso_hom_comp_mapIso_ofInjective M h₁ h₂ n,
    reassoc_of% (coindIso_hom_comp_corestriction φ₁.range (res φ₂ M) n),
    reassoc_of% map_restrictCoind_comp_map_counit_comp_mapIso M h₂ n,
    coindIso_hom_comp_corestriction, ← map_id_comp, coindTrace_comp_counit φ₁ φ₂ M h₂]

end Transitivity

end TauCeti.groupCohomology

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G]

open Limits

/-- Positive-degree cohomology of a group is killed by `Nat.card G` (Milne II 1.31; when `G` is
infinite, `Nat.card G = 0` and the statement is trivial). -/
theorem natCard_nsmul_eq_zero {A : Rep k G} {n : ℕ} (x : groupCohomology A (n + 1)) :
    Nat.card G • x = 0 := by
  -- Restriction to the trivial subgroup lands in the vanishing cohomology of the trivial group.
  simpa using TauCeti.groupCohomology.index_nsmul_eq_zero_of_map_eq_zero ⊥ <|
    (ModuleCat.subsingleton_of_isZero
      (isZero_groupCohomology_succ_of_subsingleton (res (⊥ : Subgroup G).subtype A) n)).allEq _ _

/-- Positive-degree cohomology of a group vanishes when multiplication by `Nat.card G` is
bijective on the coefficients, for instance for a finite group acting on a `ℚ`-vector space
over any coefficient ring (when `G` is infinite, `Nat.card G = 0`, so bijectivity forces the
coefficients to be subsingleton). -/
theorem subsingleton_of_bijective_nsmul (A : Rep k G)
    (h : Function.Bijective fun a : A ↦ Nat.card G • a) (n : ℕ) :
    Subsingleton (groupCohomology A (n + 1)) :=
  subsingleton_of_forall_eq 0 fun x ↦
    (TauCeti.groupCohomology.nsmul_bijective h (n + 1)).1 (by simp [natCard_nsmul_eq_zero])

/-- Positive-degree cohomology of a group vanishes when `Nat.card G` is a unit of the
coefficient ring (when `G` is infinite, `Nat.card G = 0`, so `IsUnit (0 : k)` forces `k` and
hence the cohomology to be subsingleton). -/
theorem subsingleton_of_isUnit_natCard (A : Rep k G) (h : IsUnit (Nat.card G : k)) (n : ℕ) :
    Subsingleton (groupCohomology A (n + 1)) :=
  subsingleton_of_bijective_nsmul A (by
    simpa only [Units.smul_def, IsUnit.unit_spec, Nat.cast_smul_eq_nsmul] using
      (MulAction.bijective h.unit : Function.Bijective fun a : A ↦ h.unit • a)) n

/-- The connecting homomorphism `Hⁿ⁺¹(G, X₃) ⟶ Hⁿ⁺²(G, X₁)` of a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of representations of a group is an isomorphism when multiplication by
`Nat.card G` is bijective on `X₂` (when `G` is infinite, `Nat.card G = 0` forces `X₂` to be
subsingleton). -/
theorem isIso_δ_of_bijective_nsmul {X : ShortComplex (Rep k G)} (hX : X.ShortExact)
    (h : Function.Bijective fun a : X.X₂ ↦ Nat.card G • a) (n : ℕ) :
    IsIso (δ hX (n + 1) (n + 2) rfl) :=
  have := subsingleton_of_bijective_nsmul X.X₂ h
  isIso_δ_of_isZero hX (n + 1) (ModuleCat.isZero_of_subsingleton _)
    (ModuleCat.isZero_of_subsingleton _)

/-- **A class of full `p`-order restricts to a generator on a `p`-subgroup.** Let `u ∈ Hⁿ(G, A)`
have order divisible by the `p`-part of `#G`, and let `S` be a `p`-subgroup of `G` with
`#Hⁿ(S, A) = #S`. Then the restriction of `u` generates `Hⁿ(S, A)`: corestriction carries it to
`[G : S] • u`, whose order is divisible by `#S`. -/
theorem zmultiples_map_subtype_eq_top [Finite G] {p : ℕ} [Fact p.Prime] {A : Rep k G} {n : ℕ}
    {u : groupCohomology A n} (hu : p ^ padicValNat p (Nat.card G) ∣ addOrderOf u)
    {S : Subgroup G} (hS : IsPGroup p S)
    (hcard : Nat.card (groupCohomology (res S.subtype A) n) = Nat.card S) :
    AddSubgroup.zmultiples (map S.subtype (𝟙 (res S.subtype A)) n u) = ⊤ := by
  set v := map S.subtype (𝟙 (res S.subtype A)) n u
  have : Finite (groupCohomology (res S.subtype A) n) :=
    Nat.finite_of_card_ne_zero (hcard ▸ Nat.card_pos.ne')
  obtain ⟨b, hb⟩ := hS.exists_card_eq
  -- `addOrderOf v • [G : S] • u = cor (addOrderOf v • v) = 0`, so `#S ∣ addOrderOf v`.
  have hcor := TauCeti.groupCohomology.map_subtype_id_comp_corestriction_apply S A n u
  have hm : (addOrderOf v * S.index) • u = 0 := by
    rw [mul_comm, mul_nsmul, ← hcor, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  have hm0 : addOrderOf v ≠ 0 := (addOrderOf_pos v).ne'
  have hi0 : S.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hval : padicValNat p S.index + b ≤ padicValNat p (addOrderOf v * S.index) := by
    simp only [Nat.padicValNat_def] at hu ⊢
    rw [← _root_.multiplicity_dvd_iff_le (mul_ne_zero hm0 hi0)]
    refine dvd_trans ?_ ((hu.trans (addOrderOf_dvd_of_nsmul_eq_zero hm)))
    rw [← S.index_mul_card, hb,
      Nat.multiplicity_mul hi0 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
      Nat.multiplicity_prime_pow]
  simp only [Nat.padicValNat_def] at hval
  rw [Nat.multiplicity_mul hm0 hi0] at hval
  have hpb : p ^ b ∣ addOrderOf v := (_root_.multiplicity_dvd_iff_le hm0).2 (by omega)
  have hord : addOrderOf v = Nat.card (groupCohomology (res S.subtype A) n) := by
    rw [hcard, hb]
    exact Nat.dvd_antisymm (hb ▸ hcard ▸ addOrderOf_dvd_natCard v) hpb
  exact AddSubgroup.eq_top_of_card_eq _ ((Nat.card_zmultiples v).trans hord)

end groupCohomology

namespace Rep

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- Under the degree-zero identification with invariants, corestriction is the relative norm.
The quotient `Fintype` is explicit so that the relative norm uses the caller's coset enumeration. -/
@[reassoc]
theorem H0Iso_inv_comp_corestriction_comp_H0Iso_hom (M : Rep.{u} k G)
    (H : Subgroup G) [H.FiniteIndex] [Fintype (G ⧸ H)] :
    (groupCohomology.H0Iso (res H.subtype M)).inv ≫
        TauCeti.groupCohomology.corestriction H M 0 ≫ (groupCohomology.H0Iso M).hom =
      ModuleCat.ofHom (Representation.relNormInvariants M.ρ H) := by
  classical
  rw [Iso.inv_comp_eq, ← cancel_epi (groupCohomology.coindIso (res H.subtype M) 0).hom,
    reassoc_of% (TauCeti.groupCohomology.coindIso_hom_comp_corestriction H M 0)]
  rw [groupCohomology.map_id_comp_H0Iso_hom]
  ext y
  let f := (groupCohomology.H0Iso (coind H.subtype (res H.subtype M))).hom y
  let x := (groupCohomology.H0Iso (res H.subtype M)).hom
    ((groupCohomology.coindIso (res H.subtype M) 0).hom y)
  have hx : (x : M) = f.val.val 1 := by
    have h := groupCohomology.map_H0Iso_hom_f_apply H.subtype
      ((resCoindAdjunction k H.subtype).counit.app (res H.subtype M)) y
    rw [← TauCeti.groupCohomology.coindIso_hom] at h
    exact h
  have hf (g : G) : f.val.val g = f.val.val 1 := by
    have h := congrArg (fun a : coind H.subtype (res H.subtype M) => a.val 1)
      ((Representation.mem_invariants _ _).mp f.property g)
    convert h using 1
    exact congrArg f.val.val (one_mul g).symm
  -- Both maps on invariants are restrictions of their underlying linear maps.
  apply Subtype.ext
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  suffices heq : ((coindResAdjunction.{u, u, u} k H).counit.app M).hom f.val =
      Representation.relNorm M.ρ H x by
    exact heq.trans (Representation.coe_relNormInvariants (ρ := M.ρ) (H := H) x).symm
  rw [Subgroup.coindResAdjunction_counit_app_hom_apply, Representation.relNorm_apply]
  -- The trace uses its fixed finite-index enumeration; the norm keeps the caller's instance.
  let : Fintype (Quotient (QuotientGroup.rightRel H)) :=
    @QuotientGroup.fintypeQuotientRightRel G _ H
      (@Subgroup.fintypeQuotientOfFiniteIndex G _ H _)
  refine Fintype.sum_equiv (QuotientGroup.quotientRightRelEquivQuotientLeftRel H) _ _
    fun q => ?_
  rw [hf, ← hx]
  apply M.ρ.apply_eq_apply_of_quotientGroup_mk_eq
    ((Representation.mem_invariants _ _).1 x.property)
  calc ((q.out⁻¹ : G) : G ⧸ H) =
      QuotientGroup.quotientRightRelEquivQuotientLeftRel H q :=
        congrArg (QuotientGroup.quotientRightRelEquivQuotientLeftRel H) q.out_eq
    _ = _ := ((QuotientGroup.quotientRightRelEquivQuotientLeftRel H q).out_eq').symm

end Rep
