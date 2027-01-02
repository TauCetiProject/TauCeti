/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.Algebra.Category.ModuleCat.Finsupp
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup

/-!
# Functoriality of group homology

Mathlib shows that the functor `groupHomology.chainsFunctor k G` sending a representation to its
complex of inhomogeneous chains preserves zero morphisms. This file shows that it is additive,
matching Mathlib's instance for its cohomological counterpart `groupCohomology.cochainsFunctor`.

It also records how the map on first homology induced by a group homomorphism `f : H →* G` reads
through Mathlib's identification `H₁(G, A) ≃ Gᵃᵇ ⊗ A` for trivial coefficients: it is
`Group.Abelianization.map f` tensored with the coefficients. With trivial coefficients, the
vanishing
of group homology is also transported along isomorphisms of groups, and in degree two the maps of
inhomogeneous chains induced by a group homomorphism are `mapDomain` and commute with `d₂₁`.

With trivial coefficients in a fixed `k`-module `V`, Mathlib's change-of-group maps
`groupHomology.map φ (𝟙 _)` make `G ↦ Hₙ(G, V)` a functor on `GrpCat`
(`TauCeti.groupHomology.trivialFunctor`).

## Main results

* `TauCeti.groupHomology.chainsFunctorAdditive`: the chains functor is additive.
* `TauCeti.groupHomology.chainsFunctorCompEvalIso`: the chains in degree `n` are the finitely
  supported functions on `Gⁿ`, naturally in the representation.
* `TauCeti.groupHomology.functorIsoChainsFunctorComp`: `Hₙ(G, -)` is the chains functor followed by
  homology in degree `n`.
* `TauCeti.groupHomology.functor_additive`: the functor `Hₙ(G, -)` is additive.
* `TauCeti.groupHomology.functorZeroIso`: `H₀(G, -)` is the functor of coinvariants.
* `TauCeti.groupHomology.map_trivial_comp_map`: with trivial coefficients, the maps induced by group
  homomorphisms compose.
* `TauCeti.groupHomology.map_1_trivial_eq_add_of_mul`: on `H₁` with trivial coefficients, the map
  induced by a homomorphism `x ↦ f x * g x` is the sum of the maps induced by `f` and `g`.
* `TauCeti.groupHomology.map_1_fst_comp_inl_add_map_1_snd_comp_inr`: so `H₁(G × H, V)` is the sum
  of the images of `H₁(G, V)` and `H₁(H, V)`.
* `TauCeti.groupHomology.map_comp_eqToHom_subgroup`: compatible pairs into the homology of two
  equal subgroups induce the same map after transport between the targets.
* `groupHomology.map_id_nsmul_id`: so `Hₙ(G, -)` sends `c • 𝟙` to multiplication by `c`.
* `groupHomology.epi_map_0_of_surjective`: a surjective coefficient map induces a surjection
  on `H₀`.
* `TauCeti.groupHomology.map_mkH1OfIsTrivial`: with trivial coefficients, the map on `H₁` induced
  by `f : H →* G` and `φ : A ⟶ Res(f)(B)` sends the class of `x ⊗ a` to that of `f x ⊗ φ a`.
* `TauCeti.groupHomology.H1AddEquivOfIsTrivial_map`: with trivial coefficients, change of group
  and a coefficient map act as `Group.Abelianization.map f ⊗ φ`.
* `TauCeti.groupHomology.epi_map_trivial_iff_of_mulEquiv`,
  `TauCeti.groupHomology.mono_map_trivial_iff_of_mulEquiv`: with trivial coefficients, the maps
  induced by homomorphisms which correspond under isomorphisms of groups are onto, or injective, at
  the same time.
* `TauCeti.groupHomology.epi_map_1_of_surjective`,
  `TauCeti.groupHomology.mono_map_1_of_bijective`: with trivial coefficients, surjectivity and
  injectivity on `H₁` from the map on abelianizations.
* `TauCeti.groupHomology.isIso_map_0_of_bijective`: with trivial coefficients, homomorphisms
  induce isomorphisms on `H₀`.
* `TauCeti.groupHomology.trivialFunctor`: group homology `Hₙ(G, V)` with trivial coefficients, as
  a functor of the group `G`.
* `TauCeti.groupHomology.mulAutRepresentation`: the representation of `L` on `Hₙ(N, V)`, for a
  monoid `L` acting by automorphisms on a group `N`, and
  `TauCeti.groupHomology.mulAutRepresentationMap`, the morphism of representations induced by a
  homomorphism `N →* N'` commuting with the actions.
* `TauCeti.groupHomology.functor_map_comp_map`, `TauCeti.groupHomology.map_comp_functor_map`: the
  composites of a change-of-group map with maps of coefficients before and after it.
* `TauCeti.groupHomology.chainsMap₁_single`, `TauCeti.groupHomology.chainsMap₂_single`: the maps of
  `1`- and `2`-chains induced by a change of group and coefficients, on a chain with one term.
* `TauCeti.groupHomology.mapRange_mapCycles₁_of_comp_eq_id`,
  `TauCeti.groupHomology.mapRange_mapCycles₂_of_comp_eq_id`: a retraction of a map of coefficients
  recovers a cycle from its image.
* `TauCeti.groupHomology.d₂₁_trivial_mapDomain`: for trivial coefficients, `d₂₁` commutes with the
  maps of chains induced by a group homomorphism.
* `TauCeti.groupHomology.chainsMap₂_trivial_hom_apply`: a map of trivial coefficients fixing `1`
  acts on `2`-chains by `mapDomain`.
* `TauCeti.groupHomology.chainsMap_comp_chainsMap_of_comm`: a commutative square of groups and
  coefficients induces a commutative square of complexes of inhomogeneous chains.
* `MulEquiv.isIso_groupHomology_map`: with trivial coefficients, an isomorphism of groups induces
  isomorphisms on homology.
* `MulEquiv.subsingleton_groupHomology`: vanishing of group homology
  with trivial coefficients is invariant under group isomorphisms.
* `Rep.chainsMap_inclusion_comp_chainsMap_subtype`: the maps of inhomogeneous
  chains induced by inclusions of subgroups `S ≤ T ≤ G` compose.
* `Rep.map_inclusion_comp_map_subtype`: so do the induced maps on homology.
* `Rep.map_inclusion_refl`, `Rep.map_inclusion_trans`: the maps on homology induced by inclusions
  between subgroups of `G` are functorial.
* `Rep.subgroupHomologyFunctor`, `Rep.subgroupHomologyCocone`: the functor `H ↦ Hₙ(H, A)` on the
  subgroups `H` of `G`, and its cocone with apex `Hₙ(G, A)`.
-/

public noncomputable section

universe u

open CategoryTheory

namespace TauCeti.groupHomology

variable {R G : Type u} [CommRing R] [Group G]

/-- The functor from representations to inhomogeneous group-homology chains is additive. -/
noncomputable instance chainsFunctorAdditive :
    (_root_.groupHomology.chainsFunctor R G).Additive where
  map_add := by
    intro X Y f g
    -- `chainsFunctor.map` is `chainsMap (MonoidHom.id G)` by definition (`chainsFunctor_map`).
    -- Rewriting with that lemma is not enough: the sum in the goal would still carry the
    -- preadditive instance from the statement of `Functor.Additive`, which
    -- `HomologicalComplex.add_f_apply` does not match syntactically. Restating the goal
    -- elaborates both sums with the `HomologicalComplex` addition.
    change _root_.groupHomology.chainsMap (MonoidHom.id G) (f + g) =
      _root_.groupHomology.chainsMap (MonoidHom.id G) f +
        _root_.groupHomology.chainsMap (MonoidHom.id G) g
    refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext ?_
    simp only [HomologicalComplex.add_f_apply, ModuleCat.hom_add,
      _root_.groupHomology.chainsMap_id_f_hom_eq_mapRange]
    refine Finsupp.lhom_ext fun x a => ?_
    simp only [Rep.add_hom, Representation.IntertwiningMap.add_toLinearMap,
      LinearMap.add_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
      Finsupp.single_add]

section ChangeOfCoefficients

variable {H : Type u} [Group H] (f : G →* H)

/-- A map of coefficients followed by a change-of-group map is the change-of-group map of the
composite of the maps of coefficients. -/
@[reassoc]
theorem functor_map_comp_map {A₁ A₂ : Rep R G} {B : Rep R H} (a : A₁ ⟶ A₂)
    (b : A₂ ⟶ Rep.res f B) (n : ℕ) :
    (_root_.groupHomology.functor R G n).map a ≫ _root_.groupHomology.map f b n =
      _root_.groupHomology.map f (a ≫ b) n :=
  (_root_.groupHomology.map_comp (MonoidHom.id G) f a b n).symm

/-- A change-of-group map followed by a map of coefficients is the change-of-group map of the
composite of the maps of coefficients, the second one restricted to `G`. -/
@[reassoc]
theorem map_comp_functor_map {A : Rep R G} {B₁ B₂ : Rep R H} (a : A ⟶ Rep.res f B₁)
    (b : B₁ ⟶ B₂) (n : ℕ) :
    _root_.groupHomology.map f a n ≫ (_root_.groupHomology.functor R H n).map b =
      _root_.groupHomology.map f (a ≫ (Rep.resFunctor f).map b) n :=
  (_root_.groupHomology.map_comp f (MonoidHom.id H) a b n).symm

end ChangeOfCoefficients

variable (R G) in
/-- The degree `n` inhomogeneous chains are the finitely supported functions from `Gⁿ` to the
representation, naturally in the representation. -/
def chainsFunctorCompEvalIso (n : ℕ) :
    _root_.groupHomology.chainsFunctor R G ⋙ HomologicalComplex.eval _ _ n ≅
      forget₂ (Rep R G) (ModuleCat R) ⋙ ModuleCat.finsuppFunctor R (Fin n → G) :=
  -- The degree `n` chains of `A` are the module `(Fin n → G) →₀ A` by definition.
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    ModuleCat.hom_ext (_root_.groupHomology.chainsMap_id_f_hom_eq_mapRange n f)

@[simp]
theorem chainsFunctorCompEvalIso_hom_app (n : ℕ) (A : Rep R G) :
    (chainsFunctorCompEvalIso R G n).hom.app A = 𝟙 _ :=
  (rfl)

@[simp]
theorem chainsFunctorCompEvalIso_inv_app (n : ℕ) (A : Rep R G) :
    (chainsFunctorCompEvalIso R G n).inv.app A = 𝟙 _ :=
  (rfl)

variable (R G) in
/-- `Hₙ(G, -)` is the functor of inhomogeneous chains followed by the homology in degree `n`. -/
def functorIsoChainsFunctorComp (n : ℕ) :
    _root_.groupHomology.functor R G n ≅
      _root_.groupHomology.chainsFunctor R G ⋙
        HomologicalComplex.homologyFunctor (ModuleCat R) _ n :=
  -- `groupHomology A n` is the homology of the chain complex of `A`, and `groupHomology.map` is the
  -- map on homology of the chain map, both by definition.
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

@[simp]
theorem functorIsoChainsFunctorComp_hom_app (n : ℕ) (A : Rep R G) :
    (functorIsoChainsFunctorComp R G n).hom.app A = 𝟙 (groupHomology A n) :=
  (rfl)

@[simp]
theorem functorIsoChainsFunctorComp_inv_app (n : ℕ) (A : Rep R G) :
    (functorIsoChainsFunctorComp R G n).inv.app A = 𝟙 (groupHomology A n) :=
  (rfl)

/-- Group homology `Hₙ(G, -)` is an additive functor of the representation. -/
instance functor_additive (n : ℕ) : (_root_.groupHomology.functor R G n).Additive :=
  Functor.additive_of_iso (functorIsoChainsFunctorComp R G n).symm

variable (R G) in
/-- Group homology in degree `0` is the functor of coinvariants, through Mathlib's isomorphisms
`groupHomology.H0Iso`. -/
def functorZeroIso : _root_.groupHomology.functor R G 0 ≅ Rep.coinvariantsFunctor R G :=
  NatIso.ofComponents (fun A ↦ _root_.groupHomology.H0Iso A)
    fun f ↦ _root_.groupHomology.map_id_comp_H0Iso_hom f

@[simp]
theorem functorZeroIso_hom_app (A : Rep R G) :
    (functorZeroIso R G).hom.app A = (_root_.groupHomology.H0Iso A).hom :=
  (rfl)

@[simp]
theorem functorZeroIso_inv_app (A : Rep R G) :
    (functorZeroIso R G).inv.app A = (_root_.groupHomology.H0Iso A).inv :=
  (rfl)

/-- Two compatible pairs into the homology of equal subgroups define the same
`groupHomology.map` after transporting between the targets if their group homomorphisms agree on
ambient elements and their coefficient maps have the same underlying linear map. -/
theorem map_comp_eqToHom_subgroup {S T : Subgroup G} (e : S = T)
    {A : Rep R G} {K : Type u} [Group K] {B : Rep R K}
    {f : K →* S} {g : K →* T} {φ : B ⟶ Rep.res f (Rep.res S.subtype A)}
    {ψ : B ⟶ Rep.res g (Rep.res T.subtype A)}
    (hf : ∀ x, (f x : G) = g x) (hφ : φ.hom.toLinearMap = ψ.hom.toLinearMap) (n : ℕ) :
    _root_.groupHomology.map f φ n ≫
        eqToHom (congrArg (fun U : Subgroup G ↦ groupHomology (Rep.res U.subtype A) n) e) =
      _root_.groupHomology.map g ψ n := by
  subst e
  rw [eqToHom_refl, Category.comp_id]
  exact _root_.groupHomology.map_congr (MonoidHom.ext fun x ↦ Subtype.ext (hf x)) hφ n

section IsTrivial

open _root_.groupHomology

variable {H : Type u} [Group H] (f : H →* G)

/-- With trivial coefficients, the map on first homology induced by `f : H →* G` and
`φ : A ⟶ Res(f)(B)` sends the class of `x ⊗ a` to the class of `f x ⊗ φ a`. -/
@[simp]
theorem map_mkH1OfIsTrivial {A : Rep R H} {B : Rep R G} [A.IsTrivial] [B.IsTrivial]
    (φ : A ⟶ Rep.res f B) (x : Additive (Group.Abelianization H)) (a : A) :
    map f φ 1 (mkH1OfIsTrivial A x a) =
      mkH1OfIsTrivial B ((Group.Abelianization.map f).toAdditive x) (φ.hom a) := by
  obtain ⟨h, rfl⟩ : ∃ h : H, Additive.ofMul (Group.Abelianization.of h) = x :=
    QuotientGroup.mk'_surjective _ x.toMul
  rw [mkH1OfIsTrivial_apply, H1π_comp_map_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    Group.Abelianization.map_of, mkH1OfIsTrivial_apply]
  congr 1
  apply Subtype.ext
  rw [coe_mapCycles₁, cycles₁IsoOfIsTrivial_inv_apply, cycles₁IsoOfIsTrivial_inv_apply]
  simp

/-- With trivial coefficients, the identification of first homology with the abelianization
tensor the coefficients is natural in both the group and the coefficient module. -/
@[simp]
theorem H1AddEquivOfIsTrivial_map {A : Rep R H} {B : Rep R G} [A.IsTrivial] [B.IsTrivial]
    (f : H →* G) (φ : A ⟶ Rep.res f B) (y : H1 A) :
    H1AddEquivOfIsTrivial B (map f φ 1 y) =
      TensorProduct.map (AddMonoidHom.toIntLinearMap (Group.Abelianization.map f).toAdditive)
        φ.hom.toLinearMap (H1AddEquivOfIsTrivial A y) := by
  obtain ⟨t, rfl⟩ := (H1AddEquivOfIsTrivial A).symm.surjective y
  rw [AddEquiv.apply_symm_apply]
  induction t using TensorProduct.inductionOn with
  | tmul x a =>
    obtain ⟨h, rfl⟩ : ∃ h : H, Additive.ofMul (Group.Abelianization.of h) = x :=
      QuotientGroup.mk'_surjective _ x.toMul
    rw [H1AddEquivOfIsTrivial_symm_tmul, ← mkH1OfIsTrivial_apply, map_mkH1OfIsTrivial]
    simpa using H1AddEquivOfIsTrivial_single B (f h) (φ.hom a)
  | add t t' ht ht' => rw [map_add, map_add, map_add, ht, ht', map_add]

/-- With trivial coefficients, a homomorphism inducing a surjection on abelianizations and a
surjective coefficient map induce a surjection on first homology. -/
theorem epi_map_1_of_surjective {A : Rep R H} {B : Rep R G} [A.IsTrivial] [B.IsTrivial]
    (φ : A ⟶ Rep.res f B) (hf : Function.Surjective (Group.Abelianization.map f))
    (hφ : Function.Surjective φ.hom) : Epi (map f φ 1) := by
  refine (ModuleCat.epi_iff_surjective _).2 fun y ↦ ?_
  -- as functions, the two linear maps are `Group.Abelianization.map f` and `φ`
  obtain ⟨z, hz⟩ := TensorProduct.map_surjective
    (g := AddMonoidHom.toIntLinearMap (Group.Abelianization.map f).toAdditive)
    (g' := φ.hom.toLinearMap.restrictScalars ℤ) hf hφ (H1AddEquivOfIsTrivial B y)
  refine ⟨(H1AddEquivOfIsTrivial A).symm z, (H1AddEquivOfIsTrivial B).injective ?_⟩
  exact (H1AddEquivOfIsTrivial_map f φ _).trans (by rw [AddEquiv.apply_symm_apply]; exact hz)

/-- With trivial coefficients, a homomorphism inducing an isomorphism on abelianizations and a
bijective coefficient map induce an injection on first homology. Injectivity on abelianizations
would not be enough, since it need not survive tensoring with the coefficients. -/
theorem mono_map_1_of_bijective {A : Rep R H} {B : Rep R G} [B.IsTrivial]
    (φ : A ⟶ Rep.res f B) (hf : Function.Bijective (Group.Abelianization.map f))
    (hφ : Function.Bijective φ.hom) : Mono (map f φ 1) := by
  have := Rep.isTrivial_of_injective φ hφ.injective
  refine (ModuleCat.mono_iff_injective _).2 fun x y h ↦ (H1AddEquivOfIsTrivial A).injective ?_
  -- as functions, the two linear maps are `Group.Abelianization.map f` and `φ`
  refine (TensorProduct.map_bijective
    (f := AddMonoidHom.toIntLinearMap (Group.Abelianization.map f).toAdditive)
    (g := φ.hom.toLinearMap.restrictScalars ℤ) hf hφ).injective ?_
  exact (H1AddEquivOfIsTrivial_map f φ x).symm.trans
    ((congrArg (H1AddEquivOfIsTrivial B) h).trans (H1AddEquivOfIsTrivial_map f φ y))

/-- With trivial coefficients, a bijective coefficient map induces an isomorphism on homology in
degree zero, for every homomorphism of groups. -/
theorem isIso_map_0_of_bijective {A : Rep R H} {B : Rep R G} [B.IsTrivial]
    (φ : A ⟶ Rep.res f B) (hφ : Function.Bijective φ.hom) : IsIso (map f φ 0) := by
  have := Rep.isTrivial_of_injective φ hφ.injective
  have : IsIso φ.toModuleCatHom := (ConcreteCategory.isIso_iff_bijective _).2 hφ
  have h := H0π_comp_map f φ
  rw [← H0IsoOfIsTrivial_inv_eq_π, ← H0IsoOfIsTrivial_inv_eq_π, Iso.inv_comp_eq] at h
  rw [h]
  infer_instance

/-- Group homology with trivial coefficients is invariant under isomorphisms of groups: if it
vanishes in degree `n` for `H`, then it vanishes in degree `n` for every group `G ≃* H`. -/
theorem _root_.MulEquiv.subsingleton_groupHomology (e : G ≃* H) {n : ℕ}
    [Subsingleton (groupHomology (Rep.trivial R H R) n)] :
    Subsingleton (groupHomology (Rep.trivial R G R) n) :=
  (mapIso (A := Rep.trivial R G R) (B := Rep.trivial R H R) e (LinearEquiv.refl R R)
    (fun _ ↦ by ext; simp) n).toLinearEquiv.toEquiv.subsingleton

end IsTrivial

/-- With trivial coefficients, an isomorphism of groups induces isomorphisms on homology. -/
theorem _root_.MulEquiv.isIso_groupHomology_map {k G H : Type u} [CommRing k] [Group G] [Group H]
    (e : G ≃* H) (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) :
    IsIso (_root_.groupHomology.map (e : G →* H)
      (Rep.isIntertwiningMap_trivial (R := k) V _).toRes n) := by
  let i := _root_.groupHomology.mapIso (A := Rep.trivial k G V) (B := Rep.trivial k H V) e
    (LinearEquiv.refl k V) (fun _ ↦ by ext; simp) n
  have h : _root_.groupHomology.map (e : G →* H)
      (Rep.isIntertwiningMap_trivial (R := k) V _).toRes n = i.hom :=
    _root_.groupHomology.map_congr rfl (by ext; simp) n
  rw [h]
  infer_instance

/-- **Group homology with trivial coefficients is a functor of the group.** For a fixed `k`-module
`V`, a group `G` goes to `Hₙ(G, V)` with `G` acting trivially on `V`, and a homomorphism `φ` to
Mathlib's change-of-group map `groupHomology.map φ (𝟙 _)`, which is the identity on the
coefficients. -/
@[expose, simps]
def trivialFunctor (k : Type u) [CommRing k] (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) :
    GrpCat.{u} ⥤ ModuleCat.{u} k where
  obj G := groupHomology (Rep.trivial k G V) n
  map φ := _root_.groupHomology.map φ.hom (A := Rep.trivial k _ V) (B := Rep.trivial k _ V) (𝟙 _) n
  map_id _ := _root_.groupHomology.map_id ..
  -- The restriction of the trivial representation is the trivial representation, and `map_comp`
  -- composes the identities `𝟙 _` and `Res(φ)(𝟙 _)` in `Rep`, which is again `𝟙 _`.
  map_comp φ ψ := _root_.groupHomology.map_comp φ.hom ψ.hom (A := Rep.trivial k _ V)
    (B := Rep.trivial k _ V) (C := Rep.trivial k _ V) (𝟙 _) (𝟙 _) n

/-- With trivial coefficients in a fixed `k`-module `V`, the maps induced by two composable group
homomorphisms compose to the map induced by their composite. -/
@[reassoc]
theorem map_trivial_comp_map {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
    (V : Type u) [AddCommGroup V] [Module k V] (φ : G →* H) (ψ : H →* K) (n : ℕ) :
    _root_.groupHomology.map φ (Rep.isIntertwiningMap_trivial V φ).toRes n ≫
        _root_.groupHomology.map ψ (Rep.isIntertwiningMap_trivial V ψ).toRes n =
      _root_.groupHomology.map (ψ.comp φ) (Rep.isIntertwiningMap_trivial (R := k) V _).toRes n := by
  rw [← _root_.groupHomology.map_comp]
  exact _root_.groupHomology.map_congr rfl (by ext; simp) n

/-- With trivial coefficients in a fixed `k`-module `V`, equal group homomorphisms induce equal
maps. -/
theorem map_trivial_congr {k G H : Type u} [CommRing k] [Group G] [Group H]
    (V : Type u) [AddCommGroup V] [Module k V] {φ ψ : G →* H} (h : φ = ψ) (n : ℕ) :
    _root_.groupHomology.map φ (Rep.isIntertwiningMap_trivial (R := k) V φ).toRes n =
      _root_.groupHomology.map ψ (Rep.isIntertwiningMap_trivial (R := k) V ψ).toRes n := by
  rw [h]

/-- With trivial coefficients in a fixed `k`-module `V`, the identity of a group induces the
identity. -/
@[simp]
theorem map_trivial_id {k G : Type u} [CommRing k] [Group G]
    (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) :
    _root_.groupHomology.map (MonoidHom.id G)
      (Rep.isIntertwiningMap_trivial (R := k) V (MonoidHom.id G)).toRes n = 𝟙 _ :=
  (_root_.groupHomology.map_congr rfl (by ext; simp) n).trans (_root_.groupHomology.map_id n)

/-- **`H₁` is additive in the homomorphism.** If a homomorphism `h` is the pointwise product of the
homomorphisms `f` and `g`, then the map it induces on `H₁` with trivial coefficients is the sum of
the maps induced by `f` and `g`. The target need not be commutative. -/
theorem map_1_trivial_eq_add_of_mul {k G H : Type u} [CommRing k] [Group G] [Group H]
    (V : Type u) [AddCommGroup V] [Module k V] {f g h : G →* H} (hfg : ∀ x, h x = f x * g x) :
    _root_.groupHomology.map h (Rep.isIntertwiningMap_trivial (R := k) V h).toRes 1 =
      _root_.groupHomology.map f (Rep.isIntertwiningMap_trivial (R := k) V f).toRes 1 +
        _root_.groupHomology.map g (Rep.isIntertwiningMap_trivial (R := k) V g).toRes 1 := by
  ext y
  refine (_root_.groupHomology.H1AddEquivOfIsTrivial (Rep.trivial k H V)).injective ?_
  have hab : (Group.Abelianization.map h).toAdditive.toIntLinearMap =
      (Group.Abelianization.map f).toAdditive.toIntLinearMap +
        (Group.Abelianization.map g).toAdditive.toIntLinearMap := by
    ext x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
    -- on the class of `x`, the two sides are the classes of `h x` and `f x * g x` by definition
    exact congrArg (fun y ↦ Additive.ofMul (Group.Abelianization.of y)) (hfg x)
  rw [ModuleCat.hom_add, LinearMap.add_apply, map_add, H1AddEquivOfIsTrivial_map,
    H1AddEquivOfIsTrivial_map, H1AddEquivOfIsTrivial_map, hab, TensorProduct.map_add_left,
    LinearMap.add_apply]
  simp only [Representation.IsIntertwiningMap.toRes_hom_toLinearMap]

/-- **`H₁` of a product.** With trivial coefficients, a class of `H₁(G × H, V)` is the sum of the
classes induced by its projections to the two factors: `fst_* ≫ inl_* + snd_* ≫ inr_* = 𝟙`. -/
theorem map_1_fst_comp_inl_add_map_1_snd_comp_inr (k G H : Type u) [CommRing k] [Group G] [Group H]
    (V : Type u) [AddCommGroup V] [Module k V] :
    _root_.groupHomology.map (MonoidHom.fst G H)
          (Rep.isIntertwiningMap_trivial (R := k) V _).toRes 1 ≫
        _root_.groupHomology.map (MonoidHom.inl G H) (Rep.isIntertwiningMap_trivial V _).toRes 1 +
      _root_.groupHomology.map (MonoidHom.snd G H) (Rep.isIntertwiningMap_trivial V _).toRes 1 ≫
        _root_.groupHomology.map (MonoidHom.inr G H) (Rep.isIntertwiningMap_trivial V _).toRes 1 =
      𝟙 (groupHomology (Rep.trivial k (G × H) V) 1) := by
  rw [map_trivial_comp_map, map_trivial_comp_map, ← map_trivial_id]
  exact (map_1_trivial_eq_add_of_mul V fun x ↦ by simp).symm

section MulEquiv

variable {k G H G' H' : Type u} [CommRing k] [Group G] [Group H] [Group G'] [Group H']
  (V : Type u) [AddCommGroup V] [Module k V] {f : G →* H} {f' : G' →* H'}

/-- Homomorphisms `f` and `f'` which correspond to each other under isomorphisms of their sources
and of their targets induce isomorphic maps on homology with trivial coefficients. -/
private def arrowMapTrivialIso (e : G ≃* G') (e' : H ≃* H') (h : ∀ x, e' (f x) = f' (e x)) (n : ℕ) :
    Arrow.mk (_root_.groupHomology.map f (Rep.isIntertwiningMap_trivial (R := k) V f).toRes n) ≅
      Arrow.mk (_root_.groupHomology.map f'
        (Rep.isIntertwiningMap_trivial (R := k) V f').toRes n) :=
  have := e.isIso_groupHomology_map (k := k) V n
  have := e'.isIso_groupHomology_map (k := k) V n
  Arrow.isoMk (asIso (_root_.groupHomology.map (e : G →* G')
      (Rep.isIntertwiningMap_trivial (R := k) V _).toRes n))
    (asIso (_root_.groupHomology.map (e' : H →* H')
      (Rep.isIntertwiningMap_trivial (R := k) V _).toRes n)) <| by
    simp only [Arrow.mk_hom, asIso_hom, map_trivial_comp_map]
    exact map_trivial_congr V (MonoidHom.ext fun x ↦ (h x).symm) n

/-- With trivial coefficients, homomorphisms which correspond to each other under isomorphisms of
their sources and of their targets are onto on homology at the same time. -/
theorem epi_map_trivial_iff_of_mulEquiv (e : G ≃* G') (e' : H ≃* H')
    (h : ∀ x, e' (f x) = f' (e x)) (n : ℕ) :
    Epi (_root_.groupHomology.map f (Rep.isIntertwiningMap_trivial (R := k) V f).toRes n) ↔
      Epi (_root_.groupHomology.map f' (Rep.isIntertwiningMap_trivial (R := k) V f').toRes n) :=
  (MorphismProperty.epimorphisms _).arrow_mk_iso_iff (arrowMapTrivialIso V e e' h n)

/-- With trivial coefficients, homomorphisms which correspond to each other under isomorphisms of
their sources and of their targets are injective on homology at the same time. -/
theorem mono_map_trivial_iff_of_mulEquiv (e : G ≃* G') (e' : H ≃* H')
    (h : ∀ x, e' (f x) = f' (e x)) (n : ℕ) :
    Mono (_root_.groupHomology.map f (Rep.isIntertwiningMap_trivial (R := k) V f).toRes n) ↔
      Mono (_root_.groupHomology.map f' (Rep.isIntertwiningMap_trivial (R := k) V f').toRes n) :=
  (MorphismProperty.monomorphisms _).arrow_mk_iso_iff (arrowMapTrivialIso V e e' h n)

end MulEquiv

/-- An action `φ` of `L` by automorphisms of a group `N` makes the homology `Hₙ(N, V)` with trivial
coefficients a representation of `L`. -/
def mulAutRepresentation (k : Type u) [CommRing k] {N : Type u} {L : Type*} [Monoid L] [Group N]
    (φ : L →* MulAut N) (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) :
    Representation k L (groupHomology (Rep.trivial k N V) n) where
  toFun l := (_root_.groupHomology.map (φ l).toMonoidHom
    (Rep.isIntertwiningMap_trivial (R := k) V (φ l).toMonoidHom).toRes n).hom
  map_one' := by
    rw [Module.End.one_eq_id, ← ModuleCat.hom_id, ← map_trivial_id]
    exact congrArg _ (map_trivial_congr V (by ext; simp) n)
  map_mul' l l' := by
    rw [Module.End.mul_eq_comp, ← ModuleCat.hom_comp, map_trivial_comp_map]
    exact congrArg _ (map_trivial_congr V (by ext; simp) n)

/-- An element `l` acts on `Hₙ(N, V)` by the map induced by the automorphism `φ l` of `N`. -/
@[simp]
theorem mulAutRepresentation_apply {k N : Type u} {L : Type*} [CommRing k] [Monoid L] [Group N]
    (φ : L →* MulAut N) (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) (l : L) :
    mulAutRepresentation k φ V n l = (_root_.groupHomology.map (φ l).toMonoidHom
      (Rep.isIntertwiningMap_trivial (R := k) V (φ l).toMonoidHom).toRes n).hom :=
  (rfl)

/-- A homomorphism `f : N →* N'` commuting with the actions of `L` induces a morphism
`Hₙ(N, V) ⟶ Hₙ(N', V)` of representations of `L`. -/
def mulAutRepresentationMap {k N N' : Type u} {L : Type*} [CommRing k] [Monoid L]
    [Group N] [Group N'] {φ : L →* MulAut N} {φ' : L →* MulAut N'}
    (V : Type u) [AddCommGroup V] [Module k V] (f : N →* N')
    (hf : ∀ l x, f (φ l x) = φ' l (f x)) (n : ℕ) :
    Rep.of (mulAutRepresentation k φ V n) ⟶ Rep.of (mulAutRepresentation k φ' V n) :=
  Rep.ofHom ⟨(_root_.groupHomology.map f (Rep.isIntertwiningMap_trivial (R := k) V f).toRes n).hom,
    fun l ↦ by
      rw [mulAutRepresentation_apply, mulAutRepresentation_apply, ← ModuleCat.hom_comp,
        ← ModuleCat.hom_comp, map_trivial_comp_map, map_trivial_comp_map]
      exact congrArg _ (map_trivial_congr V (MonoidHom.ext fun x ↦ hf l x) n)⟩

/-- The morphism of representations induced by `f` acts as the map induced on homology. -/
@[simp]
theorem _root_.groupHomology.mulAutRepresentationMap_hom_apply {k N N' : Type u} {L : Type*}
    [CommRing k] [Monoid L] [Group N] [Group N'] {φ : L →* MulAut N} {φ' : L →* MulAut N'}
    (V : Type u) [AddCommGroup V] [Module k V]
    (f : N →* N') (hf : ∀ l x, f (φ l x) = φ' l (f x)) (n : ℕ)
    (a : groupHomology (Rep.trivial k N V) n) :
    (mulAutRepresentationMap V f hf n).hom a =
      _root_.groupHomology.map f (Rep.isIntertwiningMap_trivial (R := k) V f).toRes n a :=
  (rfl)

/-- The linear map underlying the morphism of representations induced by `f` is the map induced on
homology. -/
theorem forget₂_map_mulAutRepresentationMap {k N N' : Type u} {L : Type*} [CommRing k] [Monoid L]
    [Group N] [Group N'] {φ : L →* MulAut N} {φ' : L →* MulAut N'}
    (V : Type u) [AddCommGroup V] [Module k V]
    (f : N →* N') (hf : ∀ l x, f (φ l x) = φ' l (f x)) (n : ℕ) :
    (forget₂ (Rep k L) (ModuleCat k)).map (mulAutRepresentationMap V f hf n) =
      _root_.groupHomology.map f (Rep.isIntertwiningMap_trivial (R := k) V f).toRes n :=
  (rfl)

/-- The identity of `N` induces the identity of the representation `Hₙ(N, V)`. -/
@[simp]
theorem mulAutRepresentationMap_id {k N : Type u} {L : Type*} [CommRing k] [Monoid L] [Group N]
    {φ : L →* MulAut N} (V : Type u) [AddCommGroup V] [Module k V]
    (h : ∀ l x, MonoidHom.id N (φ l x) = φ l (MonoidHom.id N x)) (n : ℕ) :
    mulAutRepresentationMap (k := k) V (MonoidHom.id N) h n = 𝟙 _ := by
  apply (forget₂ (Rep k L) (ModuleCat k)).map_injective
  rw [forget₂_map_mulAutRepresentationMap, CategoryTheory.Functor.map_id]
  exact map_trivial_id V n

/-- The morphisms of representations induced by two composable homomorphisms commuting with the
actions compose to the one induced by their composite. -/
@[reassoc]
theorem mulAutRepresentationMap_comp {k N N' N'' : Type u} {L : Type*} [CommRing k] [Monoid L]
    [Group N] [Group N'] [Group N''] {φ : L →* MulAut N} {φ' : L →* MulAut N'}
    {φ'' : L →* MulAut N''}
    (V : Type u) [AddCommGroup V] [Module k V] (f : N →* N') (hf : ∀ l x, f (φ l x) = φ' l (f x))
    (g : N' →* N'') (hg : ∀ l x, g (φ' l x) = φ'' l (g x)) (n : ℕ) :
    mulAutRepresentationMap (k := k) V f hf n ≫ mulAutRepresentationMap V g hg n =
      mulAutRepresentationMap V (g.comp f) (fun l x ↦ by simp [hf, hg]) n := by
  apply (forget₂ (Rep k L) (ModuleCat k)).map_injective
  simp only [Functor.map_comp, forget₂_map_mulAutRepresentationMap, map_trivial_comp_map]

section Chains

open _root_.groupHomology Finsupp

/-- The map of `1`-chains induced by `f : G →* H` and `φ : A ⟶ Res_f B` sends `a • [g]` to
`φ a • [f g]`. -/
@[simp]
theorem chainsMap₁_single {H : Type u} [Group H] (f : G →* H) {A : Rep.{u} R G} {B : Rep.{u} R H}
    (φ : A ⟶ Rep.res f B) (g : G) (a : A) :
    chainsMap₁ f φ (single g a) = single (f g) (φ.hom a) := by
  simp [chainsMap₁]

/-- The map of `2`-chains induced by `f : G →* H` and `φ : A ⟶ Res_f B` sends `a • [g | g']` to
`φ a • [f g | f g']`. -/
@[simp]
theorem chainsMap₂_single {H : Type u} [Group H] (f : G →* H) {A : Rep.{u} R G} {B : Rep.{u} R H}
    (φ : A ⟶ Rep.res f B) (g : G × G) (a : A) :
    chainsMap₂ f φ (single g a) = single (g.map f f) (φ.hom a) := by
  simp [chainsMap₂]

/-- If `i ∘ e = 𝟙`, applying `i` to the coefficients of the image of a `1`-cycle `z` under `e` gives
back `z`. -/
theorem mapRange_mapCycles₁_of_comp_eq_id {A B : Rep.{u} R G} {e : A ⟶ B} {i : B ⟶ A}
    (h : e ≫ i = 𝟙 A) (z : cycles₁ A) :
    mapRange.linearMap i.hom.toLinearMap (mapCycles₁ (MonoidHom.id G) e z).val = z.val := by
  rw [coe_mapCycles₁]
  ext g
  simpa using congr(($h).hom (z.val g))

/-- If `i ∘ e = 𝟙`, applying `i` to the coefficients of the image of a `2`-cycle `z` under `e` gives
back `z`. -/
theorem mapRange_mapCycles₂_of_comp_eq_id {A B : Rep.{u} R G} {e : A ⟶ B} {i : B ⟶ A}
    (h : e ≫ i = 𝟙 A) (z : cycles₂ A) :
    mapRange.linearMap i.hom.toLinearMap (mapCycles₂ (MonoidHom.id G) e z).val = z.val := by
  rw [coe_mapCycles₂]
  ext g
  simpa using congr(($h).hom (z.val g))

/-- For trivial coefficients, the differential `d₂₁` commutes with the maps of chains induced by
a group homomorphism `f`: `d₂₁ (f_* c) = f_* (d₂₁ c)`. -/
theorem d₂₁_trivial_mapDomain {H : Type u} [Group H] (V : Type u) [AddCommGroup V] [Module R V]
    (f : G →* H) (c : G × G →₀ V) :
    d₂₁ (Rep.trivial R H V) (mapDomain (Prod.map f f) c) =
      mapDomain f (d₂₁ (Rep.trivial R G V) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mapDomain_add, map_add, map_add, hx, hy, mapDomain_add]
  | single p n =>
    rw [mapDomain_single, d₂₁_single, d₂₁_single]
    simp [mapDomain_sub, mapDomain_add]

/-- A map `φ` of trivial coefficients `R` with `φ 1 = 1` acts on `2`-chains as the map
`f_* = mapDomain (f × f)` induced by the group homomorphism `f`. -/
theorem chainsMap₂_trivial_hom_apply {H : Type u} [Group H] (f : G →* H)
    {φ : Rep.trivial R G R ⟶ Rep.res f (Rep.trivial R H R)} (hφ : φ.hom (1 : R) = 1)
    (c : G × G →₀ R) :
    (chainsMap₂ f φ).hom c = mapDomain (Prod.map f f) c := by
  have h (n : R) : φ.hom n = n := by
    simpa [hφ] using map_smul φ.hom n (1 : R)
  ext p
  simp [h]

/-- A commutative square of groups and coefficients induces a commutative square of complexes of
inhomogeneous chains. -/
@[reassoc]
theorem chainsMap_comp_chainsMap_of_comm {H G' H' : Type u} [Group H] [Group G'] [Group H']
    {A : Rep R G} {B : Rep R H} {A' : Rep R G'} {B' : Rep R H'}
    {f : G →* H} {φ : A ⟶ Rep.res f B} {f' : G' →* H'} {φ' : A' ⟶ Rep.res f' B'}
    {a : G →* G'} {α : A ⟶ Rep.res a A'} {b : H →* H'} {β : B ⟶ Rep.res b B'}
    (hab : f'.comp a = b.comp f) (hαβ : ∀ x, φ'.hom (α.hom x) = β.hom (φ.hom x)) :
    chainsMap a α ≫ chainsMap f' φ' = chainsMap f φ ≫ chainsMap b β := by
  rw [← chainsMap_comp, ← chainsMap_comp]
  exact chainsMap_congr hab (LinearMap.ext hαβ)

end Chains

end TauCeti.groupHomology

namespace groupHomology

variable {R G : Type u} [CommRing R] [Group G]

/-- The map on group homology induced by the multiple `c • 𝟙` of the identity of a representation
is multiplication by `c`. -/
@[simp]
theorem map_id_nsmul_id (A : Rep R G) (c n : ℕ) :
    map (MonoidHom.id G) (c • 𝟙 A) n = c • 𝟙 _ := by
  rw [← functor_map, Functor.map_nsmul]
  exact congrArg (c • ·) (CategoryTheory.Functor.map_id _ _)

/-- If a morphism of representations `φ : A ⟶ Res_f B` is onto, then the induced map
`H_0(G; A) ⟶ H_0(H; B)` is onto. -/
theorem epi_map_0_of_surjective {H : Type u} [Group H] {A : Rep R G} {B : Rep R H}
    (f : G →* H) (φ : A ⟶ Rep.res f B) (hφ : Function.Surjective φ.hom) :
    Epi (map f φ 0) := by
  have : Epi (φ.toModuleCatHom ≫ H0π B) := by
    have : Epi φ.toModuleCatHom := (ModuleCat.epi_iff_surjective _).2 hφ
    infer_instance
  rw [← H0π_comp_map] at this
  exact epi_of_epi (H0π A) _

end groupHomology

namespace Rep

variable {R G : Type u} [CommRing R] [Group G]

open groupHomology

/-- The maps of inhomogeneous chains induced by inclusions of subgroups compose: the inclusion of
`S` into `T` followed by that of `T` into `G` is the inclusion of `S` into `G`. -/
@[reassoc]
theorem chainsMap_inclusion_comp_chainsMap_subtype (A : Rep R G) {S T : Subgroup G}
    (h : S ≤ T) :
    chainsMap (Subgroup.inclusion h) (resInclusionHom A h) ≫
        chainsMap T.subtype (𝟙 (res T.subtype A)) =
      chainsMap S.subtype (𝟙 (res S.subtype A)) := by
  rw [← chainsMap_comp]
  congr 1
  ext a
  exact resInclusionHom_hom_apply A h a

/-- The maps on group homology induced by inclusions of subgroups compose: the inclusion of `S`
into `T` followed by that of `T` into `G` is the inclusion of `S` into `G`. -/
@[reassoc]
theorem map_inclusion_comp_map_subtype (A : Rep R G) {S T : Subgroup G} (h : S ≤ T) (n : ℕ) :
    map (Subgroup.inclusion h) (resInclusionHom A h) n ≫ map T.subtype (𝟙 (res T.subtype A)) n =
      map S.subtype (𝟙 (res S.subtype A)) n := by
  rw [← map_comp]
  congr 1
  ext a
  exact resInclusionHom_hom_apply A h a

/-- The inclusion of a subgroup into itself induces the identity on homology. -/
@[simp]
theorem map_inclusion_refl (A : Rep R G) (S : Subgroup G) (n : ℕ) :
    map (Subgroup.inclusion le_rfl) (resInclusionHom A (le_refl S)) n = 𝟙 _ :=
  (map_congr (MonoidHom.ext fun x ↦ Subtype.ext (Subgroup.coe_inclusion le_rfl x))
    (by ext x; simp) n).trans (groupHomology.map_id n)

/-- The maps on group homology induced by inclusions `S ≤ T ≤ U` of subgroups of `G` compose. -/
@[reassoc]
theorem map_inclusion_trans (A : Rep R G) {S T U : Subgroup G} (h : S ≤ T) (h' : T ≤ U) (n : ℕ) :
    map (Subgroup.inclusion (h.trans h')) (resInclusionHom A (h.trans h')) n =
      map (Subgroup.inclusion h) (resInclusionHom A h) n ≫
        map (Subgroup.inclusion h') (resInclusionHom A h') n := by
  rw [← map_comp]
  -- both homomorphisms send an element of `S` to the same element of `G`
  refine map_congr (MonoidHom.ext fun x ↦ Subtype.ext (by simp)) ?_ n
  ext x
  simp

/-- The homology of the subgroups of `G` with coefficients in a representation `A` of `G`, as a
functor: a subgroup `H` goes to `Hₙ(H, A)`, and an inclusion `H ≤ K` to the map it induces. -/
@[expose, simps]
def subgroupHomologyFunctor (A : Rep R G) (n : ℕ) : Subgroup G ⥤ ModuleCat.{u} R where
  obj H := groupHomology (res H.subtype A) n
  map f := map (Subgroup.inclusion (leOfHom f)) (resInclusionHom A (leOfHom f)) n
  map_id H := map_inclusion_refl A H n
  map_comp f g := map_inclusion_trans A (leOfHom f) (leOfHom g) n

/-- The maps `Hₙ(H, A) ⟶ Hₙ(G, A)` induced by the inclusions of the subgroups `H` of `G`, as a
cocone on `Rep.subgroupHomologyFunctor A n`. -/
@[expose, simps]
def subgroupHomologyCocone (A : Rep R G) (n : ℕ) :
    Limits.Cocone (subgroupHomologyFunctor A n) where
  pt := groupHomology A n
  ι.app H := map H.subtype (𝟙 (res H.subtype A)) n
  ι.naturality _ _ f :=
    (map_inclusion_comp_map_subtype A (leOfHom f) n).trans (Category.comp_id _).symm

end Rep

namespace TauCeti.groupHomology

open CategoryTheory _root_.groupHomology _root_.Rep

variable {k G : Type u} [CommRing k] [Group G]

/-- The inclusion of equal subgroups induces an isomorphism on homology. -/
theorem isIso_map_inclusion_of_eq {H K : Subgroup G} (h : H = K) (M : Rep.{u} k G) (n : ℕ) :
    IsIso (map (Subgroup.inclusion h.le) (resInclusionHom M h.le) n) := by
  subst h
  rw [map_inclusion_refl]
  infer_instance

end TauCeti.groupHomology
