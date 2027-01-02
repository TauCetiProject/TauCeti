/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

import TauCeti.RepresentationTheory.Homological.TateCohomology.DimensionShift
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup

/-!
# Tate cohomology along an isomorphism of finite groups

Mathlib's `TateCohomology.cochainsMap e φ` and `TateCohomology.map e φ n` are the maps of Tate
complexes and of Tate cohomology induced by a group isomorphism `e : G ≃* H` and a morphism
`φ : M ⟶ Res(e)(N)`. This file develops them further. A **compatible pair** consists of `e` and a
linear map `φ` between the coefficient modules of `M : Rep R G` and `N : Rep R H` satisfying

`φ ∘ ρ g = σ (e g) ∘ φ`,

which is Mathlib's `Representation.IsIntertwiningMap M.ρ (N.ρ.comp e) φ`; the general
representation-theoretic API of such a map lives in
`TauCeti.RepresentationTheory.Rep.ChangeOfGroup`, and
`Representation.IsIntertwiningMap.toRes` reads it as the morphism `M ⟶ Res(e)(N)` that Mathlib's
maps consume. The results about Mathlib's maps are stated for an arbitrary morphism
`φ : M ⟶ Res(e)(N)`, so they apply to compatible pairs through `toRes`.

On the chain half of the Tate complex Mathlib's construction is `groupHomology.chainsMap` along
`e`, on the cochain half it is `groupCohomology.cochainsMap` along `e.symm`. This file records the
explicit formulas in degrees `0` and `-1`, the maps induced on invariants modulo norms and on
elements of norm zero, the comparison with ordinary group cohomology and homology, naturality in
the coefficients and compatibility with connecting maps.

The main application is conjugation: for an element of a group acting on a normal layer of a
class formation, conjugation is an isomorphism of finite Galois groups covered by an isomorphism
of coefficient modules, and the class-formation axioms compare the invariants of a layer with the
invariants of its conjugate through the resulting map in degree two.

## Main definitions

* `TauCeti.TateCohomology.cochainsMapIso`: the isomorphism of Tate complexes induced by a
  compatible pair whose linear part is an equivalence.
* `TauCeti.TateCohomology.mapInvariants`, `TauCeti.TateCohomology.mapNormQuotient`,
  `TauCeti.TateCohomology.mapKerNorm`: the maps a morphism `M ⟶ Res(e)(N)` induces on invariants,
  on invariants modulo norms and on elements of norm zero (`mapInvariants` only needs the group
  homomorphism to be surjective).
* `TauCeti.TateCohomology.negSuccIso`: Mathlib's identification of Tate cohomology in degree
  `-(n+1)` with group homology in degree `n`, as an isomorphism of the two modules.
* `TauCeti.TateCohomology.resIso`: the packaged natural isomorphism
  `Res(e) ⋙ tateCohomologyFunctor n ≅ tateCohomologyFunctor n`.

## Main results

* `TauCeti.TateCohomology.cochainsMap_refl` and `TauCeti.TateCohomology.map_refl`: along the
  identity isomorphism the construction is Mathlib's coefficient functoriality.
* `TauCeti.TateCohomology.map_comp_map`: composing the maps along `e₁` and `e₂` gives the map
  along `e₁.trans e₂` of any morphism whose linear part is the composite of the linear parts.
* `TauCeti.TateCohomology.map_comp_isoGroupCohomology_hom`: in positive degrees the construction
  is `groupCohomology.map` along `e.symm`. For a class of `Hⁿ(H, N)`, restricting it along `e` and
  then applying the construction gives the class back
  (`TauCeti.TateCohomology.map_isoGroupCohomology_inv_map`).
* `TauCeti.TateCohomology.isoGroupCohomology_inv_map`: in positive degrees the comparison with
  ordinary group cohomology is natural in the coefficients.
* `TauCeti.TateCohomology.map_comp_isoGroupHomology_hom`: in degrees at most `-2` it is
  `groupHomology.map` along `e`; `TauCeti.TateCohomology.map_comp_negSuccIso_hom` restates this
  through `TauCeti.TateCohomology.negSuccIso`, which `TauCeti.TateCohomology.negSuccIso_hom`
  identifies with Mathlib's comparison.
* `TauCeti.TateCohomology.map_comp_H0IsoNormQuotient_hom`: in degree zero the construction is
  the map induced on the quotient of invariants by the norm image.
* `TauCeti.TateCohomology.HNegOneπ_comp_map`: in degree `-1` the construction sends the class of
  a norm-zero element to the class of its image (`TauCeti.TateCohomology.mapKerNorm`).
* `TauCeti.TateCohomology.H0π_comp_tateCohomologyFunctor_map`: in degree zero, Mathlib's
  coefficient functoriality sends the class of an invariant to the class of its image.
  `TauCeti.TateCohomology.HNegOneπ_comp_tateCohomologyFunctor_map` is the statement in degree `-1`.
* `TauCeti.TateCohomology.tateCohomologyFunctor_map_comp_map` and
  `TauCeti.TateCohomology.δ_comp_map`: the construction is natural in the coefficients and commutes
  with the connecting maps of short exact sequences;
  `TauCeti.TateCohomology.tateCohomologyFunctor_map_comp_map_toRes` states the naturality for
  compatible pairs.
* `TauCeti.TateCohomology.map_inner`: inner conjugation paired with the coefficient action
  is the identity.
* `TauCeti.TateCohomology.map_trivial_zero_eq_id`,
  `TauCeti.TateCohomology.map_trivial_negOne_eq_id`: an automorphism of `G`, paired with the
  identity of trivial coefficients, acts as the identity in degrees `0` and `-1`.
* `TauCeti.TateCohomology.tateCohomologyFunctor_map_comp_map_res`: the map of every morphism
  `M ⟶ Res(e)(N)` factors as its coefficient map followed by the pair `Res(e)(N) → N`.
* `TauCeti.TateCohomology.isZero_of_forall_isZero_res`: vanishing on every subgroup includes
  vanishing on `G` itself.

## References

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §4.
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, Chapter I, §5.
-/

public noncomputable section

universe u

open CategoryTheory Representation

namespace TauCeti.TateCohomology

variable {R G H K : Type u} [CommRing R] [Group G] [Group H] [Group K]
  {M : Rep R G} {N : Rep R H} {P : Rep R K}

section Complex

variable [Fintype G] [Fintype H] {e : G ≃* H} (φ : M ⟶ Rep.res (e : G →* H) N)

/-- In degree zero, the map of Tate complexes attached to `φ : M ⟶ Res(e)(N)` is the degree-zero
component of `groupCohomology.cochainsMap` along `e.symm`, for any `ψ : Res(e⁻¹)(M) ⟶ N` with the
same linear part as `φ`. -/
theorem cochainsMap_f_zero (ψ : Rep.res (e.symm : H →* G) M ⟶ N)
    (hψ : ψ.hom.toLinearMap = φ.hom.toLinearMap) :
    (_root_.TateCohomology.cochainsMap e φ).f 0 =
      (groupCohomology.cochainsMap (e.symm : H →* G) ψ).f 0 := by
  rw [CochainComplex.ConnectData.map_f]
  exact congr(HomologicalComplex.Hom.f
    $(groupCohomology.cochainsMap_congr rfl (by simp [hψ])) 0)

/-- In degree `-1`, the map of Tate complexes attached to `φ : M ⟶ Res(e)(N)` is the degree-zero
component of `groupHomology.chainsMap` along `e`. -/
theorem cochainsMap_f_negOne :
    (_root_.TateCohomology.cochainsMap e φ).f (-1) =
      (groupHomology.chainsMap (e : G →* H) φ).f 0 := by
  rw [CochainComplex.ConnectData.map_f]
  -- Mathlib states `map_f` only as a `match` on the degree; `-1` is `Int.negSucc 0` by
  -- definition, so the `match` selects the chain component (cf. `ConnectData.X_negOne`).
  rfl

/-- Under the identification `groupCohomology.cochainsIso₀` of the degree-zero term of the Tate
complex with the coefficient module, the degree-zero component of the map of Tate complexes becomes
the linear part of `φ`. -/
@[reassoc]
theorem cochainsMap_f_zero_comp_cochainsIso₀_hom :
    (_root_.TateCohomology.cochainsMap e φ).f 0 ≫ (groupCohomology.cochainsIso₀ N).hom =
      (groupCohomology.cochainsIso₀ M).hom ≫ ModuleCat.ofHom φ.hom.toLinearMap := by
  rw [cochainsMap_f_zero φ (IsIntertwiningMap.ofRes (Rep.isIntertwiningMap_hom_res φ))
    (IsIntertwiningMap.ofRes_hom_toLinearMap _)]
  -- `exact` sees through `(tateComplex M).X 0 = (inhomogeneousCochains M).X 0` (`X_zero`).
  exact (groupCohomology.cochainsMap_f_0_comp_cochainsIso₀ _ _).trans <| by
    simp [Rep.Hom.toModuleCatHom]

/-- Under the identification `groupHomology.chainsIso₀` of the degree `-1` term of the Tate complex
with the coefficient module, the degree `-1` component of the map of Tate complexes becomes the
linear part of `φ`. -/
@[reassoc]
theorem cochainsMap_f_negOne_comp_chainsIso₀_hom :
    (_root_.TateCohomology.cochainsMap e φ).f (-1) ≫ (groupHomology.chainsIso₀ N).hom =
      (groupHomology.chainsIso₀ M).hom ≫ ModuleCat.ofHom φ.hom.toLinearMap := by
  rw [cochainsMap_f_negOne]
  -- `exact` sees through `(tateComplex M).X (-1) = (inhomogeneousChains M).X 0` (`X_negOne`).
  exact (groupHomology.chainsMap_f_0_comp_chainsIso₀ _ _).trans <| by
    simp [Rep.Hom.toModuleCatHom]

end Complex

section Degrees

variable [Fintype G] [Fintype H] [Fintype K]

/-- **Along the identity isomorphism the construction is Mathlib's coefficient
functoriality.** Restriction along the identity is the identity (`Rep.res_id`), so every
morphism `f : M ⟶ N` is also a morphism `M ⟶ Res(id)(N)`. -/
theorem cochainsMap_refl {M N : Rep R G} (f : M ⟶ N) :
    _root_.TateCohomology.cochainsMap (MulEquiv.refl G) f = tateComplex.map f := by
  rw [tateComplex.map]
  congr 1

/-- **The isomorphism of Tate complexes attached to a compatible pair whose linear part is an
equivalence**, built from Mathlib's `TateCohomology.cochainsMap` along `e` and `e.symm`. -/
def cochainsMapIso {e : G ≃* H} {e' : M.V ≃ₗ[R] N.V}
    (he : M.ρ.IsIntertwiningMap (N.ρ.comp (e : G →* H)) (e' : M.V →ₗ[R] N.V)) :
    tateComplex M ≅ tateComplex N where
  hom := _root_.TateCohomology.cochainsMap e (IsIntertwiningMap.toRes he)
  inv := _root_.TateCohomology.cochainsMap e.symm (IsIntertwiningMap.toRes he.symm)
  hom_inv_id := by
    rw [← _root_.TateCohomology.cochainsMap_comp, ← _root_.TateCohomology.cochainsMap_id]
    exact _root_.TateCohomology.cochainsMap_congr e.self_trans_symm (by ext; simp)
  inv_hom_id := by
    rw [← _root_.TateCohomology.cochainsMap_comp, ← _root_.TateCohomology.cochainsMap_id]
    exact _root_.TateCohomology.cochainsMap_congr e.symm_trans_self (by ext; simp)

@[simp] theorem cochainsMapIso_hom {e : G ≃* H} {e' : M.V ≃ₗ[R] N.V}
    (he : M.ρ.IsIntertwiningMap (N.ρ.comp (e : G →* H)) (e' : M.V →ₗ[R] N.V)) :
    (cochainsMapIso he).hom =
      _root_.TateCohomology.cochainsMap e (IsIntertwiningMap.toRes he) := by
  rw [cochainsMapIso]

@[simp] theorem cochainsMapIso_inv {e : G ≃* H} {e' : M.V ≃ₗ[R] N.V}
    (he : M.ρ.IsIntertwiningMap (N.ρ.comp (e : G →* H)) (e' : M.V →ₗ[R] N.V)) :
    (cochainsMapIso he).inv =
      _root_.TateCohomology.cochainsMap e.symm (IsIntertwiningMap.toRes he.symm) := by
  rw [cochainsMapIso]

/-- Mathlib's `TateCohomology.mapIso`, for a compatible pair whose linear part is an equivalence,
has Tate cohomology of the pair as its forward map. -/
theorem mapIso_hom_eq_map_toRes {e : G ≃* H} {e' : M.V ≃ₗ[R] N.V}
    (he : M.ρ.IsIntertwiningMap (N.ρ.comp (e : G →* H)) (e' : M.V →ₗ[R] N.V)) (n : ℤ) :
    (_root_.TateCohomology.mapIso e e' (fun g ↦ LinearMap.ext (he.isIntertwining g)) n).hom =
      _root_.TateCohomology.map e he.toRes n :=
  _root_.TateCohomology.map_congr rfl (by simp) n

/-- Mathlib's `TateCohomology.mapIso`, for a compatible pair whose linear part is an equivalence,
has Tate cohomology of the inverse pair as its inverse map. -/
theorem mapIso_inv_eq_map_toRes {e : G ≃* H} {e' : M.V ≃ₗ[R] N.V}
    (he : M.ρ.IsIntertwiningMap (N.ρ.comp (e : G →* H)) (e' : M.V →ₗ[R] N.V)) (n : ℤ) :
    (_root_.TateCohomology.mapIso e e' (fun g ↦ LinearMap.ext (he.isIntertwining g)) n).inv =
      _root_.TateCohomology.map e.symm he.symm.toRes n :=
  _root_.TateCohomology.map_congr rfl (by simp) n

/-- **Composing Tate cohomology along `e₁` and along `e₂`** is Tate cohomology along
`e₁.trans e₂` of any morphism whose linear part is the composite of the two linear parts.
Unlike Mathlib's `TateCohomology.map_comp`, this does not fix the composite morphism, so it applies
directly to compatible pairs (`IsIntertwiningMap.toRes`) without splitting a composite. -/
theorem map_comp_map {e₁ : G ≃* H} {e₂ : H ≃* K} (φ : M ⟶ Rep.res (e₁ : G →* H) N)
    (ψ : N ⟶ Rep.res (e₂ : H →* K) P) {e₃ : G ≃* K} (he : e₁.trans e₂ = e₃)
    (χ : M ⟶ Rep.res (e₃ : G →* K) P)
    (h : χ.hom.toLinearMap = ψ.hom.toLinearMap ∘ₗ φ.hom.toLinearMap) (n : ℤ) :
    _root_.TateCohomology.map e₁ φ n ≫ _root_.TateCohomology.map e₂ ψ n =
      _root_.TateCohomology.map e₃ χ n :=
  -- The linear part of Mathlib's composite `φ ≫ (resFunctor e₁.toMonoidHom).map ψ` is
  -- `ψ ∘ₗ φ` by definition (`Rep.hom_comp_toLinearMap`, `Rep.resMap_hom_toLinearMap`).
  (_root_.TateCohomology.map_comp e₁ e₂ φ ψ n).symm.trans
    (_root_.TateCohomology.map_congr he h.symm n)

/-! ### Degree zero -/

omit [Fintype G] [Fintype H] in
/-- A morphism `M ⟶ Res(f)(N)` along a surjective homomorphism `f : G →* H` carries invariants to
invariants. -/
def mapInvariants {f : G →* H} (hf : Function.Surjective f) (φ : M ⟶ Rep.res f N) :
    M.ρ.invariants →ₗ[R] N.ρ.invariants :=
  (φ.hom.toLinearMap.comp M.ρ.invariants.subtype).codRestrict N.ρ.invariants fun x ↦ by
    rw [Representation.mem_invariants]
    intro h
    obtain ⟨g, rfl⟩ := hf h
    exact (Rep.hom_comm_apply φ g x).symm.trans (congrArg φ.hom (x.property g))

omit [Fintype G] [Fintype H] in
@[simp]
theorem mapInvariants_apply_coe {f : G →* H} (hf : Function.Surjective f) (φ : M ⟶ Rep.res f N)
    (x : M.ρ.invariants) :
    ((mapInvariants hf φ x : N.ρ.invariants) : N.V) = φ.hom.toLinearMap x :=
  (rfl)

/-- The map on norm quotients induced by a morphism `M ⟶ Res(e)(N)`. -/
def mapNormQuotient {e : G ≃* H} (φ : M ⟶ Rep.res (e : G →* H) N) :
    M.ρ.invariants ⧸ (LinearMap.range M.ρ.norm).submoduleOf M.ρ.invariants →ₗ[R]
      N.ρ.invariants ⧸ (LinearMap.range N.ρ.norm).submoduleOf N.ρ.invariants :=
  Submodule.mapQ _ _ (mapInvariants e.surjective φ) (by
    rintro ⟨_, hx⟩ ⟨y, rfl⟩
    refine ⟨φ.hom y, ?_⟩
    rw [Submodule.subtype_apply, mapInvariants_apply_coe]
    exact (LinearMap.congr_fun (Representation.IsIntertwiningMap.comp_norm
      (Rep.isIntertwiningMap_hom_res φ)) y).symm)

/-- The map on norm quotients sends the class of an invariant to the class of its image. -/
@[simp]
theorem mapNormQuotient_mk {e : G ≃* H} (φ : M ⟶ Rep.res (e : G →* H) N) (x : M.ρ.invariants) :
    mapNormQuotient φ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (mapInvariants e.surjective φ x) := by
  rw [mapNormQuotient, Submodule.mapQ_apply]

/-- Under the identifications `H0CyclesIso` of the degree-zero cycles of the Tate complexes of `M`
and `N` with the invariants, the map that `TateCohomology.cochainsMap` induces on degree-zero cycles
is `mapInvariants`, the restriction of `φ` to the invariants. -/
@[reassoc]
theorem H0CyclesIso_inv_comp_cyclesMap {e : G ≃* H} (φ : M ⟶ Rep.res (e : G →* H) N) :
    (H0CyclesIso M).inv ≫
        HomologicalComplex.cyclesMap (_root_.TateCohomology.cochainsMap e φ) 0 =
      ModuleCat.ofHom (mapInvariants e.surjective φ) ≫ (H0CyclesIso N).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  have := ModuleCat.mono_as_hom'_subtype (X := ModuleCat.of R N.V) N.ρ.invariants
  have hmap : ModuleCat.ofHom (mapInvariants e.surjective φ) ≫
      ModuleCat.ofHom N.ρ.invariants.subtype =
        ModuleCat.ofHom M.ρ.invariants.subtype ≫ ModuleCat.ofHom φ.hom.toLinearMap :=
    ModuleCat.hom_ext <| LinearMap.ext <| mapInvariants_apply_coe e.surjective φ
  rw [← cancel_mono (ModuleCat.ofHom N.ρ.invariants.subtype), Category.assoc,
    H0CyclesIso_hom_comp_subtype, Category.assoc, hmap, H0CyclesIso_hom_comp_subtype_assoc]
  -- `H0CyclesIso_hom_comp_subtype` composes `(tateComplex N).iCycles 0` with `cochainsIso₀`, whose
  -- source is `(tateComplex N).X 0` only up to unfolding (`X_zero`); `rw` cannot match across it,
  -- so the remaining squares are composed, and reassociated, as terms.
  exact (HomologicalComplex.cyclesMap_i_assoc
      (_root_.TateCohomology.cochainsMap e φ) 0 _).trans <|
    (congrArg ((tateComplex M).iCycles 0 ≫ ·) (cochainsMap_f_zero_comp_cochainsIso₀_hom φ)).trans
      (Category.assoc _ _ _).symm

/-- The degree-zero Tate map sends the class of an invariant to the class of its image under the
linear part of `φ`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem H0π_comp_map {e : G ≃* H} (φ : M ⟶ Rep.res (e : G →* H) N) :
    H0π M ≫ _root_.TateCohomology.map e φ 0 =
      ModuleCat.ofHom (mapInvariants e.surjective φ) ≫ H0π N := by
  rw [H0π_eq_H0CyclesIso_inv_comp_homologyπ, H0π_eq_H0CyclesIso_inv_comp_homologyπ]
  -- `H0π` lands in `tateCohomology M 0`, which is `(tateComplex M).homology 0` only by unfolding
  -- the semireducible `tateCohomologyFunctor`. `rw` cannot match across that unfolding, not even
  -- `Category.assoc`, so the squares are composed, and reassociated, as terms.
  exact (Category.assoc _ _ _).trans <|
    (_ ≫= HomologicalComplex.homologyπ_naturality
      (_root_.TateCohomology.cochainsMap e φ) 0).trans <|
      H0CyclesIso_inv_comp_cyclesMap_assoc φ _

/-- A morphism `M ⟶ Res(e)(M)` acting identically on invariants induces the identity on
degree-zero Tate cohomology. -/
theorem map_zero_eq_id_of_mapInvariants_eq_id {e : G ≃* G} {φ : M ⟶ Rep.res (e : G →* G) M}
    (hinv : mapInvariants e.surjective φ = LinearMap.id) :
    _root_.TateCohomology.map e φ 0 = 𝟙 (tateCohomology M 0) := by
  apply (cancel_epi (H0π M)).mp
  rw [H0π_comp_map, hinv]
  simp only [ModuleCat.ofHom_id, Category.comp_id, Category.id_comp]

/-- In degree zero, the map attached to `φ : M ⟶ Res(e)(N)` is the induced map on the quotient of
invariants by the norm image. -/
theorem map_comp_H0IsoNormQuotient_hom {e : G ≃* H} (φ : M ⟶ Rep.res (e : G →* H) N) :
    _root_.TateCohomology.map e φ 0 ≫ (H0IsoNormQuotient N).hom =
      (H0IsoNormQuotient M).hom ≫ ModuleCat.ofHom (mapNormQuotient φ) := by
  rw [← cancel_epi (H0π M)]
  rw [← Category.assoc, H0π_comp_map, Category.assoc,
    H0π_comp_H0IsoNormQuotient_hom]
  rw [H0π_comp_H0IsoNormQuotient_hom_assoc]
  ext x
  simp [mapNormQuotient]

/-! ### Degree minus one -/

/-- A morphism `M ⟶ Res(e)(N)` carries norm-zero elements to norm-zero elements. -/
def mapKerNorm {e : G ≃* H} (φ : M ⟶ Rep.res (e : G →* H) N) :
    LinearMap.ker M.ρ.norm →ₗ[R] LinearMap.ker N.ρ.norm :=
  (φ.hom.toLinearMap.comp (LinearMap.ker M.ρ.norm).subtype).codRestrict (LinearMap.ker N.ρ.norm)
    fun x ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← LinearMap.comp_apply,
        ← Representation.IsIntertwiningMap.comp_norm (Rep.isIntertwiningMap_hom_res φ),
        LinearMap.comp_apply, LinearMap.mem_ker.1 x.property, map_zero]

@[simp]
theorem mapKerNorm_apply_coe {e : G ≃* H} (φ : M ⟶ Rep.res (e : G →* H) N)
    (x : LinearMap.ker M.ρ.norm) :
    ((mapKerNorm φ x : LinearMap.ker N.ρ.norm) : N.V) = φ.hom.toLinearMap x :=
  (rfl)

/-- Under the identifications `HNegOneCyclesIso` of the degree `-1` cycles of the Tate complexes of
`M` and `N` with the kernels of the norms, the map that `TateCohomology.cochainsMap` induces on
degree `-1` cycles is `mapKerNorm`, the restriction of `φ` to the elements of norm zero. -/
@[reassoc]
theorem HNegOneCyclesIso_inv_comp_cyclesMap {e : G ≃* H} (φ : M ⟶ Rep.res (e : G →* H) N) :
    (HNegOneCyclesIso M).inv ≫
        HomologicalComplex.cyclesMap (_root_.TateCohomology.cochainsMap e φ) (-1) =
      ModuleCat.ofHom (mapKerNorm φ) ≫ (HNegOneCyclesIso N).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  have := ModuleCat.mono_as_hom'_subtype (X := ModuleCat.of R N.V) (LinearMap.ker N.ρ.norm)
  have hmap : ModuleCat.ofHom (mapKerNorm φ) ≫ ModuleCat.ofHom (LinearMap.ker N.ρ.norm).subtype =
      ModuleCat.ofHom (LinearMap.ker M.ρ.norm).subtype ≫ ModuleCat.ofHom φ.hom.toLinearMap :=
    ModuleCat.hom_ext <| LinearMap.ext <| mapKerNorm_apply_coe φ
  rw [← cancel_mono (ModuleCat.ofHom (LinearMap.ker N.ρ.norm).subtype), Category.assoc,
    HNegOneCyclesIso_hom_comp_subtype, Category.assoc, hmap,
    HNegOneCyclesIso_hom_comp_subtype_assoc]
  -- `HNegOneCyclesIso_hom_comp_subtype` composes `(tateComplex N).iCycles (-1)` with `chainsIso₀`,
  -- whose source is `(tateComplex N).X (-1)` only up to unfolding (`X_negOne`); `rw` cannot match
  -- across it, so the remaining squares are composed, and reassociated, as terms.
  exact (HomologicalComplex.cyclesMap_i_assoc
      (_root_.TateCohomology.cochainsMap e φ) (-1) _).trans <|
    (congrArg ((tateComplex M).iCycles (-1) ≫ ·)
      (cochainsMap_f_negOne_comp_chainsIso₀_hom φ)).trans (Category.assoc _ _ _).symm

/-- The degree `-1` Tate map sends the class of a norm-zero element to the class of its image
under the linear part of `φ`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem HNegOneπ_comp_map {e : G ≃* H} (φ : M ⟶ Rep.res (e : G →* H) N) :
    HNegOneπ M ≫ _root_.TateCohomology.map e φ (-1) =
      ModuleCat.ofHom (mapKerNorm φ) ≫ HNegOneπ N := by
  rw [HNegOneπ_eq_HNegOneCyclesIso_inv_comp_homologyπ,
    HNegOneπ_eq_HNegOneCyclesIso_inv_comp_homologyπ]
  -- `HNegOneπ` lands in `tateCohomology M (-1)`, which is `(tateComplex M).homology (-1)` only by
  -- unfolding the semireducible `tateCohomologyFunctor`. `rw` cannot match across that unfolding,
  -- not even `Category.assoc`, so the squares are composed, and reassociated, as terms.
  exact (Category.assoc _ _ _).trans <|
    (_ ≫= HomologicalComplex.homologyπ_naturality
      (_root_.TateCohomology.cochainsMap e φ) (-1)).trans <|
      HNegOneCyclesIso_inv_comp_cyclesMap_assoc φ _

/-- Along the identity isomorphism, Tate cohomology of a morphism `f : M ⟶ N` (which is also a
morphism `M ⟶ Res(id)(N)`, by `Rep.res_id`) is Mathlib's coefficient functoriality. -/
@[simp]
theorem map_refl {M N : Rep R G} (f : M ⟶ N) (n : ℤ) :
    _root_.TateCohomology.map (MulEquiv.refl G) f n = (tateCohomologyFunctor n).map f := by
  -- `TateCohomology.map` is `homologyMap` of `cochainsMap`, and `tateCohomologyFunctor n` is the
  -- homology functor after `tateComplex`.
  exact (congrArg (HomologicalComplex.homologyMap · n) (cochainsMap_refl f)).trans
    (HomologicalComplex.homologyFunctor_map (ModuleCat R) (ComplexShape.up ℤ) n _).symm

/-- **In positive degrees the construction is the ordinary cohomological change-of-group map**
along `e.symm` of any `ψ : Res(e⁻¹)(M) ⟶ N` with the same linear part as `φ`, read through
Mathlib's comparison between Tate and group cohomology. -/
theorem map_comp_isoGroupCohomology_hom {e : G ≃* H} (φ : M ⟶ Rep.res (e : G →* H) N)
    (ψ : Rep.res (e.symm : H →* G) M ⟶ N) (hψ : ψ.hom.toLinearMap = φ.hom.toLinearMap) (n : ℕ)
    [NeZero n] :
    _root_.TateCohomology.map e φ (n : ℤ) ≫
        (_root_.TateCohomology.isoGroupCohomology n).hom.app N =
      (_root_.TateCohomology.isoGroupCohomology n).hom.app M ≫
        groupCohomology.map (e.symm : H →* G) ψ n := by
  have key : HomologicalComplex.homologyMap
      (_root_.TateCohomology.cochainsMap e φ) (n : ℤ) ≫
      ((tateComplexConnectData N).homologyIsoPos n (n : ℤ) rfl).hom =
        ((tateComplexConnectData M).homologyIsoPos n (n : ℤ) rfl).hom ≫
          HomologicalComplex.homologyMap
            (groupCohomology.cochainsMap (e.symm : H →* G) ψ) n := by
    rw [CochainComplex.ConnectData.homologyMap_map_of_eq_succ
      (n := n) (m := (n : ℤ)) (hmn := rfl)]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.cancel_iso_hom_left]
    exact congrArg (HomologicalComplex.homologyMap · n)
      (groupCohomology.cochainsMap_congr rfl (by simp [hψ]))
  -- What is left is Mathlib's own unfoldings, all of which cross `tateCohomologyFunctor`, a
  -- semireducible `def`: `isoGroupCohomology` is `homologyIsoPos` componentwise,
  -- `groupCohomology.map` is `homologyMap` of `cochainsMap`, and `tateCohomology M n` is the
  -- homology of `tateComplex M`.
  -- `rw`/`simp` cannot cross them, because their motives are ill-typed at `implicit` transparency.
  exact key

/-- In positive degrees Tate cohomology along `e` undoes the ordinary restriction along `e`: a class
`x ∈ Hⁿ(H, N)`, restricted to `G` and carried back to `H`, is `x`. -/
theorem map_isoGroupCohomology_inv_map (e : G ≃* H) (N : Rep R H) (n : ℕ) [NeZero n]
    (x : groupCohomology N n) :
    _root_.TateCohomology.map e (Rep.isIntertwiningMap_res N (e : G →* H)).toRes n
        (((_root_.TateCohomology.isoGroupCohomology n).app _).inv
          (groupCohomology.map (e : G →* H) (𝟙 (Rep.res (e : G →* H) N)) n x)) =
      ((_root_.TateCohomology.isoGroupCohomology n).app _).inv x := by
  -- Restriction along `e` is the inverse of Mathlib's `groupCohomology.mapIso` for `(e, id)`.
  let E := groupCohomology.mapIso (B := Rep.res (e : G →* H) N) (A := N) e
    (LinearEquiv.refl R N.V) (fun _ ↦ rfl) n
  have hE : groupCohomology.map (e : G →* H) (𝟙 (Rep.res (e : G →* H) N)) n = E.inv :=
    groupCohomology.map_congr rfl rfl n
  have key : groupCohomology.map (e : G →* H) (𝟙 (Rep.res (e : G →* H) N)) n ≫
      ((_root_.TateCohomology.isoGroupCohomology n).app _).inv ≫
        _root_.TateCohomology.map e (Rep.isIntertwiningMap_res N (e : G →* H)).toRes n =
      ((_root_.TateCohomology.isoGroupCohomology n).app N).inv := by
    rw [hE, Iso.inv_comp_eq, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact map_comp_isoGroupCohomology_hom _ _ (by simp) n
  rw [← key, ModuleCat.comp_apply, ModuleCat.comp_apply]

/-- **In degrees at most `-2` the construction is the ordinary homological change-of-group map**
along `e`, read through Mathlib's comparison between Tate cohomology and group homology. -/
theorem map_comp_isoGroupHomology_hom {e : G ≃* H} (φ : M ⟶ Rep.res (e : G →* H) N)
    (m : ℤ) (n : ℕ) (hmn : m = -(n + 1)) [NeZero n] :
    _root_.TateCohomology.map e φ m ≫
        (_root_.TateCohomology.isoGroupHomology m n hmn).hom.app N =
      (_root_.TateCohomology.isoGroupHomology m n hmn).hom.app M ≫
        groupHomology.map (e : G →* H) φ n := by
  have key : HomologicalComplex.homologyMap (_root_.TateCohomology.cochainsMap e φ) m ≫
      ((tateComplexConnectData N).homologyIsoNeg n m hmn).hom =
        ((tateComplexConnectData M).homologyIsoNeg n m hmn).hom ≫
          HomologicalComplex.homologyMap (groupHomology.chainsMap (e : G →* H) φ) n := by
    rw [CochainComplex.ConnectData.homologyMap_map_of_eq_neg_succ
      (n := n) (m := m) (hmn := hmn)]
    simp
  -- As above: `isoGroupHomology` is `homologyIsoNeg` componentwise, `groupHomology.map` is
  -- `homologyMap` of `chainsMap`, and `tateCohomology M m` is the homology of `tateComplex M`.
  exact key

variable (M) in
/-- Tate cohomology in degree `-(n+1)`, for `n > 0`, is group homology in degree `n`: the
component at `M` of Mathlib's comparison `TateCohomology.isoGroupHomology`. -/
def negSuccIso (n : ℕ) [NeZero n] :
    tateCohomology M (Int.negSucc n) ≅ groupHomology M n :=
  (_root_.TateCohomology.isoGroupHomology (Int.negSucc n) n (Int.negSucc_eq n)).app M

variable (M) in
/-- `TauCeti.TateCohomology.negSuccIso` is the component at `M` of Mathlib's comparison
`TateCohomology.isoGroupHomology`. -/
theorem negSuccIso_hom (n : ℕ) [NeZero n] :
    (negSuccIso M n).hom =
      ((_root_.TateCohomology.isoGroupHomology (Int.negSucc n) n (Int.negSucc_eq n)).app M).hom :=
  (rfl)

/-- **In degrees `-(n+1)` with `n > 0` the construction is the ordinary homological
change-of-group map** along `e`, read through `TauCeti.TateCohomology.negSuccIso`. -/
@[reassoc (attr := simp)]
theorem map_comp_negSuccIso_hom {e : G ≃* H} (φ : M ⟶ Rep.res (e : G →* H) N) (n : ℕ)
    [NeZero n] :
    _root_.TateCohomology.map e φ (Int.negSucc n) ≫ (negSuccIso N n).hom =
      (negSuccIso M n).hom ≫ groupHomology.map (e : G →* H) φ n :=
  map_comp_isoGroupHomology_hom φ _ n (Int.negSucc_eq n)

/-! ### Naturality in the coefficients and the connecting maps -/

/-- **The map of Tate complexes is natural in the coefficients**: if morphisms `f : M ⟶ M'` and
`f' : N ⟶ N'` commute with the linear parts of morphisms `M ⟶ Res(e)(N)` and `M' ⟶ Res(e)(N')`,
the induced square of Tate complexes commutes. -/
theorem cochainsMap_naturality {M M' : Rep R G} {N N' : Rep R H} {e : G ≃* H}
    (φ : M ⟶ Rep.res (e : G →* H) N) (φ' : M' ⟶ Rep.res (e : G →* H) N') (f : M ⟶ M')
    (f' : N ⟶ N')
    (hf : φ'.hom.toLinearMap ∘ₗ f.hom.toLinearMap = f'.hom.toLinearMap ∘ₗ φ.hom.toLinearMap) :
    tateComplex.map f ≫ _root_.TateCohomology.cochainsMap e φ' =
      _root_.TateCohomology.cochainsMap e φ ≫ tateComplex.map f' := by
  -- `f` and `f'` are morphisms into the restrictions along the identity (`Rep.res_id`). Restriction
  -- does not change the underlying linear map of a morphism (`Rep.resMap_hom_toLinearMap`), so
  -- both composites have the composite linear parts of `hf`.
  have h := (_root_.TateCohomology.cochainsMap_comp (MulEquiv.refl G) e f φ').symm.trans <|
    (_root_.TateCohomology.cochainsMap_congr (by ext; rfl) hf).trans <|
      _root_.TateCohomology.cochainsMap_comp e (MulEquiv.refl H) φ f'
  rwa [cochainsMap_refl, cochainsMap_refl] at h

/-- **Tate cohomology is natural in the coefficients**, in every degree. -/
@[reassoc]
theorem tateCohomologyFunctor_map_comp_map {M M' : Rep R G} {N N' : Rep R H} {e : G ≃* H}
    (φ : M ⟶ Rep.res (e : G →* H) N) (φ' : M' ⟶ Rep.res (e : G →* H) N') (f : M ⟶ M')
    (f' : N ⟶ N')
    (hf : φ'.hom.toLinearMap ∘ₗ f.hom.toLinearMap = f'.hom.toLinearMap ∘ₗ φ.hom.toLinearMap)
    (n : ℤ) :
    (tateCohomologyFunctor n).map f ≫ _root_.TateCohomology.map e φ' n =
      _root_.TateCohomology.map e φ n ≫ (tateCohomologyFunctor n).map f' := by
  unfold _root_.TateCohomology.map
  -- `(tateCohomologyFunctor n).map f` is the homology map of `tateComplex.map f` by definition.
  exact (HomologicalComplex.homologyMap_comp _ _ n).symm.trans <|
    (congrArg (HomologicalComplex.homologyMap · n)
      (cochainsMap_naturality φ φ' f f' hf)).trans (HomologicalComplex.homologyMap_comp _ _ n)

/-- `tateCohomologyFunctor_map_comp_map` for compatible pairs, with the compatibility of `f` and
`f'` stated on the linear parts `φ` and `φ'` themselves. `IsIntertwiningMap.toRes` is not
reducible, so this form spares callers rewriting the linear parts of `toRes` inside their proof of
`hf`; for tensor products of compatible pairs that rewriting is not even possible, because the
representation of the pair matches the source of `f'` only up to unfolding. -/
@[reassoc]
theorem tateCohomologyFunctor_map_comp_map_toRes {M M' : Rep R G} {N N' : Rep R H} {e : G ≃* H}
    {φ : M.V →ₗ[R] N.V} {φ' : M'.V →ₗ[R] N'.V}
    (hφ : M.ρ.IsIntertwiningMap (N.ρ.comp (e : G →* H)) φ)
    (hφ' : M'.ρ.IsIntertwiningMap (N'.ρ.comp (e : G →* H)) φ') (f : M ⟶ M') (f' : N ⟶ N')
    (hf : φ' ∘ₗ f.hom.toLinearMap = f'.hom.toLinearMap ∘ₗ φ) (n : ℤ) :
    (tateCohomologyFunctor n).map f ≫ _root_.TateCohomology.map e hφ'.toRes n =
      _root_.TateCohomology.map e hφ.toRes n ≫ (tateCohomologyFunctor n).map f' :=
  tateCohomologyFunctor_map_comp_map _ _ f f' (by
    rw [IsIntertwiningMap.toRes_hom_toLinearMap, IsIntertwiningMap.toRes_hom_toLinearMap]
    exact hf) n

/-- **Restricting the coefficients along an isomorphism of finite groups does not change Tate
cohomology**, naturally in the coefficients. -/
def resIso (e : G ≃* H) (n : ℤ) :
    Rep.resFunctor (e : G →* H) ⋙ tateCohomologyFunctor (R := R) (G := G) n ≅
      tateCohomologyFunctor n :=
  NatIso.ofComponents
    (fun N ↦ _root_.TateCohomology.mapIso (M := Rep.res (e : G →* H) N) e (LinearEquiv.refl R N.V)
      (fun _ ↦ rfl) n)
    fun {N N'} ψ ↦ by
      rw [mapIso_hom_eq_map_toRes (M := Rep.res (e : G →* H) N) (e' := LinearEquiv.refl R N.V)
          (Rep.isIntertwiningMap_res N (e : G →* H)),
        mapIso_hom_eq_map_toRes (M := Rep.res (e : G →* H) N') (e' := LinearEquiv.refl R N'.V)
          (Rep.isIntertwiningMap_res N' (e : G →* H))]
      exact tateCohomologyFunctor_map_comp_map
        (Rep.isIntertwiningMap_res N (e : G →* H)).toRes
        (Rep.isIntertwiningMap_res N' (e : G →* H)).toRes
        ((Rep.resFunctor (e : G →* H)).map ψ) ψ (by ext; simp) n

/-- The components of `resIso` are Tate cohomology of the compatible pairs `Res(e)(N) → N`. -/
@[simp] theorem resIso_hom_app (e : G ≃* H) (n : ℤ) (N : Rep R H) :
    (resIso e n).hom.app N =
      _root_.TateCohomology.map e (Rep.isIntertwiningMap_res N (e : G →* H)).toRes n := by
  rw [resIso]
  -- `NatIso.ofComponents_hom_app` is not usable as a rewrite here: its motive is ill-typed at
  -- `implicit` transparency, because `tateCohomologyFunctor` is a semireducible `def`.
  exact mapIso_hom_eq_map_toRes (M := Rep.res (e : G →* H) N) (e' := LinearEquiv.refl R N.V)
    (Rep.isIntertwiningMap_res N (e : G →* H)) n

/-- The inverse components of `resIso` are Tate cohomology of the inverse pairs `N → Res(e)(N)`
along `e.symm`. -/
@[simp] theorem resIso_inv_app (e : G ≃* H) (n : ℤ) (N : Rep R H) :
    (resIso e n).inv.app N =
      _root_.TateCohomology.map e.symm (IsIntertwiningMap.symm (e' := LinearEquiv.refl R N.V)
        (Rep.isIntertwiningMap_res N (e : G →* H))).toRes n := by
  rw [resIso]
  -- As above for `NatIso.ofComponents_inv_app`.
  exact mapIso_inv_eq_map_toRes (M := Rep.res (e : G →* H) N) (e' := LinearEquiv.refl R N.V)
    (Rep.isIntertwiningMap_res N (e : G →* H)) n

/-- Tate cohomology vanishing on every subgroup of `G` vanishes on `G` itself. -/
theorem isZero_of_forall_isZero_res (A : Rep R G)
    (hA : ∀ (S : Subgroup G) [Fintype S] (n : ℤ),
      Limits.IsZero (tateCohomology (Rep.res S.subtype A) n))
    (n : ℤ) : Limits.IsZero (tateCohomology A n) :=
  have := Fintype.ofFinite (⊤ : Subgroup G)
  -- `Subgroup.topEquiv` is `(⊤ : Subgroup G).subtype` by definition.
  (hA ⊤ n).of_iso ((resIso (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G) n).app A).symm

/-- Tate cohomology groups matched by a compatible pair whose linear part is an equivalence have
the same cardinality. -/
theorem natCard_tateCohomology_eq {e : G ≃* H} {e' : M.V ≃ₗ[R] N.V}
    (he : M.ρ.IsIntertwiningMap (N.ρ.comp (e : G →* H)) (e' : M.V →ₗ[R] N.V)) (n : ℤ) :
    Nat.card (tateCohomology M n) = Nat.card (tateCohomology N n) :=
  Nat.card_congr (_root_.TateCohomology.mapIso e e'
    (fun g ↦ LinearMap.ext (he.isIntertwining g)) n).toLinearEquiv.toEquiv

/-- In degree zero, the map induced by a morphism of representations of one finite group sends
the class of an invariant to the class of its image. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem H0π_comp_tateCohomologyFunctor_map {M N : Rep R G} (f : M ⟶ N) :
    H0π M ≫ (tateCohomologyFunctor 0).map f = (Rep.invariantsFunctor R G).map f ≫ H0π N := by
  -- `mapInvariants` restricts `f` to the invariants, which is how `Rep.invariantsFunctor` acts.
  have h := H0π_comp_map (e := MulEquiv.refl G) f
  rw [map_refl] at h
  exact h

/-- In degree `-1`, the map induced by a morphism `f` of representations of one finite group sends
the class of a norm-zero element to the class of its image. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem HNegOneπ_comp_tateCohomologyFunctor_map {M N : Rep R G} (f : M ⟶ N) :
    HNegOneπ M ≫ (tateCohomologyFunctor (-1)).map f =
      ModuleCat.ofHom (mapKerNorm (e := MulEquiv.refl G) f) ≫ HNegOneπ N := by
  rw [← map_refl]
  exact HNegOneπ_comp_map (e := MulEquiv.refl G) f

/-! ### Connecting maps -/

/-- **Tate cohomology commutes with the connecting maps.** Morphisms from the terms of a short
exact sequence `S` of `G`-representations to the restrictions of those of a short exact sequence
`S'` of `H`-representations, whose linear parts commute with the maps of the two sequences,
intertwine the connecting maps of `S` and `S'` in every degree. -/
theorem δ_comp_map {S : ShortComplex (Rep R G)} {S' : ShortComplex (Rep R H)}
    (hS : S.ShortExact) (hS' : S'.ShortExact) {e : G ≃* H}
    (φ₁ : S.X₁ ⟶ Rep.res (e : G →* H) S'.X₁) (φ₂ : S.X₂ ⟶ Rep.res (e : G →* H) S'.X₂)
    (φ₃ : S.X₃ ⟶ Rep.res (e : G →* H) S'.X₃)
    (hf : φ₂.hom.toLinearMap ∘ₗ S.f.hom.toLinearMap = S'.f.hom.toLinearMap ∘ₗ φ₁.hom.toLinearMap)
    (hg : φ₃.hom.toLinearMap ∘ₗ S.g.hom.toLinearMap = S'.g.hom.toLinearMap ∘ₗ φ₂.hom.toLinearMap)
    (r : ℤ) :
    _root_.TateCohomology.δ hS r ≫ _root_.TateCohomology.map e φ₁ (r + 1) =
      _root_.TateCohomology.map e φ₃ r ≫ _root_.TateCohomology.δ hS' r := by
  let Φ : S.map (tateComplexFunctor R G) ⟶ S'.map (tateComplexFunctor R H) :=
    { τ₁ := _root_.TateCohomology.cochainsMap e φ₁
      τ₂ := _root_.TateCohomology.cochainsMap e φ₂
      τ₃ := _root_.TateCohomology.cochainsMap e φ₃
      comm₁₂ := (cochainsMap_naturality φ₁ φ₂ S.f S'.f hf).symm
      comm₂₃ := (cochainsMap_naturality φ₂ φ₃ S.g S'.g hg).symm }
  exact HomologicalComplex.HomologySequence.δ_naturality Φ
    (_root_.TateCohomology.map_tateComplexFunctor_shortExact hS)
    (_root_.TateCohomology.map_tateComplexFunctor_shortExact hS') r (r + 1) rfl

/-- **Tate cohomology of `φ : M ⟶ Res(e)(N)` factors through the restriction of its target**: it
is the coefficient map induced by `φ`, followed by Tate cohomology of the pair `Res(e)(N) → N`. -/
theorem tateCohomologyFunctor_map_comp_map_res {M : Rep R G} {N : Rep R H} {e : G ≃* H}
    (φ : M ⟶ Rep.res (e : G →* H) N) (n : ℤ) :
    (tateCohomologyFunctor n).map φ ≫
        _root_.TateCohomology.map e (Rep.isIntertwiningMap_res N (e : G →* H)).toRes n =
      _root_.TateCohomology.map e φ n := by
  rw [tateCohomologyFunctor_map_comp_map φ (Rep.isIntertwiningMap_res N (e : G →* H)).toRes φ
    (𝟙 N) (by ext; simp) n, CategoryTheory.Functor.map_id, Category.comp_id]

end Degrees

/-! ### Automorphisms acting on trivial coefficients in degrees `0` and `-1` -/

section Trivial

variable [Fintype G] (A : Type u) [AddCommGroup A] [Module R A]

/-- **An automorphism of `G` acts as the identity on `H-hat^0(G, A)`** for the trivial action on
`A`: it is the identity on the invariants `A`. -/
@[simp]
theorem map_trivial_zero_eq_id (α : G ≃* G) :
    _root_.TateCohomology.map α (Rep.isIntertwiningMap_trivial (R := R) A (α : G →* G)).toRes 0 =
      𝟙 (tateCohomology (Rep.trivial R G A) 0) :=
  map_zero_eq_id_of_mapInvariants_eq_id
    (LinearMap.ext fun x ↦ Subtype.ext <| (mapInvariants_apply_coe _ _ x).trans <|
      LinearMap.congr_fun (IsIntertwiningMap.toRes_hom_toLinearMap
        (Rep.isIntertwiningMap_trivial (R := R) A (α : G →* G))) (x : A))

/-- **An automorphism of `G` acts as the identity on `H-hat^(-1)(G, A)`** for the trivial action
on `A`: it is the identity on the elements of norm zero. -/
@[simp]
theorem map_trivial_negOne_eq_id (α : G ≃* G) :
    _root_.TateCohomology.map α
        (Rep.isIntertwiningMap_trivial (R := R) A (α : G →* G)).toRes (-1) =
      𝟙 (tateCohomology (Rep.trivial R G A) (-1)) := by
  have h : mapKerNorm (Rep.isIntertwiningMap_trivial (R := R) A (α : G →* G)).toRes =
      LinearMap.id :=
    LinearMap.ext fun x ↦ Subtype.ext <| (mapKerNorm_apply_coe _ x).trans <|
      LinearMap.congr_fun (IsIntertwiningMap.toRes_hom_toLinearMap
        (Rep.isIntertwiningMap_trivial (R := R) A (α : G →* G))) (x : A)
  rw [← cancel_epi (HNegOneπ _), HNegOneπ_comp_map, h, ModuleCat.ofHom_id, Category.id_comp,
    Category.comp_id]

end Trivial

section Inner

variable [Fintype G]
/-- Inner conjugation by `g`, paired with the coefficient action `M.ρ g`, induces the identity
on Tate cohomology in every degree. For a subgroup, apply this to the restricted representation
and an element of the subgroup (cf. Hochschild–Serre, Ch. I, §2, corollary to Proposition 2). -/
@[simp]
theorem map_inner (g : G) (M : Rep R G) (n : ℤ) :
    _root_.TateCohomology.map (MulAut.conj g) (M.ρ.isIntertwiningMap_conj g).toRes n =
      𝟙 (tateCohomology M n) := by
  have naturality {S : ShortComplex (Rep R G)} (hS : S.ShortExact) (k : ℤ) :
      _root_.TateCohomology.δ hS k ≫
          _root_.TateCohomology.map (MulAut.conj g) (S.X₁.ρ.isIntertwiningMap_conj g).toRes
            (k + 1) =
        _root_.TateCohomology.map (MulAut.conj g) (S.X₃.ρ.isIntertwiningMap_conj g).toRes k ≫
          _root_.TateCohomology.δ hS k :=
    δ_comp_map hS hS (e := MulAut.conj g) (S.X₁.ρ.isIntertwiningMap_conj g).toRes
      (S.X₂.ρ.isIntertwiningMap_conj g).toRes (S.X₃.ρ.isIntertwiningMap_conj g).toRes
      (LinearMap.ext fun v ↦ by simpa using (Rep.hom_comm_apply S.f g v).symm)
      (LinearMap.ext fun v ↦ by simpa using (Rep.hom_comm_apply S.g g v).symm) k
  induction n using Int.inductionOn' (b := 0) generalizing M with
  | zero =>
    refine map_zero_eq_id_of_mapInvariants_eq_id (LinearMap.ext fun v ↦ Subtype.ext ?_)
    exact (mapInvariants_apply_coe _ _ v).trans <|
      (LinearMap.congr_fun (IsIntertwiningMap.toRes_hom_toLinearMap
        (M.ρ.isIntertwiningMap_conj g)) (v : M.V)).trans (v.property g)
  | succ k _ ih =>
    apply (cancel_epi (dimensionShiftUpIso M k).hom).mp
    simpa only [← dimensionShiftUpIso_hom M k, ih, Category.id_comp, Category.comp_id]
      using naturality (Rep.dimensionShiftUpSES_shortExact M) k
  | pred k _ ih =>
    apply (cancel_mono (dimensionShiftDownIso M (k - 1)).hom).mp
    have hk : ∀ A : Rep R G,
        _root_.TateCohomology.map (MulAut.conj g) (A.ρ.isIntertwiningMap_conj g).toRes
          (k - 1 + 1) = 𝟙 _ := by
      rwa [Int.sub_add_cancel]
    simpa only [← dimensionShiftDownIso_hom M (k - 1), hk, Category.id_comp, Category.comp_id]
      using (naturality (Rep.dimensionShiftDownSES_shortExact M) (k - 1)).symm

end Inner

/-- The comparison of ordinary with Tate cohomology in positive degrees is natural in the
coefficients. -/
theorem isoGroupCohomology_inv_map [Fintype G] {X Y : Rep R G} (f : X ⟶ Y) (n : ℕ) [NeZero n]
    (x : groupCohomology X n) :
    ((_root_.TateCohomology.isoGroupCohomology n).app Y).inv
        (groupCohomology.map (MonoidHom.id G) f n x) =
      (tateCohomologyFunctor (n : ℤ)).map f
        (((_root_.TateCohomology.isoGroupCohomology n).app X).inv x) :=
  -- `groupCohomology.functor R G n` acts on morphisms by `map (MonoidHom.id G)`, by definition.
  NatTrans.naturality_apply (_root_.TateCohomology.isoGroupCohomology n).inv f x

/-- A morphism `f` of representations of a finite group sends the Tate class of `x` to the
Tate class of `c` exactly when it sends `x` to `c` in ordinary group cohomology. -/
theorem map_isoGroupCohomology_inv_app_eq_iff [Fintype G] {X Y : Rep R G} (f : X ⟶ Y)
    (n : ℕ) [NeZero n] (x : groupCohomology X n) (c : groupCohomology Y n) :
    ((tateCohomologyFunctor (n : ℤ)).map f).hom
          ((_root_.TateCohomology.isoGroupCohomology n).inv.app X x) =
        (_root_.TateCohomology.isoGroupCohomology n).inv.app Y c ↔
      groupCohomology.map (MonoidHom.id _) f n x = c := by
  let e := _root_.TateCohomology.isoGroupCohomology (R := R) (G := G) n
  have h : ((tateCohomologyFunctor (n : ℤ)).map f).hom (e.inv.app X x) =
      e.inv.app Y (groupCohomology.map (MonoidHom.id _) f n x) :=
    (isoGroupCohomology_inv_map f n x).symm
  rw [h]
  exact (e.app Y).symm.toLinearEquiv.injective.eq_iff

end TateCohomology

end TauCeti
