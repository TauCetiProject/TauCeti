/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.LevelSystem.Trace

/-!
# Towers with transfers

Let `G` be a topological group and `T` a covariant functor from the coset spaces `G ⧸ K`, for `K`
compact open, to a preadditive category `D`. An example is the compactly supported cohomology of a
tower `X_K` of spaces with finite étale transition maps, with values in a derived category: for
`K ≤ L` the trace of `X_K → X_L` is a map `T(K) ⟶ T(L)`. The pullback along `X_K → X_L` is a map
`T(L) ⟶ T(K)` in the other direction. This file axiomatizes such maps as a *transfer* on `T`.

For an object `Y` of `D`, the modules `Hom(T(K), Y)` form a level system, and a transfer on `T`
gives a trace on it. The relations of a transfer are imposed in `D`. So when `D` is a derived
category, they are only required to hold there, not for chosen complexes.

## Main definitions

* `TauCeti.CosetSpaceCat.Transfer T`: a transfer on a functor `T` on the coset spaces.
* `TauCeti.CosetSpaceCat.Transfer.map`: the image of a transfer under an additive functor.
* `TauCeti.LevelSystem.ofLinearYoneda A T Y`: the level system `K ↦ Hom(T(K), Y)`.
* `TauCeti.CosetSpaceCat.Transfer.homTrace`: the trace on `K ↦ Hom(T(K), Y)` given by precomposition
  with the transfers of `T`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3,
  pp. 324–326.
-/

public section

open CategoryTheory Opposite

universe u v v₁ u₁ v₂ u₂

namespace TauCeti

variable {G : Type v} [Group G] [TopologicalSpace G]

namespace CosetSpaceCat

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D]

/-- A **transfer** on a functor `T` from the coset spaces `G ⧸ K` to a preadditive category: maps
`T(L) ⟶ T(K)` for `K ≤ L`, in the direction opposite to the transition maps `T(K) ⟶ T(L)`, with the
formal properties of the pullback maps on the compactly supported cohomology of a tower of finite
étale coverings of degree `[L : K]` which are torsors under `L / K` for `K` normal in `L`. -/
@[ext]
structure Transfer (T : CosetSpaceCat G ⥤ D) where
  /-- The transfer `T(L) ⟶ T(K)` for `K ≤ L`. -/
  transfer {K L : CompactOpenSubgroup G} (h : K ≤ L) : T.obj ⟨L⟩ ⟶ T.obj ⟨K⟩
  /-- The transfer is transitive. -/
  transfer_comp_transfer {K L M : CompactOpenSubgroup G} (h : K ≤ L) (h' : L ≤ M) :
    transfer h' ≫ transfer h = transfer (h.trans h')
  /-- The transfer commutes with translation by the elements of `G`. -/
  transfer_comp_map_homMk {K L K' L' : CompactOpenSubgroup G} (h : K ≤ L) (h' : K' ≤ L') (g : G)
    (hK : ∀ k, k ∈ K' ↔ g⁻¹ * k * g ∈ K) (hL : ∀ k, k ∈ L' ↔ g⁻¹ * k * g ∈ L) :
    transfer h' ≫ T.map (homMk (K := ⟨K'⟩) (L := ⟨K⟩) g fun k ↦ (hK k).1) =
      T.map (homMk (K := ⟨L'⟩) (L := ⟨L⟩) g fun k ↦ (hL k).1) ≫ transfer h
  /-- The transfer followed by the transition map is multiplication by the index. -/
  transfer_comp_map_homMk_one {K L : CompactOpenSubgroup G} (h : K ≤ L) :
    transfer h ≫ T.map (homMk (K := ⟨K⟩) (L := ⟨L⟩) 1 fun k hk ↦ by simpa using h hk) =
      K.toSubgroup.relIndex L.toSubgroup • 𝟙 (T.obj ⟨L⟩)
  /-- The transition map followed by the transfer is the sum of the translations by the elements of
  `L / K`, for `K` normalized by `L`. -/
  map_homMk_one_comp_transfer {K L : CompactOpenSubgroup G} (h : K ≤ L)
    (hn : L.toSubgroup ≤ Subgroup.normalizer (K.toSubgroup : Set G))
    [Fintype (L.toSubgroup ⧸ K.toSubgroup.subgroupOf L.toSubgroup)] :
    T.map (homMk (K := ⟨K⟩) (L := ⟨L⟩) 1 fun k hk ↦ by simpa using h hk) ≫ transfer h =
      ∑ q : L.toSubgroup ⧸ K.toSubgroup.subgroupOf L.toSubgroup,
        T.map (homMk (K := ⟨K⟩) (L := ⟨K⟩) (q.out : G) fun k ↦
          (Subgroup.mem_normalizer_iff''.1 (hn q.out.property) k).1)

namespace Transfer

attribute [reassoc (attr := simp)] transfer_comp_transfer transfer_comp_map_homMk_one
attribute [reassoc] transfer_comp_map_homMk map_homMk_one_comp_transfer

variable {T : CosetSpaceCat G ⥤ D} (S : Transfer T)

/-- The transfer from a level to itself is the identity. -/
@[simp]
theorem transfer_self {K : CompactOpenSubgroup G} (h : K ≤ K) : S.transfer h = 𝟙 _ := by
  have := S.transfer_comp_map_homMk_one h
  rwa [homMk_eq_id (K := ⟨K⟩) (one_mem K), T.map_id, Category.comp_id, Subgroup.relIndex_self,
    one_smul] at this

/-- The image of a transfer under an additive functor. -/
def map {E : Type u₂} [Category.{v₂} E] [Preadditive E] (Φ : D ⥤ E) [Φ.Additive] :
    Transfer (T ⋙ Φ) where
  transfer h := Φ.map (S.transfer h)
  transfer_comp_transfer h h' := by rw [← Φ.map_comp, S.transfer_comp_transfer]
  transfer_comp_map_homMk h h' g hK hL := by
    simp only [Functor.comp_map, ← Φ.map_comp, S.transfer_comp_map_homMk h h' g hK hL]
  transfer_comp_map_homMk_one h := by
    simp only [Functor.comp_map, ← Φ.map_comp, S.transfer_comp_map_homMk_one h, Φ.map_nsmul,
      Φ.map_id, Functor.comp_obj]
  map_homMk_one_comp_transfer h hn _ := by
    simp only [Functor.comp_map, ← Φ.map_comp, S.map_homMk_one_comp_transfer h hn, Φ.map_sum]

/-- The transfers of the image of a transfer under `Φ` are the images of the transfers. -/
@[simp]
theorem map_transfer {E : Type u₂} [Category.{v₂} E] [Preadditive E] (Φ : D ⥤ E) [Φ.Additive]
    {K L : CompactOpenSubgroup G} (h : K ≤ L) : (S.map Φ).transfer h = Φ.map (S.transfer h) :=
  (rfl)

end Transfer

end CosetSpaceCat

variable (A : Type u) [Ring A] {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear A D]
  (T : CosetSpaceCat G ⥤ D) (Y : D)

namespace LevelSystem

/-- For a functor `T` from the coset spaces to an `A`-linear category `D` and an object `Y` of `D`,
the level system `K ↦ Hom(T(K), Y)`. -/
abbrev ofLinearYoneda : LevelSystem.{v₁} A G :=
  T.op ⋙ (linearYoneda A D).obj Y

/-- The value at the level `K` of the level system `K ↦ Hom(T(K), Y)`. -/
def ofLinearYonedaEquiv (K : CompactOpenSubgroup G) :
    (ofLinearYoneda A T Y).level K ≃ₗ[A] (T.obj ⟨K⟩ ⟶ Y) :=
  .refl A _

/-- On the level system `K ↦ Hom(T(K), Y)`, the element `g` acts by precomposition with the map that
`g` induces on `T`. -/
@[simp]
theorem ofLinearYonedaEquiv_res {K L : CompactOpenSubgroup G} (g : G) (h : ∀ k ∈ K, g⁻¹ * k * g ∈ L)
    (x : (ofLinearYoneda A T Y).level L) :
    ofLinearYonedaEquiv A T Y K ((ofLinearYoneda A T Y).res g h x) =
      T.map (CosetSpaceCat.homMk (K := ⟨K⟩) (L := ⟨L⟩) g h) ≫ ofLinearYonedaEquiv A T Y L x := by
  rw [← map_homMk_op]
  -- The equivalences `ofLinearYonedaEquiv` are identities by definition.
  rfl

/-- On the level systems `K ↦ Hom(T(K), Y)`, a morphism `f : Y ⟶ Y'` acts by composition
with `f`. -/
-- Not a `simp` lemma: `simp` evaluates the whiskered transformation on `x` first, so the left-hand
-- side is not in normal form.
theorem ofLinearYonedaEquiv_whiskerLeft_linearYoneda_map {Y Y' : D} (f : Y ⟶ Y')
    (K : CompactOpenSubgroup G) (x : (ofLinearYoneda A T Y).level K) :
    ofLinearYonedaEquiv A T Y' K
        (((Functor.whiskerLeft T.op ((linearYoneda A D).map f)).app (op ⟨K⟩)).hom x) =
      ofLinearYonedaEquiv A T Y K x ≫ f :=
  (rfl)

end LevelSystem

open LevelSystem

variable {T} in
/-- A transfer on `T` gives a trace on the level system `K ↦ Hom(T(K), Y)`, by precomposition. -/
def CosetSpaceCat.Transfer.homTrace (S : CosetSpaceCat.Transfer T) :
    (ofLinearYoneda A T Y).Trace where
  tr {K L} h := (ofLinearYonedaEquiv A T Y L).symm.toLinearMap ∘ₗ
    Linear.leftComp A Y (S.transfer h) ∘ₗ (ofLinearYonedaEquiv A T Y K).toLinearMap
  tr_tr {K L M} h h' x := (ofLinearYonedaEquiv A T Y M).injective <| by simp
  tr_res {K L K' L'} h h' g hK hL x := (ofLinearYonedaEquiv A T Y L').injective <| by
    simp [S.transfer_comp_map_homMk_assoc h h' g hK hL]
  tr_pull {K L} h x := (ofLinearYonedaEquiv A T Y L).injective <| by simp
  pull_tr {K L} h hn _ x := (ofLinearYonedaEquiv A T Y K).injective <| by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      Linear.leftComp_apply, ofLinearYonedaEquiv_res, Representation.relNorm_apply, map_sum,
      MonoidHom.comp_apply, normalizerRep_apply, S.map_homMk_one_comp_transfer_assoc h hn,
      Preadditive.sum_comp, Subgroup.coe_inclusion]

variable {T} in
/-- The trace on `K ↦ Hom(T(K), Y)` is precomposition with the transfer of `T`. -/
@[simp]
theorem CosetSpaceCat.Transfer.ofLinearYonedaEquiv_homTrace_tr (S : CosetSpaceCat.Transfer T)
    {K L : CompactOpenSubgroup G} (h : K ≤ L) (x : (ofLinearYoneda A T Y).level K) :
    ofLinearYonedaEquiv A T Y L ((S.homTrace A Y).tr h x) =
      S.transfer h ≫ ofLinearYonedaEquiv A T Y K x := by
  simp [homTrace]

end TauCeti
