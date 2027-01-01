/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Bar.Completed.Basic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Bar.Complex
import TauCeti.Algebra.Homology.ModuleCat.CofilteredLimit
import TauCeti.Algebra.Homology.ShortComplex.Basic

/-!
# The completed bar complexes of a pair and their homology

Let `Γ` be a topological group, `H` a subgroup, `I` an ideal of a commutative ring `R` and `M` an
`R`-linear representation of `Γ`. For an open normal subgroup `U` of `Γ` and a natural number `n`,
write `M' = (M ⧸ Iⁿ M)_U`. The bar complexes of the quotient pair `(Γ ⧸ U, HU ⧸ U)` form the short
exact sequence

`0 ⟶ C_*(HU ⧸ U; M') ⟶ C_*(Γ ⧸ U; M') ⟶ C_*(Γ ⧸ U, HU ⧸ U; M') ⟶ 0`.

The **completed bar complexes** of the pair are the inverse limits of these complexes over `U` and
`n`. This file constructs them and shows that they compute what they should when `Γ` is compact with
separately continuous multiplication and the modules `M ⧸ Iⁿ M` are finite, for example when `Γ` is
profinite and `M` is a finitely generated module over `ℤ_p` with `I = (p)`. In that case

* the limits form a short exact sequence, so the completed relative bar complex is a quotient of
  complexes, and there is a long exact sequence of homology;
* the homology of each of the three complexes, in every degree, is the inverse limit of the homology
  of the levels;
* the first homology of the completed relative bar complex is
  `TauCeti.CompletedRelativeBarH1 I H M`, which was defined as the inverse limit of the groups
  `H₁(Γ ⧸ U, HU ⧸ U; M')`.

These statements rest on the exactness of cofiltered limits of finite modules, through
`TauCeti.Algebra.Homology.ModuleCat.CofilteredLimit`.

The first of the three complexes is the limit of the chains of the images `HU ⧸ U` of `H`, with the
coinvariants of `U` as coefficients. It is defined from the pair, and this file does not compare it
with the limit of the chains of the finite quotients of `H`.

## Main definitions

* `TauCeti.levelBarSequence J N H M`: the short exact sequence of bar complexes of the quotient pair
  `(Γ ⧸ N, HN ⧸ N)`, with coefficients in `(M ⧸ J M)_N`.
* `TauCeti.completedRelativeBarSequence I H M`: the completed bar complexes of the pair.
* `TauCeti.completedRelativeBarChains I H M`: the completed relative bar complex.
* `TauCeti.completedRelativeBarSequence.proj`, `TauCeti.completedRelativeBarSequence.of`: the
  projections to the levels, and the map from the bar complexes of the abstract groups.
* `TauCeti.completedRelativeBarSequence.map`: the morphism induced by a continuous map of pairs and
  a map of coefficients.
* `TauCeti.completedRelativeBarSequence.isLimitHomologyπ₁`,
  `TauCeti.completedRelativeBarSequence.isLimitHomologyπ₂`,
  `TauCeti.completedRelativeBarSequence.isLimitHomologyπ₃`: the homology of the completed complexes
  as a limit.
* `TauCeti.completedRelativeBarChains.homologyOneIso`: the isomorphism of the first homology of the
  completed relative bar complex with `TauCeti.CompletedRelativeBarH1 I H M`.

## Main results

* `TauCeti.completedRelativeBarSequence.shortExact`: the completed bar complexes form a short exact
  sequence.
* `TauCeti.completedRelativeBarChains.homologyMap_of_τ₃_comp_homologyOneIso_hom`,
  `TauCeti.completedRelativeBarChains.homologyMap_map_τ₃_comp_homologyOneIso_hom`: `homologyOneIso`
  is compatible with the maps from the homology of the abstract groups, and natural in the pair.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, §§7.1 and 7.4.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex TauCeti.groupHomology

universe u

namespace TauCeti

open RelativeBarH1

variable {R Γ : Type u} [CommRing R] [Group Γ]

/-! ### The levels -/

section Level

variable (J : Ideal R) (N : Subgroup Γ) [N.Normal] (H : Subgroup Γ) (M : Rep.{u} R Γ)

/-- The short exact sequence of bar complexes
`C_*(HN ⧸ N; M') ⟶ C_*(Γ ⧸ N; M') ⟶ C_*(Γ ⧸ N, HN ⧸ N; M')` of a quotient pair, with coefficients in
`M' = (M ⧸ J M)_N`. -/
abbrev levelBarSequence : ShortComplex (ChainComplex (ModuleCat R) ℕ) :=
  relativeBarSequence (H.map (QuotientGroup.mk' N)) (levelCoefficients J N M)

/-- The projection of the bar complexes of a pair `(Γ, H)` onto those of a quotient pair. -/
def toLevelBarSequence : relativeBarSequence H M ⟶ levelBarSequence J N H M :=
  relativeBarSequence.map (QuotientGroup.mk' N) (H.le_comap_map _) (toLevelCoefficients J N M)

lemma toLevelBarSequence_eq_map : toLevelBarSequence J N H M =
    relativeBarSequence.map (QuotientGroup.mk' N) (H.le_comap_map _)
      (toLevelCoefficients J N M) := (rfl)

/-- In degree one, the projection of the bar complexes induces the projection
`TauCeti.RelativeBarH1.toLevel` of `H₁(Γ, H; M)` onto the level. -/
@[reassoc (attr := simp)]
lemma homologyMap_toLevelBarSequence_τ₃_comp_homologyOneIso_hom :
    homologyMap (toLevelBarSequence J N H M).τ₃ 1 ≫
        (relativeBarChains.homologyOneIso (H.map (QuotientGroup.mk' N))
          (levelCoefficients J N M)).hom =
      (relativeBarChains.homologyOneIso H M).hom ≫ ModuleCat.ofHom (toLevel J N H M) := by
  rw [toLevelBarSequence_eq_map, relativeBarSequence.map_τ₃, toLevel_eq_map]
  exact relativeBarChains.homologyMap_comp_homologyOneIso_hom (QuotientGroup.mk' N)
    (H.le_comap_map _) (toLevelCoefficients J N M)

/-- The projection of the bar complexes onto those of a quotient pair is an epimorphism. So
morphisms from the bar complexes of a quotient pair agree as soon as they agree on those of
`(Γ, H)`. -/
instance epi_toLevelBarSequence : Epi (toLevelBarSequence J N H M) := by
  have hu : Function.Surjective (toLevelCoefficients J N M).hom :=
    levelCoefficients.exists_toLevelCoefficients_eq J N
  have : Epi (toLevelCoefficients J N M) := (Rep.epi_iff_surjective _).2 hu
  have : Epi (toLevelBarSequence J N H M).τ₁ := by
    rw [toLevelBarSequence_eq_map, relativeBarSequence.map_τ₁]
    -- The instance is passed explicitly: its type agrees with the expected one only after unfolding
    -- the composite restrictions of the coefficients to `H`.
    refine @epi_leftChainsMap _ _ _ _ _ _ _ _ _ _ ?_ ((Rep.epi_iff_surjective _).2 hu)
    rintro ⟨_, h, hh, rfl⟩
    exact ⟨⟨h, hh⟩, rfl⟩
  have : Epi (toLevelBarSequence J N H M).τ₂ := by
    rw [toLevelBarSequence_eq_map, relativeBarSequence.map_τ₂]
    exact epi_leftChainsMap _ _ (QuotientGroup.mk'_surjective N)
  have := (relativeBarSequence.shortExact (H.map (QuotientGroup.mk' N))
    (levelCoefficients J N M)).epi_g
  exact ShortComplex.epi_of_epi_τ₁_of_epi_τ₂ _

namespace levelBarSequence

variable {J N H M}

variable {G : Type u} [Group G] {J' : Ideal R} {N' : Subgroup G} [N'.Normal] {H' : Subgroup G}
  {M' : Rep.{u} R G}

/-- The map between the bar complexes of two quotient pairs induced by a map of pairs `f`, a map of
coefficients `u` and an inclusion of ideals. -/
def map (hJ : J ≤ J') (f : Γ →* G) (hH : H ≤ H'.comap f) (hN : N ≤ N'.comap f)
    (u : M ⟶ Rep.res f M') : levelBarSequence J N H M ⟶ levelBarSequence J' N' H' M' :=
  relativeBarSequence.map (QuotientGroup.map N N' f hN) (QuotientGroup.map_mk'_le_comap_map f hH hN)
    (levelCoefficients.mapQuotient hJ f hN u)

lemma map_eq_relativeBarSequence_map (hJ : J ≤ J') (f : Γ →* G) (hH : H ≤ H'.comap f)
    (hN : N ≤ N'.comap f) (u : M ⟶ Rep.res f M') : map hJ f hH hN u =
      relativeBarSequence.map (QuotientGroup.map N N' f hN)
        (QuotientGroup.map_mk'_le_comap_map f hH hN) (levelCoefficients.mapQuotient hJ f hN u) :=
  (rfl)

@[reassoc (attr := simp)]
lemma toLevelBarSequence_comp_map (hJ : J ≤ J') (f : Γ →* G) (hH : H ≤ H'.comap f)
    (hN : N ≤ N'.comap f) (u : M ⟶ Rep.res f M') :
    toLevelBarSequence J N H M ≫ map hJ f hH hN u =
      relativeBarSequence.map f hH u ≫ toLevelBarSequence J' N' H' M' :=
  relativeBarSequence.hom_ext <| by
    simp only [toLevelBarSequence_eq_map, map_eq_relativeBarSequence_map, ShortComplex.comp_τ₂,
      relativeBarSequence.map_τ₂]
    exact leftChainsMap_comp_leftChainsMap_of_comm
      (φ' := levelCoefficients.mapQuotient hJ f hN u) (φ := u) (MonoidHom.ext fun _ ↦ rfl)
      (levelCoefficients.mapQuotient_toLevelCoefficients hJ f hN u)

@[simp]
lemma map_id : map (le_refl J) (.id Γ) H.comap_id.ge N.comap_id.ge (𝟙 M) =
    𝟙 (levelBarSequence J N H M) :=
  (cancel_epi (toLevelBarSequence J N H M)).1 <| by
    rw [toLevelBarSequence_comp_map, relativeBarSequence.map_id, Category.id_comp, Category.comp_id]

@[reassoc]
lemma map_comp_map {G' : Type u} [Group G'] {J'' : Ideal R} {N'' : Subgroup G'} [N''.Normal]
    {H'' : Subgroup G'} {M'' : Rep.{u} R G'}
    (hJ : J ≤ J') (f : Γ →* G) (hH : H ≤ H'.comap f) (hN : N ≤ N'.comap f) (u : M ⟶ Rep.res f M')
    (hJ' : J' ≤ J'') (f' : G →* G') (hH' : H' ≤ H''.comap f') (hN' : N' ≤ N''.comap f')
    (u' : M' ⟶ Rep.res f' M'') :
    map hJ f hH hN u ≫ map hJ' f' hH' hN' u' =
      map (H' := H'') (N' := N'') (hJ.trans hJ') (f'.comp f)
        (by rw [← Subgroup.comap_comap]; exact hH.trans (Subgroup.comap_mono hH'))
        (by rw [← Subgroup.comap_comap]; exact hN.trans (Subgroup.comap_mono hN'))
        (u ≫ (Rep.resFunctor f).map u') :=
  (cancel_epi (toLevelBarSequence J N H M)).1 <| by
    rw [toLevelBarSequence_comp_map_assoc, toLevelBarSequence_comp_map,
      relativeBarSequence.map_comp_map_assoc, toLevelBarSequence_comp_map]

/-- In degree one, the maps between the bar complexes of quotient pairs induce the maps
`TauCeti.RelativeBarH1.mapLevel` between the levels. -/
@[reassoc (attr := simp)]
lemma homologyMap_map_τ₃_comp_homologyOneIso_hom (hJ : J ≤ J') (f : Γ →* G)
    (hH : H ≤ H'.comap f) (hN : N ≤ N'.comap f) (u : M ⟶ Rep.res f M') :
    homologyMap (map hJ f hH hN u).τ₃ 1 ≫
        (relativeBarChains.homologyOneIso (H'.map (QuotientGroup.mk' N'))
          (levelCoefficients J' N' M')).hom =
      (relativeBarChains.homologyOneIso (H.map (QuotientGroup.mk' N))
          (levelCoefficients J N M)).hom ≫ ModuleCat.ofHom (mapLevel hJ f hH hN u) := by
  rw [mapLevel_eq_map, map_eq_relativeBarSequence_map, relativeBarSequence.map_τ₃]
  exact relativeBarChains.homologyMap_comp_homologyOneIso_hom ..

section Transition

variable {J₁ J₂ : Ideal R} {N₁ N₂ : Subgroup Γ} [N₁.Normal] [N₂.Normal]

variable (H M) in
/-- The transition map between the bar complexes of two quotient pairs of `(Γ, H)`. -/
def transitionMap (hJ : J ≤ J₁) (hN : N ≤ N₁) :
    levelBarSequence J N H M ⟶ levelBarSequence J₁ N₁ H M :=
  map hJ (.id Γ) H.comap_id.ge (hN.trans N₁.comap_id.ge) (𝟙 M)

lemma transitionMap_eq_map (hJ : J ≤ J₁) (hN : N ≤ N₁) : transitionMap H M hJ hN =
    map hJ (.id Γ) H.comap_id.ge (hN.trans N₁.comap_id.ge) (𝟙 M) := (rfl)

@[reassoc (attr := simp)]
lemma toLevelBarSequence_comp_transitionMap (hJ : J ≤ J₁) (hN : N ≤ N₁) :
    toLevelBarSequence J N H M ≫ transitionMap H M hJ hN = toLevelBarSequence J₁ N₁ H M := by
  rw [transitionMap_eq_map, toLevelBarSequence_comp_map, relativeBarSequence.map_id,
    Category.id_comp]

@[simp]
lemma transitionMap_refl :
    transitionMap H M (le_refl J) (le_refl N) = 𝟙 (levelBarSequence J N H M) :=
  (cancel_epi (toLevelBarSequence J N H M)).1 <| by simp

@[reassoc (attr := simp)]
lemma transitionMap_comp_transitionMap (hJ : J ≤ J₁) (hN : N ≤ N₁) (hJ' : J₁ ≤ J₂)
    (hN' : N₁ ≤ N₂) :
    transitionMap H M hJ hN ≫ transitionMap H M hJ' hN' =
      transitionMap H M (hJ.trans hJ') (hN.trans hN') :=
  (cancel_epi (toLevelBarSequence J N H M)).1 <| by simp

/-- The transition maps commute with the maps induced by a map of pairs. -/
@[reassoc]
lemma transitionMap_comp_map {J₁' : Ideal R} {N₁' : Subgroup G} [N₁'.Normal] (hJ : J ≤ J₁)
    (hN : N ≤ N₁) (hJ' : J' ≤ J₁') (hN' : N' ≤ N₁') (hJJ' : J ≤ J') (h₁ : J₁ ≤ J₁') (f : Γ →* G)
    (hH : H ≤ H'.comap f) (hNN' : N ≤ N'.comap f) (hN₁ : N₁ ≤ N₁'.comap f) (u : M ⟶ Rep.res f M') :
    transitionMap H M hJ hN ≫ map h₁ f hH hN₁ u =
      map hJJ' f hH hNN' u ≫ transitionMap H' M' hJ' hN' :=
  (cancel_epi (toLevelBarSequence J N H M)).1 <| by simp

/-- In degree one, the transition maps between the bar complexes induce the transition maps
`TauCeti.RelativeBarH1.transitionMap` between the levels. -/
@[reassoc (attr := simp)]
lemma homologyMap_transitionMap_τ₃_comp_homologyOneIso_hom (hJ : J ≤ J₁) (hN : N ≤ N₁) :
    homologyMap (transitionMap H M hJ hN).τ₃ 1 ≫
        (relativeBarChains.homologyOneIso (H.map (QuotientGroup.mk' N₁))
          (levelCoefficients J₁ N₁ M)).hom =
      (relativeBarChains.homologyOneIso (H.map (QuotientGroup.mk' N))
          (levelCoefficients J N M)).hom ≫ ModuleCat.ofHom (RelativeBarH1.transitionMap hJ hN) := by
  rw [transitionMap_eq_map, transitionMap_eq_mapLevel]
  exact homologyMap_map_τ₃_comp_homologyOneIso_hom ..

end Transition

end levelBarSequence

end Level

/-! ### The completed bar complexes -/

variable [TopologicalSpace Γ] (I : Ideal R) (H : Subgroup Γ) (M : Rep.{u} R Γ)

/-- The inverse system of the short exact sequences of bar complexes of the pairs
`(Γ ⧸ U, HU ⧸ U)`, with coefficients in `(M ⧸ Iⁿ M)_U`, over the open normal subgroups `U` and the
natural numbers `n`. -/
@[expose, simps]
def levelBarSequenceFunctor :
    OpenNormalSubgroup Γ × ℕᵒᵈ ⥤ ShortComplex (ChainComplex (ModuleCat R) ℕ) where
  obj p := levelBarSequence (I ^ p.2.ofDual) p.1.toSubgroup H M
  map f := levelBarSequence.transitionMap H M (Ideal.pow_le_pow_right f.2.le) f.1.le
  map_id _ := levelBarSequence.transitionMap_refl
  map_comp _ _ := (levelBarSequence.transitionMap_comp_transitionMap ..).symm

/-- **The completed bar complexes of a pair** `(Γ, H)` with coefficients in `M`: the inverse limit
of the sequences `C_*(HU ⧸ U; M') ⟶ C_*(Γ ⧸ U; M') ⟶ C_*(Γ ⧸ U, HU ⧸ U; M')` over the open normal
subgroups `U` of `Γ` and the natural numbers `n`, where `M' = (M ⧸ Iⁿ M)_U`. -/
def completedRelativeBarSequence : ShortComplex (ChainComplex (ModuleCat R) ℕ) :=
  limit (levelBarSequenceFunctor I H M)

/-- **The completed relative bar complex** of a pair `(Γ, H)` with coefficients in `M`: the inverse
limit of the relative bar complexes `C_*(Γ ⧸ U, HU ⧸ U; (M ⧸ Iⁿ M)_U)`. If the coefficients
`M ⧸ Iⁿ M` are finite and `Γ` is profinite, it is a quotient of complexes, by
`TauCeti.completedRelativeBarSequence.shortExact`. -/
abbrev completedRelativeBarChains : ChainComplex (ModuleCat R) ℕ :=
  (completedRelativeBarSequence I H M).X₃

namespace completedRelativeBarSequence

/-- The projection of the completed bar complexes to a level. -/
def proj (U : OpenNormalSubgroup Γ) (n : ℕ) :
    completedRelativeBarSequence I H M ⟶ levelBarSequence (I ^ n) U.toSubgroup H M :=
  limit.π (levelBarSequenceFunctor I H M) (U, OrderDual.toDual n)

@[reassoc (attr := simp)]
lemma proj_comp_transitionMap {U V : OpenNormalSubgroup Γ} (hUV : U ≤ V) {m n : ℕ} (hmn : m ≤ n) :
    proj I H M U n ≫ levelBarSequence.transitionMap H M (Ideal.pow_le_pow_right hmn) hUV =
      proj I H M V m :=
  let f : ((U, OrderDual.toDual n) : OpenNormalSubgroup Γ × ℕᵒᵈ) ⟶ (V, OrderDual.toDual m) :=
    (homOfLE hUV, homOfLE hmn)
  limit.w (levelBarSequenceFunctor I H M) f

/-- The completed bar complexes, with their projections, as a cone over the levels. -/
@[expose, simps]
def cone : Cone (levelBarSequenceFunctor I H M) where
  pt := completedRelativeBarSequence I H M
  π :=
    { app := fun p ↦ proj I H M p.1 p.2.ofDual
      naturality := fun _ _ f ↦ (Category.id_comp _).trans
        (proj_comp_transitionMap I H M f.1.le f.2.le).symm }

/-- The completed bar complexes are the limit of the levels. -/
def isLimitCone : IsLimit (cone I H M) :=
  (limit.isLimit _).ofIsoLimit (Cone.ext (Iso.refl _) fun _ ↦ (Category.id_comp _).symm)

variable {I H M}

@[ext]
lemma hom_ext {S : ShortComplex (ChainComplex (ModuleCat R) ℕ)}
    {φ ψ : S ⟶ completedRelativeBarSequence I H M}
    (h : ∀ U n, φ ≫ proj I H M U n = ψ ≫ proj I H M U n) : φ = ψ :=
  (isLimitCone I H M).hom_ext fun p ↦ h p.1 p.2.ofDual

section Lift

variable {S : ShortComplex (ChainComplex (ModuleCat R) ℕ)}
  (a : ∀ (U : OpenNormalSubgroup Γ) (n : ℕ), S ⟶ levelBarSequence (I ^ n) U.toSubgroup H M)
  (ha : ∀ ⦃U V : OpenNormalSubgroup Γ⦄ (hUV : U ≤ V) ⦃m n : ℕ⦄ (hmn : m ≤ n),
    a U n ≫ levelBarSequence.transitionMap H M (Ideal.pow_le_pow_right hmn) hUV = a V m)

/-- The morphism to the completed bar complexes defined by a compatible family of morphisms to the
levels. -/
def lift : S ⟶ completedRelativeBarSequence I H M :=
  (isLimitCone I H M).lift
    { pt := S
      π :=
        { app := fun p ↦ a p.1 p.2.ofDual
          naturality := fun _ _ f ↦ (Category.id_comp _).trans (ha f.1.le f.2.le).symm } }

@[reassoc (attr := simp)]
lemma lift_comp_proj (U : OpenNormalSubgroup Γ) (n : ℕ) : lift a ha ≫ proj I H M U n = a U n :=
  (isLimitCone I H M).fac _ (U, OrderDual.toDual n)

end Lift

variable (I H M) in
/-- The map from the bar complexes of the abstract groups to the completed ones. -/
def of : relativeBarSequence H M ⟶ completedRelativeBarSequence I H M :=
  lift (fun U n ↦ toLevelBarSequence (I ^ n) U.toSubgroup H M) fun _ _ _ _ _ _ ↦
    levelBarSequence.toLevelBarSequence_comp_transitionMap _ _

@[reassoc (attr := simp)]
lemma of_comp_proj (U : OpenNormalSubgroup Γ) (n : ℕ) :
    of I H M ≫ proj I H M U n = toLevelBarSequence (I ^ n) U.toSubgroup H M :=
  lift_comp_proj ..

/-! ### Functoriality -/

section Functoriality

variable {Γ' Γ'' : Type u} [Group Γ'] [TopologicalSpace Γ'] [Group Γ''] [TopologicalSpace Γ'']
  {H' : Subgroup Γ'} {H'' : Subgroup Γ''} {M' : Rep.{u} R Γ'} {M'' : Rep.{u} R Γ''}

variable (I) in
/-- **Functoriality of the completed bar complexes**: a continuous homomorphism `f : Γ →* Γ'` with
`f(H) ≤ H'` and a coefficient map `u : M ⟶ Res_f M'` induce a morphism of sequences. Its projection
to the level at `U` factors through the level at the open normal subgroup `f⁻¹(U)`. -/
def map (f : Γ →* Γ') (hf : Continuous f) (hH : H ≤ H'.comap f) (u : M ⟶ Rep.res f M') :
    completedRelativeBarSequence I H M ⟶ completedRelativeBarSequence I H' M' :=
  lift (fun U n ↦ proj I H M (U.comap f hf) n ≫
      levelBarSequence.map le_rfl f hH (U.toSubgroup_comap f hf).le u)
    fun U V hUV m n hmn ↦ by
      have h := OpenNormalSubgroup.comap_mono f hf hUV
      rw [Category.assoc, ← levelBarSequence.transitionMap_comp_map
        (Ideal.pow_le_pow_right hmn) h _ hUV _ le_rfl f hH _ (V.toSubgroup_comap f hf).le u,
        proj_comp_transitionMap_assoc I H M h hmn]

@[reassoc (attr := simp)]
lemma map_comp_proj (f : Γ →* Γ') (hf : Continuous f) (hH : H ≤ H'.comap f) (u : M ⟶ Rep.res f M')
    (U : OpenNormalSubgroup Γ') (n : ℕ) :
    map I f hf hH u ≫ proj I H' M' U n = proj I H M (U.comap f hf) n ≫
      levelBarSequence.map le_rfl f hH (U.toSubgroup_comap f hf).le u :=
  lift_comp_proj ..

@[reassoc (attr := simp)]
lemma of_comp_map (f : Γ →* Γ') (hf : Continuous f) (hH : H ≤ H'.comap f)
    (u : M ⟶ Rep.res f M') :
    of I H M ≫ map I f hf hH u = relativeBarSequence.map f hH u ≫ of I H' M' :=
  hom_ext fun U n ↦ by simp

@[simp]
lemma map_id : map I (.id Γ) continuous_id H.comap_id.ge (𝟙 M) =
    𝟙 (completedRelativeBarSequence I H M) :=
  hom_ext fun U n ↦ by
    have hU := (U.toSubgroup_comap (.id Γ) continuous_id).le.trans U.toSubgroup.comap_id.le
    rw [map_comp_proj, Category.id_comp, ← levelBarSequence.transitionMap_eq_map le_rfl hU]
    exact proj_comp_transitionMap I H M hU le_rfl

@[reassoc]
lemma map_comp_map (f : Γ →* Γ') (hf : Continuous f) (hH : H ≤ H'.comap f) (u : M ⟶ Rep.res f M')
    (f' : Γ' →* Γ'') (hf' : Continuous f') (hH' : H' ≤ H''.comap f') (u' : M' ⟶ Rep.res f' M'') :
    map I f hf hH u ≫ map I f' hf' hH' u' =
      map (H' := H'') I (f'.comp f) (hf'.comp hf)
        (by rw [← Subgroup.comap_comap]; exact hH.trans (Subgroup.comap_mono hH'))
        (u ≫ (Rep.resFunctor f).map u') :=
  hom_ext fun U n ↦ by
    rw [Category.assoc, map_comp_proj, map_comp_proj_assoc, levelBarSequence.map_comp_map,
      map_comp_proj]
    -- The preimage of `U` under `f'.comp f` is by definition that of `U` under `f'` and then `f`.
    rfl

end Functoriality

/-! ### Exactness and homology for profinite groups and finite coefficients -/

section Finite

variable [CompactSpace Γ] [SeparatelyContinuousMul Γ]

section Level

variable (I H M) (U : OpenNormalSubgroup Γ) (n : ℕ)
  [Finite (M.V ⧸ (I ^ n • ⊤ : Submodule R M.V))] (i : ℕ)

private lemma finite_X₁_X :
    Finite ((levelBarSequence (I ^ n) U.toSubgroup H M).X₁.X i) :=
  have : Finite (levelCoefficients (I ^ n) U.toSubgroup M).V := inferInstance
  inferInstanceAs (Finite ((leftInhomogeneousChains (Rep.res (H.map _).subtype _)).X i))

private lemma finite_X₂_X :
    Finite ((levelBarSequence (I ^ n) U.toSubgroup H M).X₂.X i) :=
  inferInstanceAs (Finite ((leftInhomogeneousChains (levelCoefficients _ _ _)).X i))

private lemma finite_X₃_X :
    Finite ((levelBarSequence (I ^ n) U.toSubgroup H M).X₃.X i) :=
  inferInstanceAs (Finite ((relativeBarChains _ (levelCoefficients _ _ _)).X i))

end Level

variable (I H M) [∀ n : ℕ, Finite (M.V ⧸ (I ^ n • ⊤ : Submodule R M.V))]

/-- **The completed bar complexes of a pair form a short exact sequence**, if `Γ` is compact with
separately continuous multiplication and the modules `M ⧸ Iⁿ M` are finite. So the completed
relative bar complex is the quotient of the completed bar complex of `Γ` by that of the images of
`H`, and there is a long exact homology sequence,
`CategoryTheory.ShortComplex.ShortExact.homology_exact₁` and its companions. -/
theorem shortExact : (completedRelativeBarSequence I H M).ShortExact :=
  HomologicalComplex.shortExact_pt_of_isLimit_of_finite (isLimitCone I H M)
    (fun _ ↦ relativeBarSequence.shortExact _ _) fun p ↦ finite_X₁_X I H M p.1 p.2.ofDual

/-- Homology commutes with the limit defining one of the three completed complexes, which `P`
selects. -/
private def isLimitHomology (P : ShortComplex (ChainComplex (ModuleCat R) ℕ) ⥤
      ChainComplex (ModuleCat R) ℕ) [PreservesLimit (levelBarSequenceFunctor I H M) P]
    (h : ∀ (U : OpenNormalSubgroup Γ) (n i : ℕ),
      Finite ((P.obj (levelBarSequence (I ^ n) U.toSubgroup H M)).X i)) (i : ℕ) :
    IsLimit ((P ⋙ homologyFunctor (ModuleCat R) _ i).mapCone (cone I H M)) :=
  have := HomologicalComplex.preservesLimit_homologyFunctor_of_finite (i := i)
    (F := levelBarSequenceFunctor I H M ⋙ P) fun p ↦ h p.1 p.2.ofDual _
  isLimitOfPreserves (homologyFunctor (ModuleCat R) _ i) (isLimitOfPreserves P (isLimitCone I H M))

/-- The homology of the first completed bar complex is the limit of the homology groups
`Hᵢ(HU ⧸ U; (M ⧸ Iⁿ M)_U)`. -/
def isLimitHomologyπ₁ (i : ℕ) :
    IsLimit ((ShortComplex.π₁ ⋙ homologyFunctor (ModuleCat R) _ i).mapCone (cone I H M)) :=
  isLimitHomology I H M ShortComplex.π₁ (fun U n ↦ finite_X₁_X I H M U n) i

/-- The homology of the completed bar complex of `Γ` is the limit of the homology groups
`Hᵢ(Γ ⧸ U; (M ⧸ Iⁿ M)_U)`. -/
def isLimitHomologyπ₂ (i : ℕ) :
    IsLimit ((ShortComplex.π₂ ⋙ homologyFunctor (ModuleCat R) _ i).mapCone (cone I H M)) :=
  isLimitHomology I H M ShortComplex.π₂ (fun U n ↦ finite_X₂_X I H M U n) i

/-- **The homology of the completed relative bar complex** is the limit of the relative homology
groups `Hᵢ(Γ ⧸ U, HU ⧸ U; (M ⧸ Iⁿ M)_U)`. -/
def isLimitHomologyπ₃ (i : ℕ) :
    IsLimit ((ShortComplex.π₃ ⋙ homologyFunctor (ModuleCat R) _ i).mapCone (cone I H M)) :=
  isLimitHomology I H M ShortComplex.π₃ (fun U n ↦ finite_X₃_X I H M U n) i

end Finite

end completedRelativeBarSequence

/-! ### The first homology -/

namespace completedRelativeBarChains

variable [CompactSpace Γ] [SeparatelyContinuousMul Γ]
  [∀ n : ℕ, Finite (M.V ⧸ (I ^ n • ⊤ : Submodule R M.V))]

/-- **The first homology of the completed relative bar complex is the completed relative homology**
`TauCeti.CompletedRelativeBarH1 I H M`, the inverse limit of the groups
`H₁(Γ ⧸ U, HU ⧸ U; (M ⧸ Iⁿ M)_U)`. -/
def homologyOneIso : (completedRelativeBarChains I H M).homology 1 ≅
    ModuleCat.of R (CompletedRelativeBarH1 I H M) :=
  (completedRelativeBarSequence.isLimitHomologyπ₃ I H M 1).conePointsIsoOfNatIso
    (CompletedRelativeBarH1.isLimitCone I H M) <|
    NatIso.ofComponents (fun _ ↦ relativeBarChains.homologyOneIso _ _) fun _ ↦
      levelBarSequence.homologyMap_transitionMap_τ₃_comp_homologyOneIso_hom _ _

@[reassoc (attr := simp)]
lemma homologyOneIso_hom_comp_proj (U : OpenNormalSubgroup Γ) (n : ℕ) :
    (homologyOneIso I H M).hom ≫ ModuleCat.ofHom (CompletedRelativeBarH1.proj I H M U n) =
      homologyMap (completedRelativeBarSequence.proj I H M U n).τ₃ 1 ≫
        (relativeBarChains.homologyOneIso (H.map (QuotientGroup.mk' U.toSubgroup))
          (levelCoefficients (I ^ n) U.toSubgroup M)).hom :=
  IsLimit.conePointsIsoOfNatIso_hom_comp _ _ _ (U, OrderDual.toDual n)

/-- A morphism `φ` to the completed bar complexes, followed by `homologyOneIso` and the projection
to a level, is computed by the composite of `φ` with the projection of the bar complexes. -/
@[reassoc]
lemma homologyMap_τ₃_comp_homologyOneIso_hom_comp_proj
    {S : ShortComplex (ChainComplex (ModuleCat R) ℕ)} (φ : S ⟶ completedRelativeBarSequence I H M)
    (U : OpenNormalSubgroup Γ) (n : ℕ) :
    homologyMap φ.τ₃ 1 ≫ (homologyOneIso I H M).hom ≫
        ModuleCat.ofHom (CompletedRelativeBarH1.proj I H M U n) =
      homologyMap (φ ≫ completedRelativeBarSequence.proj I H M U n).τ₃ 1 ≫
        (relativeBarChains.homologyOneIso (H.map (QuotientGroup.mk' U.toSubgroup))
          (levelCoefficients (I ^ n) U.toSubgroup M)).hom := by
  rw [homologyOneIso_hom_comp_proj, ShortComplex.comp_τ₃, homologyMap_comp, Category.assoc]

/-- The isomorphism `homologyOneIso` is compatible with the maps from the relative homology of the
abstract groups. -/
@[reassoc (attr := simp)]
lemma homologyMap_of_τ₃_comp_homologyOneIso_hom :
    homologyMap (completedRelativeBarSequence.of I H M).τ₃ 1 ≫ (homologyOneIso I H M).hom =
      (relativeBarChains.homologyOneIso H M).hom ≫
        ModuleCat.ofHom (CompletedRelativeBarH1.of I H M) :=
  CompletedRelativeBarH1.moduleCat_hom_ext fun U n ↦ by
    have h : ModuleCat.ofHom (CompletedRelativeBarH1.of I H M) ≫
        ModuleCat.ofHom (CompletedRelativeBarH1.proj I H M U n) =
          ModuleCat.ofHom (toLevel (I ^ n) U.toSubgroup H M) :=
      ModuleCat.hom_ext <| LinearMap.ext <| CompletedRelativeBarH1.proj_of U n
    simp only [Category.assoc, homologyMap_τ₃_comp_homologyOneIso_hom_comp_proj, h,
      completedRelativeBarSequence.of_comp_proj,
      homologyMap_toLevelBarSequence_τ₃_comp_homologyOneIso_hom]

variable {I H M} in
/-- The isomorphism `homologyOneIso` is natural in the pair. -/
@[reassoc (attr := simp)]
theorem homologyMap_map_τ₃_comp_homologyOneIso_hom {Γ' : Type u} [Group Γ'] [TopologicalSpace Γ']
    [CompactSpace Γ'] [SeparatelyContinuousMul Γ'] {H' : Subgroup Γ'} {M' : Rep.{u} R Γ'}
    [∀ n : ℕ, Finite (M'.V ⧸ (I ^ n • ⊤ : Submodule R M'.V))]
    (f : Γ →* Γ') (hf : Continuous f) (hH : H ≤ H'.comap f) (u : M ⟶ Rep.res f M') :
    homologyMap (completedRelativeBarSequence.map I f hf hH u).τ₃ 1 ≫
        (homologyOneIso I H' M').hom =
      (homologyOneIso I H M).hom ≫
        ModuleCat.ofHom (CompletedRelativeBarH1.map I f hf hH u).toLinearMap :=
  CompletedRelativeBarH1.moduleCat_hom_ext fun U n ↦ by
    have h : ModuleCat.ofHom (CompletedRelativeBarH1.map I f hf hH u).toLinearMap ≫
        ModuleCat.ofHom (CompletedRelativeBarH1.proj I H' M' U n) =
          ModuleCat.ofHom (CompletedRelativeBarH1.proj I H M (U.comap f hf) n) ≫
            ModuleCat.ofHom (mapLevel le_rfl f hH (U.toSubgroup_comap f hf).le u) :=
      ModuleCat.hom_ext <| LinearMap.ext <| CompletedRelativeBarH1.proj_map f hf hH u U n
    simp only [Category.assoc, homologyMap_τ₃_comp_homologyOneIso_hom_comp_proj, h,
      completedRelativeBarSequence.map_comp_proj, ShortComplex.comp_τ₃, homologyMap_comp,
      homologyOneIso_hom_comp_proj_assoc,
      levelBarSequence.homologyMap_map_τ₃_comp_homologyOneIso_hom]

end completedRelativeBarChains

end TauCeti
