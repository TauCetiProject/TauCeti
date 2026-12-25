/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopPair
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Separation.Regular
public import TauCeti.Topology.Category.TopCat.ClosedEmbedding

import TauCeti.Topology.Category.TopPair

/-!
# The pointed quotient of a topological pair

For a pair `(X, B)`, `TopPair.ordinaryPairQuotient` collapses `B` and a separately added point
in `X ⊔ *` to one basepoint. It is the topological pushout of `X ← B → *`, so its topology
is the quotient topology and its maps are determined by their values on `X` and the basepoint.
In particular, when `B` is empty the result is `X` with a disjoint basepoint.

The collapse map, its fibres, the universal mapping property, and functoriality in maps of
pairs are supplied here. These are the carrier and map interfaces used to compare relative
invariants with reduced invariants of a quotient, including pairs with empty subspace.

The construction uses Mathlib's topological pushouts and their preservation by the forgetful
functor to types.

When the ambient space is compact, so is the quotient
(`TopPair.compactSpace_ordinaryPairQuotient`), and a map onto a Hausdorff space that collapses
exactly the subspace, is injective off it and reaches every point except possibly the image of the
subspace induces a homeomorphism from the quotient (`TopPair.ordinaryPairQuotientHomeomorph`).
This is how concrete quotients, such as spheres obtained by collapsing cubes, are recognized.
The quotient of a regular Hausdorff space by a closed subset is Hausdorff
(`IsClosed.t2Space_ordinaryPairQuotient`).

## References

* A. Hatcher, *Algebraic Topology*, Chapter 0, quotient spaces and adjoining a basepoint.
-/

public section

noncomputable section

open CategoryTheory Limits Topology

universe u v

namespace TopPair

private def quotientPointMap (P : TopPair.{u}) : P.snd ⟶ TopCat.of PUnit.{u + 1} :=
  TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩

/-- Collapse the subspace and an added point to a single basepoint. For an empty subspace,
this is the ambient space with a disjoint basepoint. -/
def ordinaryPairQuotient (P : TopPair.{u}) : TopCat.{u} :=
  pushout P.map (quotientPointMap P)

/-- The collapse map from the ambient space to the pointed quotient. -/
def ordinaryPairQuotientπ (P : TopPair.{u}) : P.fst ⟶ P.ordinaryPairQuotient :=
  pushout.inl _ _

private def quotientPointIncl (P : TopPair.{u}) :
    TopCat.of PUnit.{u + 1} ⟶ P.ordinaryPairQuotient :=
  pushout.inr _ _

/-- The distinguished point of the quotient, including when the subspace is empty. -/
def ordinaryPairQuotientBasepoint (P : TopPair.{u}) : P.ordinaryPairQuotient :=
  quotientPointIncl P PUnit.unit

/-- The collapse map sends every point of the subspace to the basepoint. -/
@[simp]
lemma ordinaryPairQuotientπ_map (P : TopPair.{u}) (b : P.snd) :
    P.ordinaryPairQuotientπ (P.map b) = P.ordinaryPairQuotientBasepoint :=
  ConcreteCategory.congr_hom (pushout.condition (f := P.map) (g := quotientPointMap P)) b

/-- **The pointed quotient is a pushout.** It is the pushout of the inclusion of the subspace and
the map from the subspace to a point, with the collapse map and the basepoint as the two maps into
it. -/
lemma isPushout_ordinaryPairQuotient (P : TopPair.{u}) :
    IsPushout P.map (TopCat.ofHom (ContinuousMap.const P.snd PUnit.unit))
      P.ordinaryPairQuotientπ
      (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} P.ordinaryPairQuotientBasepoint)) := by
  -- The added point is the image of the unique point of `PUnit`.
  have h : quotientPointIncl P =
      TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} P.ordinaryPairQuotientBasepoint) := by
    ext ⟨⟩
    rfl
  exact h ▸ IsPushout.of_hasPushout P.map (quotientPointMap P)

/-- Every point of the quotient is either the basepoint or the image of an ambient point. -/
lemma exists_ordinaryPairQuotientπ_or_eq_basepoint (P : TopPair.{u}) (z : P.ordinaryPairQuotient) :
    (∃ x, P.ordinaryPairQuotientπ x = z) ∨ z = P.ordinaryPairQuotientBasepoint := by
  have h := (forget TopCat).map_isPushout (IsPushout.of_hasPushout P.map (quotientPointMap P))
  obtain h | ⟨x, hx⟩ := Types.eq_or_eq_of_isPushout h z
  · exact Or.inl h
  · exact Or.inr hx.symm

/-- Exactly the subspace is collapsed to the basepoint. -/
@[simp]
lemma ordinaryPairQuotientπ_eq_basepoint_iff (P : TopPair.{u}) (x : P.fst) :
    P.ordinaryPairQuotientπ x = P.ordinaryPairQuotientBasepoint ↔ x ∈ Set.range P.map := by
  have sq := (forget TopCat).map_isPushout (IsPushout.of_hasPushout P.map (quotientPointMap P))
  constructor
  · intro h
    obtain ⟨b, hb, _⟩ := (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
      sq.isColimit P.isEmbedding_map.injective x PUnit.unit).1 h
    exact ⟨b, hb⟩
  · rintro ⟨b, rfl⟩
    exact P.ordinaryPairQuotientπ_map b

/-- Two ambient points have the same image exactly when they are equal or both belong to
the subspace. No separation or closedness hypothesis is needed. -/
lemma ordinaryPairQuotientπ_eq_iff (P : TopPair.{u}) (x y : P.fst) :
    P.ordinaryPairQuotientπ x = P.ordinaryPairQuotientπ y ↔
      x = y ∨ x ∈ Set.range P.map ∧ y ∈ Set.range P.map := by
  let f := (forget TopCat).map P.map
  let g := (forget TopCat).map (quotientPointMap P)
  have hf : Mono f := (mono_iff_injective _).2 P.isEmbedding_map.injective
  have sq := (forget TopCat).map_isPushout (IsPushout.of_hasPushout P.map (quotientPointMap P))
  let e := sq.isColimit.coconePointUniqueUpToIso (Types.Pushout.isColimitCocone f g)
  have he (z : P.fst) : e.hom (P.ordinaryPairQuotientπ z) = Types.Pushout.inl f g z :=
    ConcreteCategory.congr_hom (sq.isColimit.comp_coconePointUniqueUpToIso_hom
      (Types.Pushout.isColimitCocone f g) WalkingSpan.left) z
  have hinj : Function.Injective e.hom := (mono_iff_injective _).1 inferInstance
  have hxy : P.ordinaryPairQuotientπ x = P.ordinaryPairQuotientπ y ↔
      Types.Pushout.inl f g x = Types.Pushout.inl f g y := by
    constructor
    · intro h
      exact (he x).symm.trans ((congrArg (fun z ↦ e.hom z) h).trans (he y))
    · intro h
      exact hinj ((he x).trans (h.trans (he y).symm))
  -- The native inclusions are quotient constructors. Its equivalence relation is
  -- explicit when the subspace map is injective; the second leg here is constant.
  have hr : Types.Pushout.inl f g x = Types.Pushout.inl f g y ↔
      Types.Pushout.Rel' f g (Sum.inl x) (Sum.inl y) :=
    Types.Pushout.quot_mk_eq_iff f g (Sum.inl x) (Sum.inl y)
  rw [hxy, hr, Types.Pushout.inl_rel'_inl_iff]
  constructor
  · rintro (h | ⟨b, c, _, hb, hc⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨b, hb.symm⟩, ⟨c, hc.symm⟩⟩
  · rintro (h | ⟨⟨b, hb⟩, ⟨c, hc⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b, c, rfl, hb.symm, hc.symm⟩

/-- A function out of the pointed quotient is continuous exactly when its restriction along
the ambient collapse map is continuous. The other summand is a point. -/
lemma continuous_ordinaryPairQuotient_iff (P : TopPair.{u}) {Y : Type v}
    [TopologicalSpace Y] (f : P.ordinaryPairQuotient → Y) :
    Continuous f ↔ Continuous (f ∘ P.ordinaryPairQuotientπ) := by
  refine (TopCat.continuous_iff_of_isColimit _
    (pushoutIsPushout P.map (quotientPointMap P)) f).trans ?_
  constructor
  · intro h
    exact h WalkingSpan.left
  · intro h j
    cases j with
    | none => exact h.comp P.map.hom.continuous
    | some j =>
      cases j with
      | left => exact h
      | right =>
        -- The right summand is the added one-point space.
        exact continuous_of_discreteTopology
          (f := fun x : PUnit.{u + 1} ↦ f (quotientPointIncl P x))

/-- The ambient space and added point together map onto the quotient by a quotient map. -/
lemma isQuotientMap_ordinaryPairQuotient (P : TopPair.{u}) :
    IsQuotientMap (Sum.elim P.ordinaryPairQuotientπ
      (fun _ : PUnit.{u + 1} ↦ P.ordinaryPairQuotientBasepoint)) := by
  refine isQuotientMap_iff_isClosed.2 ⟨?_, ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ | rfl := P.exists_ordinaryPairQuotientπ_or_eq_basepoint z
    · exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr PUnit.unit, rfl⟩
  · intro s
    have sq : IsPushout P.map (quotientPointMap P)
        P.ordinaryPairQuotientπ (quotientPointIncl P) := IsPushout.of_hasPushout _ _
    refine (TauCeti.TopCat.isClosed_iff_of_isPushout sq s).trans ?_
    simp only [isClosed_sum_iff]
    constructor <;> intro h <;> exact ⟨h.1, h.2⟩

/-- When the subspace is nonempty, the collapse map alone is a quotient map: the added point is
then the image of any point of the subspace. -/
lemma isQuotientMap_ordinaryPairQuotientπ (P : TopPair.{u}) [Nonempty P.snd] :
    IsQuotientMap P.ordinaryPairQuotientπ := by
  obtain ⟨b⟩ := ‹Nonempty P.snd›
  refine isQuotientMap_iff_isClosed.2 ⟨fun z => ?_, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · obtain h | rfl := P.exists_ordinaryPairQuotientπ_or_eq_basepoint z
    · exact h
    · exact ⟨P.map b, P.ordinaryPairQuotientπ_map b⟩
  · exact hs.preimage P.ordinaryPairQuotientπ.hom.continuous
  · refine (P.isQuotientMap_ordinaryPairQuotient.isClosed_preimage).1 ?_
    refine isClosed_sum_iff.2 ⟨hs, ?_⟩
    -- The other summand is a point.
    exact isClosed_discrete _

/-- Maps out of the quotient are determined by the ambient space and the basepoint. -/
@[ext]
lemma ordinaryPairQuotient_hom_ext {P : TopPair.{u}} {Y : TopCat.{u}}
    {f g : P.ordinaryPairQuotient ⟶ Y}
    (hπ : P.ordinaryPairQuotientπ ≫ f = P.ordinaryPairQuotientπ ≫ g)
    (hpoint : f P.ordinaryPairQuotientBasepoint = g P.ordinaryPairQuotientBasepoint) : f = g := by
  apply pushout.hom_ext hπ
  ext _
  exact hpoint

/-- Descend an ambient map constant on the subspace, with specified value at the added point.
The specified value is still needed when the subspace is empty. -/
def ordinaryPairQuotientDesc (P : TopPair.{u}) {Y : TopCat.{u}} (f : P.fst ⟶ Y) (y : Y)
    (h : ∀ b : P.snd, f (P.map b) = y) : P.ordinaryPairQuotient ⟶ Y :=
  pushout.desc f (TopCat.ofHom ⟨fun _ ↦ y, continuous_const⟩) (by ext b; exact h b)

@[reassoc (attr := simp), elementwise (attr := simp)]
lemma ordinaryPairQuotientπ_desc (P : TopPair.{u}) {Y : TopCat.{u}} (f : P.fst ⟶ Y)
    (y : Y) (h : ∀ b : P.snd, f (P.map b) = y) :
    P.ordinaryPairQuotientπ ≫ P.ordinaryPairQuotientDesc f y h = f :=
  pushout.inl_desc _ _ _

@[simp]
lemma ordinaryPairQuotientDesc_basepoint (P : TopPair.{u}) {Y : TopCat.{u}}
    (f : P.fst ⟶ Y) (y : Y) (h : ∀ b : P.snd, f (P.map b) = y) :
    P.ordinaryPairQuotientDesc f y h P.ordinaryPairQuotientBasepoint = y :=
  ConcreteCategory.congr_hom (pushout.inr_desc f
    (TopCat.ofHom ⟨fun _ : PUnit.{u + 1} ↦ y, continuous_const⟩) _) PUnit.unit

/-- An ambient map sending the subspace to a chosen point has a unique descent taking the
quotient basepoint to that point. -/
lemma existsUnique_ordinaryPairQuotientDesc (P : TopPair.{u}) {Y : TopCat.{u}}
    (f : P.fst ⟶ Y) (y : Y) (h : ∀ b : P.snd, f (P.map b) = y) :
    ∃! g : P.ordinaryPairQuotient ⟶ Y,
      P.ordinaryPairQuotientπ ≫ g = f ∧ g P.ordinaryPairQuotientBasepoint = y := by
  refine ⟨P.ordinaryPairQuotientDesc f y h, ⟨by simp, by simp⟩, ?_⟩
  intro g hg
  apply ordinaryPairQuotient_hom_ext
  · simpa using hg.1
  · simpa using hg.2

/-- For an empty subspace the quotient is the ambient space with an added disjoint point. -/
def ordinaryPairQuotientEmptyHomeomorph (P : TopPair.{u}) [IsEmpty P.snd] :
    P.ordinaryPairQuotient ≃ₜ P.fst ⊕ PUnit.{u + 1} := by
  let f : P.ordinaryPairQuotient ⟶ TopCat.of (P.fst ⊕ PUnit.{u + 1}) :=
    P.ordinaryPairQuotientDesc (TopCat.ofHom ⟨Sum.inl, continuous_inl⟩)
      (Sum.inr PUnit.unit) (fun b ↦ isEmptyElim b)
  let g : TopCat.of (P.fst ⊕ PUnit.{u + 1}) ⟶ P.ordinaryPairQuotient :=
    TopCat.ofHom ⟨Sum.elim P.ordinaryPairQuotientπ
      (fun _ ↦ P.ordinaryPairQuotientBasepoint),
      continuous_sum_dom.2 ⟨P.ordinaryPairQuotientπ.hom.continuous, continuous_const⟩⟩
  refine TopCat.homeoOfIso { hom := f, inv := g, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply ordinaryPairQuotient_hom_ext
    · simp only [← Category.assoc]
      rw [ordinaryPairQuotientπ_desc]
      rfl
    · exact congrArg (fun z ↦ g z) (ordinaryPairQuotientDesc_basepoint _ _ _ _)
  · ext (x | _)
    · exact ordinaryPairQuotientπ_desc_apply _ _ _ _ x
    · exact ordinaryPairQuotientDesc_basepoint _ _ _ _

@[simp]
lemma ordinaryPairQuotientEmptyHomeomorph_π (P : TopPair.{u}) [IsEmpty P.snd] (x : P.fst) :
    P.ordinaryPairQuotientEmptyHomeomorph (P.ordinaryPairQuotientπ x) = Sum.inl x :=
  ordinaryPairQuotientπ_desc_apply _ _ _ (fun b ↦ isEmptyElim b) x

@[simp]
lemma ordinaryPairQuotientEmptyHomeomorph_basepoint (P : TopPair.{u}) [IsEmpty P.snd] :
    P.ordinaryPairQuotientEmptyHomeomorph P.ordinaryPairQuotientBasepoint = Sum.inr PUnit.unit :=
  ordinaryPairQuotientDesc_basepoint _ _ _ (fun b ↦ isEmptyElim b)

@[simp]
lemma ordinaryPairQuotientEmptyHomeomorph_symm_inl (P : TopPair.{u}) [IsEmpty P.snd] (x : P.fst) :
    P.ordinaryPairQuotientEmptyHomeomorph.symm (Sum.inl x) = P.ordinaryPairQuotientπ x := (rfl)

@[simp]
lemma ordinaryPairQuotientEmptyHomeomorph_symm_inr (P : TopPair.{u}) [IsEmpty P.snd]
    (x : PUnit.{u + 1}) :
    P.ordinaryPairQuotientEmptyHomeomorph.symm (Sum.inr x) =
      P.ordinaryPairQuotientBasepoint := (rfl)

/-- The induced based map of quotients for a map of topological pairs. -/
def ordinaryPairQuotientMap {P Q : TopPair.{u}} (f : P ⟶ Q) :
    P.ordinaryPairQuotient ⟶ Q.ordinaryPairQuotient :=
  P.ordinaryPairQuotientDesc (Hom.fst f ≫ Q.ordinaryPairQuotientπ)
    Q.ordinaryPairQuotientBasepoint (fun b ↦ by
      have h := ConcreteCategory.congr_hom (Hom.w f) b
      simp only [ConcreteCategory.comp_apply] at h
      simpa only [ConcreteCategory.comp_apply, h] using
        Q.ordinaryPairQuotientπ_map (Hom.snd f b))

@[reassoc (attr := simp), elementwise (attr := simp)]
lemma ordinaryPairQuotientπ_naturality {P Q : TopPair.{u}} (f : P ⟶ Q) :
    P.ordinaryPairQuotientπ ≫ ordinaryPairQuotientMap f =
      Hom.fst f ≫ Q.ordinaryPairQuotientπ :=
  ordinaryPairQuotientπ_desc _ _ _ _

@[simp]
lemma ordinaryPairQuotientMap_basepoint {P Q : TopPair.{u}} (f : P ⟶ Q) :
    ordinaryPairQuotientMap f P.ordinaryPairQuotientBasepoint =
      Q.ordinaryPairQuotientBasepoint :=
  ordinaryPairQuotientDesc_basepoint _ _ _ _

@[simp]
lemma ordinaryPairQuotientMap_id (P : TopPair.{u}) :
    ordinaryPairQuotientMap (𝟙 P) = 𝟙 P.ordinaryPairQuotient := by
  apply ordinaryPairQuotient_hom_ext
  · rw [ordinaryPairQuotientπ_naturality]
    rfl
  · simp

@[simp]
lemma ordinaryPairQuotientMap_comp {P Q S : TopPair.{u}} (f : P ⟶ Q) (g : Q ⟶ S) :
    ordinaryPairQuotientMap (f ≫ g) = ordinaryPairQuotientMap f ≫ ordinaryPairQuotientMap g := by
  apply ordinaryPairQuotient_hom_ext
  · simp only [ordinaryPairQuotientπ_naturality, ordinaryPairQuotientπ_naturality_assoc]
    -- The ambient component of a composite of pair maps is its composite in TopCat.
    rfl
  · simp

/-- The pointed quotient construction, viewed as a functor to topological spaces. Its maps
also preserve the specified basepoints. -/
-- Expose the functor so its object fields compute in the types of induced morphisms.
@[expose]
def ordinaryPairQuotientFunctor : TopPair.{u} ⥤ TopCat.{u} where
  obj := ordinaryPairQuotient
  map := ordinaryPairQuotientMap
  map_id := ordinaryPairQuotientMap_id
  map_comp := ordinaryPairQuotientMap_comp

@[simp]
lemma ordinaryPairQuotientFunctor_obj (P : TopPair.{u}) :
    ordinaryPairQuotientFunctor.obj P = P.ordinaryPairQuotient := (rfl)

@[simp]
lemma ordinaryPairQuotientFunctor_map {P Q : TopPair.{u}} (f : P ⟶ Q) :
    ordinaryPairQuotientFunctor.map f = ordinaryPairQuotientMap f := (rfl)

/-- The collapse map is a map of pairs from the ambient space with its subspace to the pointed
quotient with its basepoint. -/
lemma mapsTo_ordinaryPairQuotientπ (P : TopPair.{u}) :
    Set.MapsTo P.ordinaryPairQuotientπ (Set.range P.map) {P.ordinaryPairQuotientBasepoint} :=
  fun x ↦ (P.ordinaryPairQuotientπ_eq_basepoint_iff x).2

/-- The collapse map is a bijection from the complement of the subspace onto the complement of the
basepoint. -/
lemma bijOn_ordinaryPairQuotientπ (P : TopPair.{u}) :
    Set.BijOn P.ordinaryPairQuotientπ (Set.range P.map)ᶜ {P.ordinaryPairQuotientBasepoint}ᶜ := by
  refine ⟨fun x hx h ↦ hx ((P.ordinaryPairQuotientπ_eq_basepoint_iff x).1 h), fun x hx y _ h ↦
    ((P.ordinaryPairQuotientπ_eq_iff x y).1 h).resolve_right fun h ↦ hx h.1, fun z hz ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (P.exists_ordinaryPairQuotientπ_or_eq_basepoint z).resolve_right hz
  exact ⟨x, fun hx ↦ hz ((P.ordinaryPairQuotientπ_eq_basepoint_iff x).2 hx), rfl⟩

/-- The collapse map of `(X, B)` is a map of pairs to `X / B` with its basepoint. -/
lemma mapsTo_ordinaryPairQuotientπ_ofSubset {X : TopCat.{u}} (B : Set X) :
    Set.MapsTo (ofSubset B).ordinaryPairQuotientπ B {(ofSubset B).ordinaryPairQuotientBasepoint} :=
  (ofSubset B).mapsTo_ordinaryPairQuotientπ.mono_left range_ofSubset_map.superset

/-- The collapse map of `(X, B)` is a bijection from the complement of `B` onto the complement of
the basepoint of `X / B`. -/
lemma bijOn_ordinaryPairQuotientπ_ofSubset {X : TopCat.{u}} (B : Set X) :
    Set.BijOn (ofSubset B).ordinaryPairQuotientπ Bᶜ
      {(ofSubset B).ordinaryPairQuotientBasepoint}ᶜ := by
  simpa only [range_ofSubset_map] using (ofSubset B).bijOn_ordinaryPairQuotientπ

section Homeomorph

variable (P : TopPair.{u})

/-- The pointed quotient of a pair with compact ambient space is compact. -/
instance compactSpace_ordinaryPairQuotient [CompactSpace P.fst] :
    CompactSpace P.ordinaryPairQuotient :=
  P.isQuotientMap_ordinaryPairQuotient.surjective.compactSpace
    P.isQuotientMap_ordinaryPairQuotient.continuous

variable {Y : TopCat.{u}} (f : P.fst ⟶ Y) (y : Y)

/-- **A map recognizing the pointed quotient is bijective.** If `f` sends exactly the subspace to
`y`, is injective off the subspace and reaches every point other than `y`, then the map it induces
from the pointed quotient, sending the basepoint to `y`, is bijective. When the subspace is empty,
`y` is the point that `f` misses. -/
theorem ordinaryPairQuotientDesc_bijective (hy : ∀ x, f x = y ↔ x ∈ Set.range P.map)
    (hinj : ∀ x x', x ∉ Set.range P.map → f x = f x' → x = x')
    (hsurj : ∀ z, z ≠ y → ∃ x, f x = z) :
    Function.Bijective (P.ordinaryPairQuotientDesc f y fun b ↦ (hy _).2 ⟨b, rfl⟩) := by
  set g := P.ordinaryPairQuotientDesc f y fun b ↦ (hy _).2 ⟨b, rfl⟩
  have hgπ (x : P.fst) : g (P.ordinaryPairQuotientπ x) = f x :=
    ordinaryPairQuotientπ_desc_apply _ _ _ _ x
  have hgb : g P.ordinaryPairQuotientBasepoint = y := ordinaryPairQuotientDesc_basepoint _ _ _ _
  -- Every point of the quotient is the image of a point off the subspace, or the basepoint.
  have key (z : P.ordinaryPairQuotient) :
      (∃ x ∉ Set.range P.map, P.ordinaryPairQuotientπ x = z) ∨
        z = P.ordinaryPairQuotientBasepoint := by
    rcases P.exists_ordinaryPairQuotientπ_or_eq_basepoint z with ⟨x, rfl⟩ | h
    · by_cases hx : x ∈ Set.range P.map
      · exact Or.inr ((P.ordinaryPairQuotientπ_eq_basepoint_iff x).2 hx)
      · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr h
  refine ⟨fun z w h ↦ ?_, fun z ↦ ?_⟩
  · rcases key z with ⟨x, hx, rfl⟩ | rfl <;> rcases key w with ⟨x', hx', rfl⟩ | rfl
    · rw [hgπ, hgπ] at h
      rw [hinj x x' hx h]
    · rw [hgπ, hgb] at h
      exact absurd ((hy x).1 h) hx
    · rw [hgπ, hgb] at h
      exact absurd ((hy x').1 h.symm) hx'
    · rfl
  · by_cases hz : z = y
    · exact ⟨_, hgb.trans hz.symm⟩
    · obtain ⟨x, rfl⟩ := hsurj z hz
      exact ⟨_, hgπ x⟩

variable [CompactSpace P.fst] [T2Space Y]

/-- **Recognizing a pointed quotient.** Let `(X, B)` be a pair with `X` compact and let
`f : X → Y` be a continuous map to a Hausdorff space which sends exactly `B` to `y`, is injective
off `B`, and reaches every point other than `y`. Then `f` induces a homeomorphism from the
pointed quotient `X / B` onto `Y`, sending the basepoint to `y`
(`TopPair.ordinaryPairQuotientHomeomorph_π`,
`TopPair.ordinaryPairQuotientHomeomorph_basepoint`). When `B` is empty, `Y` is `X` with the
added point `y`. -/
def ordinaryPairQuotientHomeomorph (hy : ∀ x, f x = y ↔ x ∈ Set.range P.map)
    (hinj : ∀ x x', x ∉ Set.range P.map → f x = f x' → x = x')
    (hsurj : ∀ z, z ≠ y → ∃ x, f x = z) :
    P.ordinaryPairQuotient ≃ₜ Y :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (P.ordinaryPairQuotientDesc_bijective f y hy hinj hsurj))
    (P.ordinaryPairQuotientDesc f y fun b ↦ (hy _).2 ⟨b, rfl⟩).hom.continuous

variable {f y}

/-- The homeomorphism recognizing the pointed quotient is `f` on the image of the ambient space. -/
@[simp]
lemma ordinaryPairQuotientHomeomorph_π (hy : ∀ x, f x = y ↔ x ∈ Set.range P.map)
    (hinj : ∀ x x', x ∉ Set.range P.map → f x = f x' → x = x')
    (hsurj : ∀ z, z ≠ y → ∃ x, f x = z) (x : P.fst) :
    P.ordinaryPairQuotientHomeomorph f y hy hinj hsurj (P.ordinaryPairQuotientπ x) = f x :=
  ordinaryPairQuotientπ_desc_apply _ _ _ _ x

/-- The homeomorphism recognizing the pointed quotient sends the basepoint to `y`. -/
@[simp]
lemma ordinaryPairQuotientHomeomorph_basepoint (hy : ∀ x, f x = y ↔ x ∈ Set.range P.map)
    (hinj : ∀ x x', x ∉ Set.range P.map → f x = f x' → x = x')
    (hsurj : ∀ z, z ≠ y → ∃ x, f x = z) :
    P.ordinaryPairQuotientHomeomorph f y hy hinj hsurj P.ordinaryPairQuotientBasepoint = y :=
  ordinaryPairQuotientDesc_basepoint _ _ _ _

end Homeomorph

/-- The pointed quotient of a regular Hausdorff space by a closed subset is Hausdorff. -/
theorem _root_.IsClosed.t2Space_ordinaryPairQuotient {M : Type u} [TopologicalSpace M] [T3Space M]
    {B : Set M} (hB : IsClosed B) :
    T2Space (ofSubset (X := TopCat.of M) B).ordinaryPairQuotient := by
  let P := ofSubset (X := TopCat.of M) B
  let π : M → P.ordinaryPairQuotient := P.ordinaryPairQuotientπ
  have hb (x : M) : π x = P.ordinaryPairQuotientBasepoint ↔ x ∈ B := by
    rw [← range_ofSubset_map (X := TopCat.of M) (B := B)]
    exact P.ordinaryPairQuotientπ_eq_basepoint_iff x
  have hinj {x y : M} (hx : x ∉ B) (h : π x = π y) : x = y :=
    (bijOn_ordinaryPairQuotientπ_ofSubset (X := TopCat.of M) B).injOn hx
      (fun hy ↦ hx ((hb x).1 (h.trans ((hb y).2 hy)))) h
  have hopen {V : Set P.ordinaryPairQuotient} (h : IsOpen (π ⁻¹' V)) : IsOpen V :=
    P.isQuotientMap_ordinaryPairQuotient.isOpen_preimage.1 <|
      isOpen_sum_iff.2 ⟨h, isOpen_discrete _⟩
  -- Open sets off `B` have open image.
  have himage {U : Set M} (hU : IsOpen U) (hUB : U ⊆ Bᶜ) : IsOpen (π '' U) := by
    refine hopen ?_
    convert hU using 1
    exact Set.Subset.antisymm (fun x ⟨u, hu, h⟩ ↦ hinj (hUB hu) h ▸ hu)
      (Set.subset_preimage_image π U)
  -- By regularity, a point off `B` is separated from the basepoint.
  have hsep {x : M} (hx : x ∉ B) : Disjoint (𝓝 (π x)) (𝓝 P.ordinaryPairQuotientBasepoint) := by
    obtain ⟨W, U, hW, hU, hBW, hxU, hWU⟩ : SeparatedNhds B {x} := by
      rwa [separatedNhds_iff_disjoint, nhdsSet_singleton, disjoint_nhdsSet_nhds, hB.closure_eq]
    have hUB : U ⊆ Bᶜ := fun u hu hub ↦ Set.disjoint_left.1 hWU (hBW hub) hu
    refine Filter.disjoint_of_disjoint_of_mem (t := (π '' Wᶜ)ᶜ) ?_
      ((himage hU hUB).mem_nhds ⟨x, hxU rfl, rfl⟩) ((hopen ?_).mem_nhds ?_)
    · exact Set.disjoint_compl_right_iff_subset.2 <| Set.image_mono fun u hu hw ↦
        Set.disjoint_left.1 hWU hw hu
    · -- As `B ⊆ W`, this set has preimage `W`.
      convert hW using 1
      exact Set.Subset.antisymm (fun y hy ↦ not_not.1 fun hyW ↦ hy ⟨y, hyW, rfl⟩)
        fun y hy ⟨w, hw, h⟩ ↦ hw (hinj (fun hwB ↦ hw (hBW hwB)) h ▸ hy)
    · rintro ⟨w, hw, h⟩
      exact hw (hBW ((hb w).1 h))
  have hoff {z : P.ordinaryPairQuotient} (hz : z ≠ P.ordinaryPairQuotientBasepoint) :
      ∃ x ∉ B, π x = z := by
    obtain ⟨x, rfl⟩ := (P.exists_ordinaryPairQuotientπ_or_eq_basepoint z).resolve_right hz
    exact ⟨x, fun hx ↦ hz ((hb x).2 hx), rfl⟩
  refine t2Space_iff_disjoint_nhds.2 fun z w hzw ↦ ?_
  by_cases hz : z = P.ordinaryPairQuotientBasepoint
  · obtain ⟨y, hy, rfl⟩ := hoff fun hw ↦ hzw (hz.trans hw.symm)
    exact hz ▸ (hsep hy).symm
  obtain ⟨x, hx, rfl⟩ := hoff hz
  by_cases hw : w = P.ordinaryPairQuotientBasepoint
  · exact hw ▸ hsep hx
  obtain ⟨y, hy, rfl⟩ := hoff hw
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation fun h : x = y ↦ hzw (congrArg π h)
  refine Filter.disjoint_of_disjoint_of_mem (Set.disjoint_left.2 ?_)
    ((himage (hU.inter hB.isOpen_compl) Set.inter_subset_right).mem_nhds ⟨x, ⟨hxU, hx⟩, rfl⟩)
    ((himage (hV.inter hB.isOpen_compl) Set.inter_subset_right).mem_nhds ⟨y, ⟨hyV, hy⟩, rfl⟩)
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, h⟩
  exact Set.disjoint_left.1 hUV hu.1 (hinj hv.2 h ▸ hv.1)

end TopPair
