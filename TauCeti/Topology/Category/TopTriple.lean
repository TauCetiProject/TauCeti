/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import TauCeti.Topology.Category.TopPair

/-!
# Triples of topological spaces

A *triple* `(X, A, B)` of topological spaces consists of subspaces `B ⊆ A ⊆ X`, recorded here as
a pair of composable embeddings `B ⟶ A ⟶ X` in `TopCat`.  Triples carry the long exact sequence
of a triple in relative homology, exactly as pairs carry the long exact sequence of a pair; this
file supplies that carrier together with the three pairs `(A, B)`, `(X, B)` and `(X, A)` it
determines and the two maps of pairs relating them.

Like `TopPair`, `TauCeti.TopTriple` is a full subcategory of a category of diagrams in `TopCat`,
so a morphism of triples is a triple of continuous maps commuting with the two embeddings.  All
three pair constructions are therefore functorial, and the two maps of pairs between them are
natural.

Nested subsets `s ⊆ t ⊆ w` of a topological space give the triple `TopTriple.ofInclusions`, whose
three pairs are the pairs `TopPair.ofInclusion` of the three inclusions among them.
Nested subsets `B ⊆ A` of a topological space `X` give the triple `TopTriple.ofSubset`, whose outer
and total pairs are the pairs `TopPair.ofSubset A` and `TopPair.ofSubset B`
(`TopTriple.ofSubsetTotalPairIso`).
-/

@[expose] public section

open CategoryTheory Topology

universe u

namespace TauCeti

/-- A triple of topological spaces `B ⊆ A ⊆ X`, recorded as a pair of composable embeddings
`B ⟶ A ⟶ X` in `TopCat`. -/
abbrev TopTriple : Type _ :=
  ObjectProperty.FullSubcategory (fun F : ComposableArrows TopCat.{u} 2 ↦
    IsEmbedding (F.map' 0 1) ∧ IsEmbedding (F.map' 1 2))

namespace TopTriple

variable (T : TopTriple.{u})

/-- The ambient space `X` of a triple `(X, A, B)`. -/
abbrev fst : TopCat.{u} := T.obj.obj 2

/-- The middle space `A` of a triple `(X, A, B)`. -/
abbrev snd : TopCat.{u} := T.obj.obj 1

/-- The smallest space `B` of a triple `(X, A, B)`. -/
abbrev thd : TopCat.{u} := T.obj.obj 0

/-- The embedding `B ⟶ A` of a triple `(X, A, B)`. -/
abbrev innerMap : T.thd ⟶ T.snd := T.obj.map' 0 1

/-- The embedding `A ⟶ X` of a triple `(X, A, B)`. -/
abbrev outerMap : T.snd ⟶ T.fst := T.obj.map' 1 2

/-- The embedding `B ⟶ X` of a triple `(X, A, B)`. -/
abbrev totalMap : T.thd ⟶ T.fst := T.obj.map' 0 2

@[reassoc, elementwise]
lemma innerMap_comp_outerMap : T.innerMap ≫ T.outerMap = T.totalMap :=
  (T.obj.map'_comp 0 1 2).symm

lemma isEmbedding_innerMap : IsEmbedding T.innerMap := T.property.1

lemma isEmbedding_outerMap : IsEmbedding T.outerMap := T.property.2

lemma isEmbedding_totalMap : IsEmbedding T.totalMap := by
  rw [← T.innerMap_comp_outerMap]
  exact T.property.2.comp T.property.1

/-- The image of `B` in `X` lies in the image of `A`. -/
lemma range_totalMap_subset_range_outerMap : Set.range T.totalMap ⊆ Set.range T.outerMap := by
  rintro _ ⟨b, rfl⟩
  exact ⟨T.innerMap b, T.innerMap_comp_outerMap_apply b⟩

/-- Construct a triple of topological spaces from two composable embeddings. -/
abbrev of {B A X : TopCat.{u}} (i : B ⟶ A) (j : A ⟶ X) (hi : IsEmbedding i)
    (hj : IsEmbedding j) : TopTriple.{u} := ⟨.mk₂ i j, hi, hj⟩

section

variable {B A X : TopCat.{u}} (i : B ⟶ A) (j : A ⟶ X) (hi : IsEmbedding i) (hj : IsEmbedding j)

@[simp] lemma of_innerMap : (of i j hi hj).innerMap = i := rfl

@[simp] lemma of_outerMap : (of i j hi hj).outerMap = j := rfl

@[simp] lemma of_totalMap : (of i j hi hj).totalMap = i ≫ j := rfl

end

/-- The triple `(w, t, s)` determined by nested subsets `s ⊆ t ⊆ w` of a topological space, with
the two inclusions as its embeddings. -/
abbrev ofInclusions {X : TopCat.{u}} {s t w : Set X} (hst : s ⊆ t) (htw : t ⊆ w) : TopTriple.{u} :=
  of (B := TopCat.of s) (A := TopCat.of t) (X := TopCat.of w)
    (TopCat.ofHom (ContinuousMap.inclusion hst)) (TopCat.ofHom (ContinuousMap.inclusion htw))
    (Topology.IsEmbedding.inclusion hst) (Topology.IsEmbedding.inclusion htw)

/-- The triple `(X, A, B)` determined by nested subsets `B ⊆ A` of a topological space `X`, with
the inclusion of `B` into `A` and the embedding of `A` into `X`. -/
abbrev ofSubset {X : TopCat.{u}} {A B : Set X} (h : B ⊆ A) : TopTriple.{u} :=
  of (TopCat.ofHom (ContinuousMap.inclusion h)) (TopPair.ofSubset A).map
    (Topology.IsEmbedding.inclusion h) (TopPair.ofSubset A).isEmbedding_map

variable {T} {T' : TopTriple.{u}}

/-- The map between the ambient spaces induced by a morphism of triples. -/
abbrev homFst (φ : T ⟶ T') : T.fst ⟶ T'.fst := φ.hom.app 2

/-- The map between the middle spaces induced by a morphism of triples. -/
abbrev homSnd (φ : T ⟶ T') : T.snd ⟶ T'.snd := φ.hom.app 1

/-- The map between the smallest spaces induced by a morphism of triples. -/
abbrev homThd (φ : T ⟶ T') : T.thd ⟶ T'.thd := φ.hom.app 0

/-- Construct a morphism of triples from its maps on the smallest, middle and ambient spaces and
the two commuting squares, the analogue of `TopPair.ofHom`. -/
abbrev homMk (f₀ : T.thd ⟶ T'.thd) (f₁ : T.snd ⟶ T'.snd) (f₂ : T.fst ⟶ T'.fst)
    (w₀ : T.innerMap ≫ f₁ = f₀ ≫ T'.innerMap := by cat_disch)
    (w₁ : T.outerMap ≫ f₂ = f₁ ≫ T'.outerMap := by cat_disch) : T ⟶ T' :=
  ObjectProperty.homMk (ComposableArrows.homMk₂ f₀ f₁ f₂ w₀ w₁)

section

variable (f₀ : T.thd ⟶ T'.thd) (f₁ : T.snd ⟶ T'.snd) (f₂ : T.fst ⟶ T'.fst)
    (w₀ : T.innerMap ≫ f₁ = f₀ ≫ T'.innerMap) (w₁ : T.outerMap ≫ f₂ = f₁ ≫ T'.outerMap)

@[simp] lemma homThd_homMk : homThd (homMk f₀ f₁ f₂ w₀ w₁) = f₀ := rfl

@[simp] lemma homSnd_homMk : homSnd (homMk f₀ f₁ f₂ w₀ w₁) = f₁ := rfl

@[simp] lemma homFst_homMk : homFst (homMk f₀ f₁ f₂ w₀ w₁) = f₂ := rfl

end

@[reassoc]
lemma homThd_comp_innerMap (φ : T ⟶ T') :
    homThd φ ≫ T'.innerMap = T.innerMap ≫ homSnd φ :=
  (φ.hom.naturality _).symm

@[reassoc]
lemma homSnd_comp_outerMap (φ : T ⟶ T') :
    homSnd φ ≫ T'.outerMap = T.outerMap ≫ homFst φ :=
  (φ.hom.naturality _).symm

/-- Two morphisms of triples are equal as soon as their maps on the ambient spaces agree: the
maps on the two smaller spaces are determined by injectivity of the inclusions. -/
@[ext]
lemma hom_ext {φ ψ : T ⟶ T'} (h₂ : homFst φ = homFst ψ) : φ = ψ := by
  have : Mono T'.outerMap := (TopCat.mono_iff_injective _).2 T'.isEmbedding_outerMap.injective
  have : Mono T'.innerMap := (TopCat.mono_iff_injective _).2 T'.isEmbedding_innerMap.injective
  have h₁ : homSnd φ = homSnd ψ :=
    (cancel_mono T'.outerMap).1 (by rw [homSnd_comp_outerMap, homSnd_comp_outerMap, h₂])
  have h₀ : homThd φ = homThd ψ :=
    (cancel_mono T'.innerMap).1 (by rw [homThd_comp_innerMap, homThd_comp_innerMap, h₁])
  exact ObjectProperty.hom_ext _ (ComposableArrows.hom_ext₂ h₀ h₁ h₂)

-- The three pair functors are `abbrev`s rather than `def`s so that the two spaces of each pair
-- stay visible to unification; the maps of pairs below are built from identity morphisms whose
-- source and target are the same space of two different pairs.

/-- The pair `(A, B)` of a triple `(X, A, B)`. -/
abbrev innerPair : TopTriple.{u} ⥤ TopPair.{u} where
  obj T := { left := T.thd, right := T.snd, hom := T.innerMap, prop := T.property.1 }
  map φ := TopPair.ofHom (homSnd φ) (homThd φ) (homThd_comp_innerMap φ)

/-- The pair `(X, B)` of a triple `(X, A, B)`. -/
abbrev totalPair : TopTriple.{u} ⥤ TopPair.{u} where
  obj T := { left := T.thd, right := T.fst, hom := T.totalMap, prop := T.isEmbedding_totalMap }
  map φ := TopPair.ofHom (homFst φ) (homThd φ) (φ.hom.naturality _).symm

/-- The pair `(X, A)` of a triple `(X, A, B)`. -/
abbrev outerPair : TopTriple.{u} ⥤ TopPair.{u} where
  obj T := { left := T.snd, right := T.fst, hom := T.outerMap, prop := T.property.2 }
  map φ := TopPair.ofHom (homFst φ) (homSnd φ) (homSnd_comp_outerMap φ)

lemma innerPair_obj_map : (innerPair.obj T).map = T.innerMap := rfl

lemma totalPair_obj_map : (totalPair.obj T).map = T.totalMap := rfl

lemma outerPair_obj_map : (outerPair.obj T).map = T.outerMap := rfl

section

variable {X : TopCat.{u}} {s t w : Set X} (hst : s ⊆ t) (htw : t ⊆ w)

@[simp] lemma innerPair_obj_ofInclusions :
    innerPair.obj (ofInclusions hst htw) = TopPair.ofInclusion hst := rfl

@[simp] lemma totalPair_obj_ofInclusions :
    totalPair.obj (ofInclusions hst htw) = TopPair.ofInclusion (hst.trans htw) := rfl

@[simp] lemma outerPair_obj_ofInclusions :
    outerPair.obj (ofInclusions hst htw) = TopPair.ofInclusion htw := rfl

end

lemma innerPair_map_fst (φ : T ⟶ T') :
    TopPair.Hom.fst (innerPair.map φ) = homSnd φ := rfl

lemma innerPair_map_snd (φ : T ⟶ T') :
    TopPair.Hom.snd (innerPair.map φ) = homThd φ := rfl

lemma totalPair_map_fst (φ : T ⟶ T') :
    TopPair.Hom.fst (totalPair.map φ) = homFst φ := rfl

lemma totalPair_map_snd (φ : T ⟶ T') :
    TopPair.Hom.snd (totalPair.map φ) = homThd φ := rfl

lemma outerPair_map_fst (φ : T ⟶ T') :
    TopPair.Hom.fst (outerPair.map φ) = homFst φ := rfl

lemma outerPair_map_snd (φ : T ⟶ T') :
    TopPair.Hom.snd (outerPair.map φ) = homSnd φ := rfl

-- Expose the pair maps so dependent coefficient pullback types can compute their components.

/-- The map of pairs `(A, B) ⟶ (X, B)` determined by a triple `(X, A, B)`. -/
def innerToTotal : innerPair.{u} ⟶ totalPair.{u} where
  app T := TopPair.ofHom T.outerMap (𝟙 _)
    ((Category.id_comp _).trans T.innerMap_comp_outerMap.symm)
  naturality _ _ φ := MorphismProperty.Arrow.Hom.ext
    ((Category.comp_id _).trans (Category.id_comp _).symm) (homSnd_comp_outerMap φ)

/-- The map of pairs `(X, B) ⟶ (X, A)` determined by a triple `(X, A, B)`. -/
def totalToOuter : totalPair.{u} ⟶ outerPair.{u} where
  app T := TopPair.ofHom (𝟙 _) T.innerMap
    (T.innerMap_comp_outerMap.trans (Category.comp_id _).symm)
  naturality _ _ φ := MorphismProperty.Arrow.Hom.ext (homThd_comp_innerMap φ)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

@[simp] lemma innerToTotal_app_fst : TopPair.Hom.fst (innerToTotal.app T) = T.outerMap := (rfl)

@[simp] lemma innerToTotal_app_snd : TopPair.Hom.snd (innerToTotal.app T) = 𝟙 T.thd := (rfl)

@[simp] lemma totalToOuter_app_fst : TopPair.Hom.fst (totalToOuter.app T) = 𝟙 T.fst := (rfl)

@[simp] lemma totalToOuter_app_snd : TopPair.Hom.snd (totalToOuter.app T) = T.innerMap := (rfl)

/-- For nested subsets `s ⊆ t ⊆ w`, the map of pairs `(t, s) ⟶ (w, s)` of the triple is induced by
the inclusion of `t` into `w`. -/
lemma innerToTotal_app_ofInclusions {X : TopCat.{u}} {s t w : Set X} (hst : s ⊆ t) (htw : t ⊆ w) :
    innerToTotal.app (ofInclusions hst htw) =
      TopPair.ofInclusionMap hst (hst.trans htw) (ContinuousMap.inclusion htw)
        fun _ hx ↦ (hx : _ ∈ s) := by
  ext x : 2
  · exact Subtype.ext (TopPair.ofInclusionMap_snd_apply (g := ContinuousMap.inclusion htw) _ x).symm
  · exact (TopPair.ofInclusionMap_fst_apply _ _ x).symm

/-- For nested subsets `s ⊆ t ⊆ w`, the map of pairs `(w, s) ⟶ (w, t)` of the triple is induced by
the identity of `w`. -/
lemma totalToOuter_app_ofInclusions {X : TopCat.{u}} {s t w : Set X} (hst : s ⊆ t) (htw : t ⊆ w) :
    totalToOuter.app (ofInclusions hst htw) =
      TopPair.ofInclusionMap (hst.trans htw) htw (ContinuousMap.id _) fun _ hx ↦ hst hx := by
  ext x : 2
  · exact Subtype.ext (TopPair.ofInclusionMap_snd_apply (g := ContinuousMap.id _) _ x).symm
  · exact (TopPair.ofInclusionMap_fst_apply _ _ x).symm

/-- For nested subsets `s ⊆ t ⊆ v ⊆ w`, the inclusion of pairs `(v, s) ⟶ (w, t)` factors through
`(w, s)` as `innerToTotal` followed by `totalToOuter`. -/
@[reassoc]
lemma innerToTotal_comp_totalToOuter_ofInclusions {X : TopCat.{u}} {s t v w : Set X}
    (hst : s ⊆ t) (htv : t ⊆ v) (hvw : v ⊆ w) :
    innerToTotal.app (ofInclusions (hst.trans htv) hvw) ≫
        totalToOuter.app (ofInclusions hst (htv.trans hvw)) =
      TopPair.ofInclusionMap (hst.trans htv) (htv.trans hvw) (ContinuousMap.inclusion hvw)
        fun _ hx ↦ hst hx := by
  rw [innerToTotal_app_ofInclusions, totalToOuter_app_ofInclusions]
  refine (TopPair.ofInclusionMap_comp (hst := hst.trans htv) (hst' := (hst.trans htv).trans hvw)
    (hst'' := htv.trans hvw) (ContinuousMap.inclusion hvw) (ContinuousMap.id _)
    (fun _ hx ↦ hx) (fun _ hx ↦ hst hx)).symm.trans ?_
  exact TopPair.hom_ext_of_fst _ (by
    rw [TopPair.ofInclusionMap_fst, TopPair.ofInclusionMap_fst, ContinuousMap.id_comp])

/-- Composing a pair inclusion `(K, L) ⟶ (t, s)` with `innerToTotal` for `s ⊆ t ⊆ w` gives
the pair inclusion `(K, L) ⟶ (w, s)`. -/
@[reassoc]
lemma ofInclusionMap_comp_innerToTotal_app_ofInclusions {X : TopCat.{u}} {L K s t w : Set X}
    (hLK : L ⊆ K) (hK : K ⊆ t) (hL : L ⊆ s) (hst : s ⊆ t) (htw : t ⊆ w) :
    TopPair.ofInclusionMap hLK hst (ContinuousMap.inclusion hK) (fun _ hx ↦ hL hx) ≫
        innerToTotal.app (ofInclusions hst htw) =
      TopPair.ofInclusionMap hLK (hst.trans htw) (ContinuousMap.inclusion (hK.trans htw))
        (fun _ hx ↦ hL hx) := by
  rw [innerToTotal_app_ofInclusions]
  exact TopPair.ofInclusionMap_inclusion_comp hLK hst (hst.trans htw) hK htw _ _

/-- Composing a map of pairs `(K, L) ⟶ (w, s)` with `totalToOuter` for `s ⊆ t ⊆ w` gives
the induced map `(K, L) ⟶ (w, t)`. -/
@[reassoc]
lemma ofInclusionMap_comp_totalToOuter_app_ofInclusions {X Y : TopCat.{u}} {L K : Set X}
    {s t w : Set Y} (hLK : L ⊆ K) (g : C(K, w)) (hg : ∀ x : K, (x : X) ∈ L → (g x : Y) ∈ s)
    (hst : s ⊆ t) (htw : t ⊆ w) :
    TopPair.ofInclusionMap hLK (hst.trans htw) g hg ≫
        totalToOuter.app (ofInclusions hst htw) =
      TopPair.ofInclusionMap hLK htw g (fun x hx ↦ hst (hg x hx)) := by
  rw [totalToOuter_app_ofInclusions]
  refine (TopPair.ofInclusionMap_comp (hst := hLK) (hst' := hst.trans htw) (hst'' := htw)
    g (ContinuousMap.id _) hg (fun _ hx ↦ hst hx)).symm.trans ?_
  exact TopPair.hom_ext_of_fst _ (by
    rw [TopPair.ofInclusionMap_fst, TopPair.ofInclusionMap_fst, ContinuousMap.id_comp])

/-- For nested subsets `B ⊆ A` of `X`, the map of pairs `(X, B) ⟶ (X, A)` of the triple is induced
by the identity of `X`. -/
lemma totalToOuter_app_ofSubset {X : TopCat.{u}} {A B : Set X} (h : B ⊆ A) :
    totalToOuter.app (ofSubset h) = TopPair.ofSubsetMap (𝟙 X) fun _ hx ↦ h hx := by
  ext x : 2
  · exact Subtype.ext (TopPair.ofSubsetMap_snd_apply (𝟙 X) _ x).symm
  · exact (TopPair.ofSubsetMap_fst_apply _ _ x).symm

/-- For nested subsets `B ⊆ A` of `X`, the pair `(X, B)` is isomorphic to the total pair of the
triple `(X, A, B)`, through the identity of `X`. -/
def ofSubsetTotalPairIso {X : TopCat.{u}} {A B : Set X} (h : B ⊆ A) :
    TopPair.ofSubset B ≅ totalPair.obj (ofSubset h) where
  hom := TopPair.ofHom (𝟙 X) (TopCat.ofHom ⟨fun q ↦ q, continuous_id⟩) rfl
  inv := TopPair.ofHom (𝟙 X) (TopCat.ofHom ⟨fun q ↦ q, continuous_id⟩) rfl
  hom_inv_id := TopPair.hom_ext_of_fst _ rfl
  inv_hom_id := TopPair.hom_ext_of_fst _ rfl

@[simp] lemma ofSubsetTotalPairIso_hom_fst {X : TopCat.{u}} {A B : Set X} (h : B ⊆ A) :
    TopPair.Hom.fst (ofSubsetTotalPairIso h).hom = 𝟙 X := (rfl)

@[simp] lemma ofSubsetTotalPairIso_inv_fst {X : TopCat.{u}} {A B : Set X} (h : B ⊆ A) :
    TopPair.Hom.fst (ofSubsetTotalPairIso h).inv = 𝟙 X := (rfl)

end TopTriple

end TauCeti
