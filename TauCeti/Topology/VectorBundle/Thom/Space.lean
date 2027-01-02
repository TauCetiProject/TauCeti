/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopPair
public import TauCeti.Topology.Category.TopPair.Quotient
public import TauCeti.Topology.VectorBundle.SphereBundle.Basic

/-!
# The Thom space of a vector bundle

Let `E → B` be a bundle whose fibres are normed spaces, with unit disc bundle `D(E)` and unit
sphere bundle `S(E)` (`TauCeti.discBundle`, `TauCeti.sphereBundle`). Its **Thom space**
`Th(E) = D(E)/S(E)` (`TauCeti.thomSpace`) is the pointed quotient of the pair `(D(E), S(E))`
(`TopPair.ordinaryPairQuotient`): the sphere bundle is collapsed to a basepoint, together with an
added point, so that it is the pushout of `D(E) ← S(E) → *`, the based cofibre of the inclusion
`S(E) → D(E)` (`TauCeti.isPushout_thomSpace`). When `S(E)` is empty, for instance in rank zero,
the Thom space is `D(E)` with a disjoint basepoint
(`TauCeti.thomSpaceHomeomorphOfIsEmpty`); in rank zero `D(E)` is the whole total space
(`TauCeti.thomSpaceHomeomorphOfSubsingleton`). Over an empty base the Thom space is a single point
(`TauCeti.subsingleton_thomSpace`).

A continuous map out of the Thom space is a continuous map out of `D(E)` which is constant on
`S(E)`, together with the image of the basepoint (`TopCat.Hom.thomSpaceDesc`,
`TauCeti.thomSpace_hom_ext`). Maps out of the product of the Thom space with a locally compact space
are described in the same way, over any base (`TauCeti.continuous_thomSpace_prod_iff`).

In particular the Thom space is functorial: a continuous map `f : E' → E` of total spaces which
preserves the norms of vectors, such as a bundle map which is a linear isometry on every fibre,
carries `D(E')` to `D(E)` and `S(E')` to `S(E)` and so induces a pointed map `Th(E') → Th(E)`
(`ContinuousMap.thomSpaceMap`), compatibly with identities and composition. The ranks and the bases
may differ. More generally a continuous map `D(E') → D(E)` which carries `S(E')` into `S(E)` induces
such a map (`ContinuousMap.thomSpaceMapOfDiscBundle`). A norm-preserving homeomorphism of total
spaces induces a homeomorphism of Thom spaces (`Homeomorph.thomSpaceCongr`).

The Thom space is compact if the unit disc bundle is (`TauCeti.compactSpace_thomSpace`). It is
Hausdorff if the norm is continuous on the total space (`TauCeti.ContinuousFiberNorm`) and the unit
disc bundle is Hausdorff (`TauCeti.t2Space_thomSpace`).

For a real vector bundle of finite rank `r` over a Hausdorff CW complex, with inner-product fibres
whose norm is continuous on the total space (`TauCeti.ContinuousFiberNorm`), the Thom space is a CW
complex with one `0`-cell, the basepoint, and one `(m + r)`-cell for each `m`-cell of the base
(`TauCeti.thomSpaceCWComplex`, in `TauCeti.Topology.CWComplex.Classical.ThomSpace`).

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, §18 (the Thom space of a vector bundle).
* A. Hatcher, *Vector Bundles and K-Theory*, §4.D (disc bundles and Thom spaces).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Set Topology

universe u v w

namespace TauCeti

variable {B : Type u} (F : Type*) (E : B → Type u) [∀ b, NormedAddCommGroup (E b)]
  [TopologicalSpace (TotalSpace F E)]

/-- The **Thom space** `Th(E) = D(E)/S(E)` of a bundle with normed fibres: the unit disc bundle
with the unit sphere bundle collapsed to a basepoint. It is the pointed quotient of the pair
`(D(E), S(E))`, which has a basepoint even when `S(E)` is empty. -/
def thomSpace : TopCat.{u} :=
  (discSpherePair F E).ordinaryPairQuotient

/-- The collapse map `D(E) → Th(E)`. -/
def thomSpaceπ : TopCat.of (discBundle F E) ⟶ thomSpace F E :=
  (discSpherePair F E).ordinaryPairQuotientπ

/-- The basepoint of the Thom space, the image of the unit sphere bundle. -/
def thomSpaceBasepoint : thomSpace F E :=
  (discSpherePair F E).ordinaryPairQuotientBasepoint

/-- **The Thom space is the based cofibre of `S(E) → D(E)`.** It is the pushout of the inclusion
`S(E) → D(E)` and the map from `S(E)` to a point, with the collapse map and the basepoint as the two
maps into it. -/
theorem isPushout_thomSpace :
    IsPushout (TopCat.ofHom (ContinuousMap.inclusion (sphereBundle_subset_discBundle F E)))
      (TopCat.ofHom (ContinuousMap.const (sphereBundle F E) PUnit.unit)) (thomSpaceπ F E)
      (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} (thomSpaceBasepoint F E))) :=
  (discSpherePair F E).isPushout_ordinaryPairQuotient

/-- The collapse map sends every point of the unit sphere bundle to the basepoint. -/
@[simp]
theorem thomSpaceπ_apply_of_mem_sphereBundle (v : discBundle F E)
    (hv : (v : TotalSpace F E) ∈ sphereBundle F E) :
    thomSpaceπ F E v = thomSpaceBasepoint F E :=
  (TopPair.ordinaryPairQuotientπ_eq_basepoint_iff (discSpherePair F E) v).2
    ⟨(⟨v, hv⟩ : sphereBundle F E), rfl⟩

/-- A point of the unit disc bundle is sent to the basepoint exactly when it lies in the unit
sphere bundle. -/
theorem thomSpaceπ_eq_basepoint_iff (v : discBundle F E) :
    thomSpaceπ F E v = thomSpaceBasepoint F E ↔ (v : TotalSpace F E) ∈ sphereBundle F E := by
  refine (TopPair.ordinaryPairQuotientπ_eq_basepoint_iff (discSpherePair F E) v).trans
    ⟨?_, fun hv ↦ ⟨(⟨v, hv⟩ : sphereBundle F E), rfl⟩⟩
  rintro ⟨w, rfl⟩
  exact w.property

/-- Two points of the unit disc bundle have the same image in the Thom space exactly when they are
equal or both lie in the unit sphere bundle. -/
theorem thomSpaceπ_eq_iff (v w : discBundle F E) :
    thomSpaceπ F E v = thomSpaceπ F E w ↔
      v = w ∨
        (v : TotalSpace F E) ∈ sphereBundle F E ∧ (w : TotalSpace F E) ∈ sphereBundle F E := by
  refine (TopPair.ordinaryPairQuotientπ_eq_iff (discSpherePair F E) v w).trans
    (or_congr_right (and_congr ?_ ?_)) <;>
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.property, fun hv ↦ ⟨(⟨_, hv⟩ : sphereBundle F E), rfl⟩⟩

/-- Every point of the Thom space is the basepoint or the image of a point of the unit disc
bundle. -/
theorem exists_thomSpaceπ_or_eq_basepoint (z : thomSpace F E) :
    (∃ v, thomSpaceπ F E v = z) ∨ z = thomSpaceBasepoint F E :=
  (discSpherePair F E).exists_ordinaryPairQuotientπ_or_eq_basepoint z

/-! ### Maps out of the Thom space -/

/-- The disc bundle together with an added point maps onto the Thom space by a quotient map. The
added point is needed when the sphere bundle is empty. -/
theorem isQuotientMap_sumElim_thomSpaceπ :
    IsQuotientMap (Sum.elim (thomSpaceπ F E) fun _ : PUnit.{u + 1} ↦ thomSpaceBasepoint F E) :=
  (discSpherePair F E).isQuotientMap_ordinaryPairQuotient

variable {F E}

/-- A map out of the Thom space is continuous exactly when its composite with the collapse map
`D(E) → Th(E)` is. -/
theorem continuous_thomSpace_iff {Y : Type v} [TopologicalSpace Y] {f : thomSpace F E → Y} :
    Continuous f ↔ Continuous (f ∘ thomSpaceπ F E) :=
  (discSpherePair F E).continuous_ordinaryPairQuotient_iff f

/-- A map out of the product of a Thom space with a locally compact space `Y` is continuous exactly
when it is continuous on `D(E) × Y` and on `{*} × Y`. The base need not be locally compact. -/
theorem continuous_thomSpace_prod_iff {Y : Type v} [TopologicalSpace Y] [LocallyCompactSpace Y]
    {Z : Type w} [TopologicalSpace Z] {f : thomSpace F E × Y → Z} :
    Continuous f ↔ Continuous (fun p : discBundle F E × Y ↦ f (thomSpaceπ F E p.1, p.2)) ∧
      Continuous fun y ↦ f (thomSpaceBasepoint F E, y) :=
  (discSpherePair F E).continuous_ordinaryPairQuotient_prod_iff

/-- A map out of the product of a locally compact space `Y` with a Thom space is continuous exactly
when it is continuous on `Y × D(E)` and on `Y × {*}`. -/
theorem continuous_prod_thomSpace_iff {Y : Type v} [TopologicalSpace Y] [LocallyCompactSpace Y]
    {Z : Type w} [TopologicalSpace Z] {f : Y × thomSpace F E → Z} :
    Continuous f ↔ Continuous (fun p : Y × discBundle F E ↦ f (p.1, thomSpaceπ F E p.2)) ∧
      Continuous fun y ↦ f (y, thomSpaceBasepoint F E) :=
  (discSpherePair F E).continuous_prod_ordinaryPairQuotient_iff

/-- Maps out of the Thom space are determined by their values on the disc bundle and at the
basepoint. -/
@[ext]
theorem thomSpace_hom_ext {Y : TopCat.{u}} {f g : thomSpace F E ⟶ Y}
    (hπ : thomSpaceπ F E ≫ f = thomSpaceπ F E ≫ g)
    (hpoint : f (thomSpaceBasepoint F E) = g (thomSpaceBasepoint F E)) : f = g :=
  TopPair.ordinaryPairQuotient_hom_ext hπ hpoint

section Desc

variable {Y : TopCat.{u}} (f : TopCat.of (discBundle F E) ⟶ Y) (y : Y)
  (h : ∀ v : discBundle F E, (v : TotalSpace F E) ∈ sphereBundle F E → f v = y)

/-- **The universal property of the Thom space.** A continuous map `f` out of the unit disc bundle
which sends the unit sphere bundle to a point `y` descends to the Thom space, sending the basepoint
to `y`. When the sphere bundle is empty, `y` is not determined by `f`. -/
def _root_.TopCat.Hom.thomSpaceDesc : thomSpace F E ⟶ Y :=
  (discSpherePair F E).ordinaryPairQuotientDesc f y fun v ↦ h _ v.property

@[reassoc (attr := simp), elementwise (attr := simp)]
theorem _root_.TopCat.Hom.thomSpaceπ_desc : thomSpaceπ F E ≫ f.thomSpaceDesc y h = f :=
  (discSpherePair F E).ordinaryPairQuotientπ_desc _ _ _

@[simp]
theorem _root_.TopCat.Hom.thomSpaceDesc_basepoint :
    f.thomSpaceDesc y h (thomSpaceBasepoint F E) = y :=
  (discSpherePair F E).ordinaryPairQuotientDesc_basepoint _ _ _

end Desc

/-! ### Compactness and separation -/

variable (F E) in
/-- The Thom space of a bundle with compact unit disc bundle is compact. -/
instance compactSpace_thomSpace [CompactSpace (discBundle F E)] : CompactSpace (thomSpace F E) :=
  haveI : CompactSpace (discSpherePair F E).fst := ‹CompactSpace (discBundle F E)›
  (discSpherePair F E).compactSpace_ordinaryPairQuotient

variable (F E) in
/-- The Thom space of a bundle with continuous fibre norm is Hausdorff if the unit disc bundle
is. -/
instance t2Space_thomSpace [T2Space (discBundle F E)] [ContinuousFiberNorm F E] :
    T2Space (thomSpace F E) := by
  have : T2Space (discSpherePair F E).fst := ‹T2Space (discBundle F E)›
  refine (discSpherePair F E).t2Space_ordinaryPairQuotient_of_separatedNhds
    fun (v : discBundle F E) hv ↦ ?_
  rw [TopPair.range_ofInclusion_map] at hv ⊢
  have hn : Continuous fun w : discBundle F E ↦ ‖(w : TotalSpace F E).snd‖ :=
    ContinuousFiberNorm.continuous_norm.comp continuous_subtypeVal
  -- A number between the norm of `v` and `1` separates `v` from the sphere bundle.
  obtain ⟨r, hvr, hr⟩ := exists_between <|
    (mem_discBundle.1 v.property).lt_of_ne fun h ↦ hv (mem_sphereBundle.2 h)
  exact ⟨{w : discBundle F E | ‖(w : TotalSpace F E).snd‖ < r},
    {w : discBundle F E | r < ‖(w : TotalSpace F E).snd‖},
    isOpen_lt hn continuous_const, isOpen_lt continuous_const hn, singleton_subset_iff.2 hvr,
    fun w hw ↦ hr.trans_eq (mem_sphereBundle.1 hw).symm,
    disjoint_left.2 fun _ (h : _ < r) (h' : r < _) ↦ lt_asymm h h'⟩

/-! ### Functoriality -/

section Map

variable {B' : Type u} {F' : Type*} {E' : B' → Type u} [∀ b, NormedAddCommGroup (E' b)]
  [TopologicalSpace (TotalSpace F' E')] {B'' : Type u} {F'' : Type*} {E'' : B'' → Type u}
  [∀ b, NormedAddCommGroup (E'' b)] [TopologicalSpace (TotalSpace F'' E'')]

/-- **The map of Thom spaces of a map of disc bundles.** A continuous map `g : D(E') → D(E)` which
carries `S(E')` into `S(E)` induces the pointed map `Th(E') → Th(E)` sending the image of
`v ∈ D(E')` to the image of `g v`. -/
def _root_.ContinuousMap.thomSpaceMapOfDiscBundle (g : C(discBundle F' E', discBundle F E))
    (hg : ∀ v : discBundle F' E', (v : TotalSpace F' E') ∈ sphereBundle F' E' →
      (g v : TotalSpace F E) ∈ sphereBundle F E) : thomSpace F' E' ⟶ thomSpace F E :=
  TopPair.ordinaryPairQuotientMap (TopPair.ofInclusionMap _ _ g hg)

@[simp]
theorem _root_.ContinuousMap.thomSpaceMapOfDiscBundle_thomSpaceπ
    (g : C(discBundle F' E', discBundle F E))
    (hg : ∀ v : discBundle F' E', (v : TotalSpace F' E') ∈ sphereBundle F' E' →
      (g v : TotalSpace F E) ∈ sphereBundle F E) (v : discBundle F' E') :
    g.thomSpaceMapOfDiscBundle hg (thomSpaceπ F' E' v) = thomSpaceπ F E (g v) :=
  (TopPair.ordinaryPairQuotientπ_naturality_apply (P := discSpherePair F' E')
    (Q := discSpherePair F E) (TopPair.ofInclusionMap _ _ g hg) v).trans
      (congrArg (thomSpaceπ F E) <| TopPair.ofInclusionMap_fst_apply
        (X := TopCat.of (TotalSpace F' E')) (Y := TopCat.of (TotalSpace F E))
        (hst := sphereBundle_subset_discBundle F' E')
        (hst' := sphereBundle_subset_discBundle F E) g hg v)

@[simp]
theorem _root_.ContinuousMap.thomSpaceMapOfDiscBundle_basepoint
    (g : C(discBundle F' E', discBundle F E))
    (hg : ∀ v : discBundle F' E', (v : TotalSpace F' E') ∈ sphereBundle F' E' →
      (g v : TotalSpace F E) ∈ sphereBundle F E) :
    g.thomSpaceMapOfDiscBundle hg (thomSpaceBasepoint F' E') = thomSpaceBasepoint F E :=
  TopPair.ordinaryPairQuotientMap_basepoint _

@[simp]
theorem _root_.ContinuousMap.thomSpaceMapOfDiscBundle_id :
    (ContinuousMap.id (discBundle F E)).thomSpaceMapOfDiscBundle (fun _ hv ↦ hv) =
      𝟙 (thomSpace F E) :=
  (congrArg TopPair.ordinaryPairQuotientMap TopPair.ofInclusionMap_id).trans
    (TopPair.ordinaryPairQuotientMap_id _)

theorem _root_.ContinuousMap.thomSpaceMapOfDiscBundle_comp
    (g' : C(discBundle F E, discBundle F'' E''))
    (hg' : ∀ v : discBundle F E, (v : TotalSpace F E) ∈ sphereBundle F E →
      (g' v : TotalSpace F'' E'') ∈ sphereBundle F'' E'')
    (g : C(discBundle F' E', discBundle F E))
    (hg : ∀ v : discBundle F' E', (v : TotalSpace F' E') ∈ sphereBundle F' E' →
      (g v : TotalSpace F E) ∈ sphereBundle F E) :
    (g'.comp g).thomSpaceMapOfDiscBundle (fun v hv ↦ hg' (g v) (hg v hv)) =
      g.thomSpaceMapOfDiscBundle hg ≫ g'.thomSpaceMapOfDiscBundle hg' :=
  (congrArg TopPair.ordinaryPairQuotientMap <|
    TopPair.ofInclusionMap_comp (X := TopCat.of (TotalSpace F' E'))
      (Y := TopCat.of (TotalSpace F E)) (Z := TopCat.of (TotalSpace F'' E''))
      (sphereBundle_subset_discBundle F'' E'') g g' hg hg').trans
    (TopPair.ordinaryPairQuotientMap_comp _ _)

/-- **The map of Thom spaces of an isometric bundle map.** A continuous map `f : E' → E` of total
spaces with `‖f v‖ = ‖v‖` for every vector `v` induces the pointed map `Th(E') → Th(E)` sending the
image of `v ∈ D(E')` to the image of `f v ∈ D(E)`. This applies to a bundle map, over any map of the
bases, which is a linear isometry on every fibre. -/
def _root_.ContinuousMap.thomSpaceMap (f : C(TotalSpace F' E', TotalSpace F E))
    (hf : ∀ v, ‖(f v).snd‖ = ‖v.snd‖) : thomSpace F' E' ⟶ thomSpace F E :=
  ContinuousMap.thomSpaceMapOfDiscBundle
    ⟨fun v ↦ ⟨f v, mem_discBundle.2 ((hf v).trans_le (mem_discBundle.1 v.property))⟩,
      (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩
    fun v hv ↦ mem_sphereBundle.2 ((hf v).trans (mem_sphereBundle.1 hv))

@[simp]
theorem _root_.ContinuousMap.thomSpaceMap_thomSpaceπ (f : C(TotalSpace F' E', TotalSpace F E))
    (hf : ∀ v, ‖(f v).snd‖ = ‖v.snd‖) (v : discBundle F' E') :
    f.thomSpaceMap hf (thomSpaceπ F' E' v) =
      thomSpaceπ F E ⟨f v, mem_discBundle.2 ((hf v).trans_le (mem_discBundle.1 v.property))⟩ :=
  ContinuousMap.thomSpaceMapOfDiscBundle_thomSpaceπ _ _ v

@[simp]
theorem _root_.ContinuousMap.thomSpaceMap_basepoint (f : C(TotalSpace F' E', TotalSpace F E))
    (hf : ∀ v, ‖(f v).snd‖ = ‖v.snd‖) :
    f.thomSpaceMap hf (thomSpaceBasepoint F' E') = thomSpaceBasepoint F E :=
  ContinuousMap.thomSpaceMapOfDiscBundle_basepoint _ _

@[simp]
theorem _root_.ContinuousMap.thomSpaceMap_id :
    (ContinuousMap.id (TotalSpace F E)).thomSpaceMap (fun v ↦ by rw [ContinuousMap.id_apply]) =
      𝟙 (thomSpace F E) :=
  -- The identity of `E` restricts to the identity of `D(E)`, by evaluation.
  ContinuousMap.thomSpaceMapOfDiscBundle_id

theorem _root_.ContinuousMap.thomSpaceMap_comp (g : C(TotalSpace F E, TotalSpace F'' E''))
    (hg : ∀ v, ‖(g v).snd‖ = ‖v.snd‖) (f : C(TotalSpace F' E', TotalSpace F E))
    (hf : ∀ v, ‖(f v).snd‖ = ‖v.snd‖) :
    (g.comp f).thomSpaceMap (by simp [hf, hg]) = f.thomSpaceMap hf ≫ g.thomSpaceMap hg := by
  rw [ContinuousMap.thomSpaceMap, ContinuousMap.thomSpaceMap, ContinuousMap.thomSpaceMap,
    ← ContinuousMap.thomSpaceMapOfDiscBundle_comp]
  -- The restriction of `g ∘ f` to `D(E')` is the composite of the restrictions, by evaluation.
  rfl

/-- **Isometric bundles have homeomorphic Thom spaces.** A homeomorphism `e : E' ≃ₜ E` of total
spaces with `‖e v‖ = ‖v‖` for every vector `v` induces a pointed homeomorphism of Thom spaces. -/
def _root_.Homeomorph.thomSpaceCongr (e : TotalSpace F' E' ≃ₜ TotalSpace F E)
    (he : ∀ v, ‖(e v).snd‖ = ‖v.snd‖) : thomSpace F' E' ≃ₜ thomSpace F E :=
  have he' (v : TotalSpace F E) : ‖(e.symm v).snd‖ = ‖v.snd‖ := by
    rw [← he (e.symm v), e.apply_symm_apply]
  TopCat.homeoOfIso
    { hom := e.toContinuousMap.thomSpaceMap he
      inv := e.symm.toContinuousMap.thomSpaceMap he'
      -- The norm conditions are stated for the values of `e`, which are those of the bundled map by
      -- definition, so the composition law is applied as a term.
      hom_inv_id := (ContinuousMap.thomSpaceMap_comp _ he' _ he).symm.trans <| by
        rw [← ContinuousMap.thomSpaceMap_id]
        congr 1
        ext1 v
        exact e.symm_apply_apply v
      inv_hom_id := (ContinuousMap.thomSpaceMap_comp _ he _ he').symm.trans <| by
        rw [← ContinuousMap.thomSpaceMap_id]
        congr 1
        ext1 v
        exact e.apply_symm_apply v }

section Congr

variable (e : TotalSpace F' E' ≃ₜ TotalSpace F E) (he : ∀ v, ‖(e v).snd‖ = ‖v.snd‖)

/-- As a morphism of topological spaces `e.thomSpaceCongr he` is the map of Thom spaces induced by
`e`. The left-hand side is the form to which `simp` brings
`(TopCat.isoOfHomeo (e.thomSpaceCongr he)).hom`. -/
@[simp]
theorem _root_.Homeomorph.ofHom_thomSpaceCongr :
    TopCat.ofHom (e.thomSpaceCongr he).toContinuousMap =
      e.toContinuousMap.thomSpaceMap he :=
  (rfl)

@[simp]
theorem _root_.Homeomorph.thomSpaceCongr_thomSpaceπ (v : discBundle F' E') :
    e.thomSpaceCongr he (thomSpaceπ F' E' v) =
      thomSpaceπ F E ⟨e v, mem_discBundle.2 ((he v).trans_le (mem_discBundle.1 v.property))⟩ :=
  e.toContinuousMap.thomSpaceMap_thomSpaceπ he v

@[simp]
theorem _root_.Homeomorph.thomSpaceCongr_basepoint :
    e.thomSpaceCongr he (thomSpaceBasepoint F' E') = thomSpaceBasepoint F E :=
  e.toContinuousMap.thomSpaceMap_basepoint he

@[simp]
theorem _root_.Homeomorph.thomSpaceCongr_symm :
    (e.thomSpaceCongr he).symm =
      e.symm.thomSpaceCongr fun v ↦ by rw [← he (e.symm v), e.apply_symm_apply] :=
  (rfl)

end Congr

end Map

variable (F E)

/-! ### Thom spaces with empty sphere bundle -/

/-- **The Thom space over an empty base is a point.** -/
instance subsingleton_thomSpace [IsEmpty B] : Subsingleton (thomSpace F E) := by
  have (z : thomSpace F E) : z = thomSpaceBasepoint F E := by
    obtain ⟨v, -⟩ | h := exists_thomSpaceπ_or_eq_basepoint F E z
    · exact isEmptyElim (v : TotalSpace F E).proj
    · exact h
  exact ⟨fun z w ↦ (this z).trans (this w).symm⟩

/-- **The Thom space of a bundle with empty sphere bundle.** If the unit sphere bundle is empty, the
Thom space is the unit disc bundle with a disjoint basepoint. -/
def thomSpaceHomeomorphOfIsEmpty [IsEmpty (sphereBundle F E)] :
    thomSpace F E ≃ₜ discBundle F E ⊕ PUnit.{u + 1} :=
  haveI : IsEmpty (discSpherePair F E).snd := ‹IsEmpty (sphereBundle F E)›
  (discSpherePair F E).ordinaryPairQuotientEmptyHomeomorph

/-- The homeomorphism `TauCeti.thomSpaceHomeomorphOfIsEmpty` is the identity on the disc bundle. -/
@[simp]
theorem thomSpaceHomeomorphOfIsEmpty_thomSpaceπ [IsEmpty (sphereBundle F E)]
    (v : discBundle F E) :
    thomSpaceHomeomorphOfIsEmpty F E (thomSpaceπ F E v) = Sum.inl v :=
  haveI : IsEmpty (discSpherePair F E).snd := ‹IsEmpty (sphereBundle F E)›
  (discSpherePair F E).ordinaryPairQuotientEmptyHomeomorph_π v

/-- The homeomorphism `TauCeti.thomSpaceHomeomorphOfIsEmpty` sends the basepoint to the added
point. -/
@[simp]
theorem thomSpaceHomeomorphOfIsEmpty_basepoint [IsEmpty (sphereBundle F E)] :
    thomSpaceHomeomorphOfIsEmpty F E (thomSpaceBasepoint F E) = Sum.inr PUnit.unit :=
  haveI : IsEmpty (discSpherePair F E).snd := ‹IsEmpty (sphereBundle F E)›
  (discSpherePair F E).ordinaryPairQuotientEmptyHomeomorph_basepoint

section RankZero

variable [TopologicalSpace B] [NormedAddCommGroup F] [Subsingleton F] [FiberBundle F E]

/-- **The Thom space in rank zero.** For a bundle of rank zero the Thom space is the total space
with a disjoint basepoint. -/
def thomSpaceHomeomorphOfSubsingleton : thomSpace F E ≃ₜ TotalSpace F E ⊕ PUnit.{u + 1} :=
  (thomSpaceHomeomorphOfIsEmpty F E).trans
    (((Homeomorph.setCongr (discBundle_eq_univ_of_subsingleton (F := F) (E := E))).trans
      (Homeomorph.Set.univ _)).sumCongr (Homeomorph.refl _))

/-- The homeomorphism `TauCeti.thomSpaceHomeomorphOfSubsingleton` sends the image of a vector to
that vector. -/
@[simp]
theorem thomSpaceHomeomorphOfSubsingleton_thomSpaceπ (v : discBundle F E) :
    thomSpaceHomeomorphOfSubsingleton F E (thomSpaceπ F E v) = Sum.inl (v : TotalSpace F E) := by
  rw [thomSpaceHomeomorphOfSubsingleton, Homeomorph.trans_apply,
    thomSpaceHomeomorphOfIsEmpty_thomSpaceπ]
  -- `Homeomorph.setCongr` and `Homeomorph.Set.univ` keep the underlying point.
  rfl

/-- The homeomorphism `TauCeti.thomSpaceHomeomorphOfSubsingleton` sends the basepoint to the added
point. -/
@[simp]
theorem thomSpaceHomeomorphOfSubsingleton_basepoint :
    thomSpaceHomeomorphOfSubsingleton F E (thomSpaceBasepoint F E) = Sum.inr PUnit.unit := by
  rw [thomSpaceHomeomorphOfSubsingleton, Homeomorph.trans_apply,
    thomSpaceHomeomorphOfIsEmpty_basepoint]
  -- The second summand is mapped by the identity.
  rfl

end RankZero

end TauCeti
