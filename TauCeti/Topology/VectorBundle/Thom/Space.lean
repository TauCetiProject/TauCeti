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
`S(E)`, together with the image of the basepoint (`TauCeti.thomSpaceDesc`,
`TauCeti.thomSpace_hom_ext`). Maps out of the product of the Thom space with a locally compact space
are described in the same way, over any base (`TauCeti.continuous_thomSpace_prod_iff`).

In particular the Thom space is functorial: a continuous map `f : E' → E` of total spaces which
preserves the norms of vectors, such as a bundle map which is a linear isometry on every fibre,
carries `D(E')` to `D(E)` and `S(E')` to `S(E)` and so induces a pointed map `Th(E') → Th(E)`
(`TauCeti.thomSpaceMap`), compatibly with identities and composition. The ranks and the bases may
differ. A norm-preserving homeomorphism of total spaces induces a homeomorphism of Thom spaces
(`TauCeti.thomSpaceCongr`).

The Thom space is compact if the unit disc bundle is (`TauCeti.compactSpace_thomSpace`). It is
Hausdorff if the norm is continuous on the total space (`TauCeti.ContinuousFiberNorm`) and the unit
disc bundle is regular and Hausdorff (`TauCeti.t2Space_thomSpace`).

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
      Continuous fun y ↦ f (thomSpaceBasepoint F E, y) := by
  refine ⟨fun h ↦ ⟨h.comp (((thomSpaceπ F E).hom.continuous.comp continuous_fst).prodMk
    continuous_snd), h.comp (.prodMk_right _)⟩, fun ⟨hD, hpt⟩ ↦ ?_⟩
  refine (isQuotientMap_sumElim_thomSpaceπ F E).continuous_lift_prod_left ?_
  rw [← Homeomorph.sumProdDistrib.symm.comp_continuous_iff']
  exact continuous_sum_dom.2 ⟨hD, hpt.comp continuous_snd⟩

/-- A map out of the product of a locally compact space `Y` with a Thom space is continuous exactly
when it is continuous on `Y × D(E)` and on `Y × {*}`. -/
theorem continuous_prod_thomSpace_iff {Y : Type v} [TopologicalSpace Y] [LocallyCompactSpace Y]
    {Z : Type w} [TopologicalSpace Z] {f : Y × thomSpace F E → Z} :
    Continuous f ↔ Continuous (fun p : Y × discBundle F E ↦ f (p.1, thomSpaceπ F E p.2)) ∧
      Continuous fun y ↦ f (y, thomSpaceBasepoint F E) := by
  rw [← (Homeomorph.prodComm _ _).comp_continuous_iff', continuous_thomSpace_prod_iff,
    ← (Homeomorph.prodComm Y (discBundle F E)).comp_continuous_iff']
  -- The conditions are the same up to evaluating `Homeomorph.prodComm`.
  rfl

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
def thomSpaceDesc : thomSpace F E ⟶ Y :=
  (discSpherePair F E).ordinaryPairQuotientDesc f y fun v ↦ h _ v.property

@[reassoc (attr := simp), elementwise (attr := simp)]
theorem thomSpaceπ_desc : thomSpaceπ F E ≫ thomSpaceDesc f y h = f :=
  (discSpherePair F E).ordinaryPairQuotientπ_desc _ _ _

@[simp]
theorem thomSpaceDesc_basepoint : thomSpaceDesc f y h (thomSpaceBasepoint F E) = y :=
  (discSpherePair F E).ordinaryPairQuotientDesc_basepoint _ _ _

end Desc

/-! ### Compactness and separation -/

variable (F E) in
/-- The Thom space of a bundle with compact unit disc bundle is compact. -/
instance compactSpace_thomSpace [CompactSpace (discBundle F E)] : CompactSpace (thomSpace F E) :=
  haveI : CompactSpace (discSpherePair F E).fst := ‹CompactSpace (discBundle F E)›
  (discSpherePair F E).compactSpace_ordinaryPairQuotient

variable (F E) in
/-- The Thom space of a bundle with continuous fibre norm is Hausdorff if the unit disc bundle is
regular and Hausdorff, for instance if it is compact and Hausdorff. -/
instance t2Space_thomSpace [T3Space (discBundle F E)] [ContinuousFiberNorm F E] :
    T2Space (thomSpace F E) :=
  haveI : T3Space (discSpherePair F E).fst := ‹T3Space (discBundle F E)›
  (discSpherePair F E).t2Space_ordinaryPairQuotient (by
    have h : range (discSpherePair F E).map =
        {v : discBundle F E | (v : TotalSpace F E) ∈ sphereBundle F E} :=
      Set.ext fun v : discBundle F E ↦
        ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.property, fun hv ↦ ⟨(⟨v, hv⟩ : sphereBundle F E), rfl⟩⟩
    rw [h]
    exact (isClosed_sphereBundle F E).preimage continuous_subtypeVal)

/-! ### Functoriality -/

section Map

variable {B' : Type u} {F' : Type*} {E' : B' → Type u} [∀ b, NormedAddCommGroup (E' b)]
  [TopologicalSpace (TotalSpace F' E')] {B'' : Type u} {F'' : Type*} {E'' : B'' → Type u}
  [∀ b, NormedAddCommGroup (E'' b)] [TopologicalSpace (TotalSpace F'' E'')]

/-- **The map of Thom spaces of an isometric bundle map.** A continuous map `f : E' → E` of total
spaces with `‖f v‖ = ‖v‖` for every vector `v` induces the pointed map `Th(E') → Th(E)` sending the
image of `v ∈ D(E')` to the image of `f v ∈ D(E)`. This applies to a bundle map, over any map of the
bases, which is a linear isometry on every fibre. -/
def thomSpaceMap (f : C(TotalSpace F' E', TotalSpace F E)) (hf : ∀ v, ‖(f v).snd‖ = ‖v.snd‖) :
    thomSpace F' E' ⟶ thomSpace F E :=
  thomSpaceDesc
    (TopCat.ofHom ⟨fun v ↦ ⟨f v, mem_discBundle.2 ((hf v).trans_le (mem_discBundle.1 v.property))⟩,
      (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩ ≫ thomSpaceπ F E)
    (thomSpaceBasepoint F E) fun v hv ↦
      thomSpaceπ_apply_of_mem_sphereBundle F E _
        (mem_sphereBundle.2 ((hf v).trans (mem_sphereBundle.1 hv)))

@[simp]
theorem thomSpaceMap_thomSpaceπ (f : C(TotalSpace F' E', TotalSpace F E))
    (hf : ∀ v, ‖(f v).snd‖ = ‖v.snd‖) (v : discBundle F' E') :
    thomSpaceMap f hf (thomSpaceπ F' E' v) =
      thomSpaceπ F E ⟨f v, mem_discBundle.2 ((hf v).trans_le (mem_discBundle.1 v.property))⟩ :=
  thomSpaceπ_desc_apply _ _ _ v

@[simp]
theorem thomSpaceMap_basepoint (f : C(TotalSpace F' E', TotalSpace F E))
    (hf : ∀ v, ‖(f v).snd‖ = ‖v.snd‖) :
    thomSpaceMap f hf (thomSpaceBasepoint F' E') = thomSpaceBasepoint F E :=
  thomSpaceDesc_basepoint _ _ _

@[simp]
theorem thomSpaceMap_id :
    thomSpaceMap (ContinuousMap.id (TotalSpace F E)) (fun v ↦ by rw [ContinuousMap.id_apply]) =
      𝟙 (thomSpace F E) := by
  refine thomSpace_hom_ext (TopCat.ext fun v ↦ ?_) (by simp)
  rw [ConcreteCategory.comp_apply, thomSpaceMap_thomSpaceπ]
  simp

theorem thomSpaceMap_comp (g : C(TotalSpace F E, TotalSpace F'' E''))
    (hg : ∀ v, ‖(g v).snd‖ = ‖v.snd‖) (f : C(TotalSpace F' E', TotalSpace F E))
    (hf : ∀ v, ‖(f v).snd‖ = ‖v.snd‖) :
    thomSpaceMap (g.comp f) (by simp [hf, hg]) =
      thomSpaceMap f hf ≫ thomSpaceMap g hg := by
  refine thomSpace_hom_ext (TopCat.ext fun v ↦ ?_) (by simp)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    thomSpaceMap_thomSpaceπ, thomSpaceMap_thomSpaceπ, thomSpaceMap_thomSpaceπ]
  -- Both sides are the image of `g (f v)`: the composite of continuous maps is evaluated.
  rfl

/-- **Isometric bundles have homeomorphic Thom spaces.** A homeomorphism `e : E' ≃ₜ E` of total
spaces with `‖e v‖ = ‖v‖` for every vector `v` induces a pointed homeomorphism of Thom spaces. -/
def thomSpaceCongr (e : TotalSpace F' E' ≃ₜ TotalSpace F E) (he : ∀ v, ‖(e v).snd‖ = ‖v.snd‖) :
    thomSpace F' E' ≃ₜ thomSpace F E :=
  have he' (v : TotalSpace F E) : ‖(e.symm v).snd‖ = ‖v.snd‖ := by
    rw [← he (e.symm v), e.apply_symm_apply]
  TopCat.homeoOfIso
    { hom := thomSpaceMap ⟨e, e.continuous⟩ he
      inv := thomSpaceMap ⟨e.symm, e.symm.continuous⟩ he'
      hom_inv_id := by
        rw [← thomSpaceMap_comp, ← thomSpaceMap_id]
        congr 1
        ext1 v
        exact e.symm_apply_apply v
      inv_hom_id := by
        rw [← thomSpaceMap_comp, ← thomSpaceMap_id]
        congr 1
        ext1 v
        exact e.apply_symm_apply v }

section Congr

variable (e : TotalSpace F' E' ≃ₜ TotalSpace F E) (he : ∀ v, ‖(e v).snd‖ = ‖v.snd‖)

@[simp]
theorem thomSpaceCongr_thomSpaceπ (v : discBundle F' E') :
    thomSpaceCongr e he (thomSpaceπ F' E' v) =
      thomSpaceπ F E ⟨e v, mem_discBundle.2 ((he v).trans_le (mem_discBundle.1 v.property))⟩ :=
  thomSpaceMap_thomSpaceπ ⟨e, e.continuous⟩ he v

@[simp]
theorem thomSpaceCongr_basepoint :
    thomSpaceCongr e he (thomSpaceBasepoint F' E') = thomSpaceBasepoint F E :=
  thomSpaceMap_basepoint ⟨e, e.continuous⟩ he

@[simp]
theorem thomSpaceCongr_symm :
    (thomSpaceCongr e he).symm =
      thomSpaceCongr e.symm fun v ↦ by rw [← he (e.symm v), e.apply_symm_apply] :=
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
