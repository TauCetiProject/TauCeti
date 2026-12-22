/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Pi.Finset
public import TauCeti.Topology.ImplicitAtlas.Iso
public import TauCeti.Topology.Homeomorph.Cast
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Relabelling, subatlases and finite subatlases of implicit atlases

An implicit atlas `𝒜` indexed by `A` can be pulled back along an injective map `f : A' ↪ A` of
index types: the relabelled atlas `𝒜.relabel f h` has isotropy group `Γ_(f α)`, obstruction space
`E_(f α)` and Kuranishi map `s_(f α)` at the index `α ∈ A'`, and thickening `X_(f I)` at a finite
`I ⊆ A'`. It is an implicit atlas exactly when the regular footprints `V_(f I)` still cover `X`,
which is the hypothesis `h`; every other axiom transfers from `𝒜`. Its footprints are those of
`𝒜` (`TauCeti.ImplicitAtlas.footprint_relabel`).

Relabelling is compatible with isomorphisms of atlases (`TauCeti.ImplicitAtlas.Core.Iso`). An
isomorphism `𝒜 ≅ 𝒜'` induces an isomorphism of the relabellings along `f`
(`TauCeti.ImplicitAtlas.Core.Iso.relabel`). Relabelling along the identity gives an atlas
isomorphic to `𝒜` (`TauCeti.ImplicitAtlas.relabelReflIso`), and relabelling along `f` and then
along `g : A'' ↪ A'` gives an atlas isomorphic to the relabelling along the composite `g.trans f`
(`TauCeti.ImplicitAtlas.relabelRelabelIso`). Neither is an equality of atlases: the thickening
`X_((I.map g).map f)` of the first is a thickening at a finite set of indices equal to, but not
definitionally equal to, the index set `I.map (g.trans f)` of the second. The two are identified
by the cast homeomorphism `Homeomorph.cast` (`TauCeti.Topology.Homeomorph.Cast`), which carries
all the data of one atlas to the data of the other.

The *subatlas* `𝒜.restrict S h` on a set `S ⊆ A` of indices is the relabelling along the inclusion
`S ↪ A`, defined when the footprints `V_I` with `I ⊆ S` cover `X`. A compact `X` is covered by
finitely many footprints, and the union of their index sets is finite
(`TauCeti.ImplicitAtlas.exists_finset_iUnion_footprint_eq_univ`), so every implicit atlas on a
compact space has a finite subatlas. The covering hypothesis cannot be dropped: the atlas
`s(x) = xᵐ` on a point has `V_∅ = ∅` (`TauCeti.ImplicitAtlas.footprint_powAtlas_empty`), so it does
not restrict to the empty set of indices.

The virtual cochain complexes built from an implicit atlas use only a finite subatlas, so the
finite subatlases are the input of that construction.

## Main definitions

* `TauCeti.ImplicitAtlas.relabelAct`: the actions on `X_(f I)` of the relabelled groups
  `∏_(α ∈ I) Γ_(f α)`, through the relabelling isomorphism `MulEquiv.piFinsetMap`.
* `TauCeti.ImplicitAtlas.relabelKuranishi`: the relabelled Kuranishi maps.
* `TauCeti.ImplicitAtlas.relabel`: the relabelling of an implicit atlas along an embedding of
  index types.
* `TauCeti.ImplicitAtlas.restrict`: the subatlas on a set of indices.
* `TauCeti.ImplicitAtlas.Core.Iso.relabel`: the isomorphism of relabellings induced by an
  isomorphism of atlases.
* `TauCeti.ImplicitAtlas.relabelReflIso`: the isomorphism between the relabelling of `𝒜` along
  the identity and `𝒜`.
* `TauCeti.ImplicitAtlas.relabelRelabelIso`: relabellings compose up to isomorphism.

## Main results

* `TauCeti.ImplicitAtlas.kuranishiZeroSet_relabelKuranishi`: the zero sets of the relabelled
  Kuranishi maps are those of the original ones.
* `TauCeti.ImplicitAtlas.footprint_relabel`, `TauCeti.ImplicitAtlas.footprint_restrict`: the
  footprints of a relabelled atlas and of a subatlas.
* `TauCeti.ImplicitAtlas.exists_finset_iUnion_footprint_eq_univ`: on a compact space, the
  footprints of the subsets of some finite set of indices cover.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 3.1.1,
  Remark 3.1.5 and Section 5.2.
-/

public section

open Set Topology
open Finset hiding range

namespace TauCeti.ImplicitAtlas

variable {A A' : Type*} (f : A' ↪ A)

section Relabel

/-- The actions of the relabelled groups `∏_(α ∈ I) Γ_(f α)` on the thickenings `X_(f I)`: the
action of `Γ_(f I)` composed with the relabelling isomorphism `∏_(α ∈ I) Γ_(f α) ≃* Γ_(f I)`. -/
noncomputable def relabelAct {Γ : A → Type*} [∀ α, MulOneClass (Γ α)] {T : Finset A → Type*}
    [∀ I, TopologicalSpace (T I)] (act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I))
    (I : Finset A') : ((α : I) → Γ (f α)) →* (T (I.map f) ≃ₜ T (I.map f)) :=
  (act (I.map f)).comp (MulEquiv.piFinsetMap Γ f I).toMonoidHom

@[simp]
theorem relabelAct_apply {Γ : A → Type*} [∀ α, MulOneClass (Γ α)] {T : Finset A → Type*}
    [∀ I, TopologicalSpace (T I)] (act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I))
    (I : Finset A') (g : (α : I) → Γ (f α)) :
    relabelAct f act I g =
      act (I.map f) (MulEquiv.piFinsetMap Γ f I g) :=
  (rfl)

/-- The relabelled Kuranishi maps `s_(f α) : X_(f J) → E_(f α)`, for `α ∈ J`. -/
def relabelKuranishi {T : Finset A → Type*} {E : A → Type*}
    (s : ∀ (J : Finset A) (α : J), T J → E α) (J : Finset A') (α : J) : T (J.map f) → E (f α) :=
  s (J.map f) ⟨f α, mem_map_of_mem f α.property⟩

@[simp]
theorem relabelKuranishi_apply {T : Finset A → Type*} {E : A → Type*}
    (s : ∀ (J : Finset A) (α : J), T J → E α) (J : Finset A') (α : J) (x : T (J.map f)) :
    relabelKuranishi f s J α x = s (J.map f) ⟨f α, mem_map_of_mem f α.property⟩ x :=
  (rfl)

/-- The zero sets of the relabelled Kuranishi maps are those of the original ones:
`Z_IJ = Z_(f I)(f J)`. -/
@[simp]
theorem kuranishiZeroSet_relabelKuranishi {T : Finset A → Type*} {E : A → Type*}
    [∀ α, Zero (E α)] (s : ∀ (J : Finset A) (α : J), T J → E α) (I J : Finset A') :
    kuranishiZeroSet (T := fun J ↦ T (J.map f)) (E := fun α ↦ E (f α)) (relabelKuranishi f s) I J =
      kuranishiZeroSet s (I.map f) (J.map f) := by
  ext x
  simp only [mem_kuranishiZeroSet, relabelKuranishi]
  refine ⟨fun hx ⟨β, hβ⟩ hβI ↦ ?_, fun hx α hαI ↦ hx _ fun h ↦ hαI ((mem_map' f).1 h)⟩
  obtain ⟨α, hα, rfl⟩ := mem_map.1 hβ
  exact hx ⟨α, hα⟩ fun h ↦ hβI (mem_map_of_mem f h)

variable [DecidableEq A] [DecidableEq A'] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {d : ℤ} (𝒜 : ImplicitAtlas Γ E ρ T act X d)

/-- The footprint map `ψ_IJ` of the relabelled atlas: the footprint map `ψ_(f I)(f J)` of `𝒜`,
on the zero set `Z_IJ = Z_(f I)(f J)`. -/
private noncomputable def relabelFootprintMap {I J : Finset A'} (h : I ⊆ J) :
    kuranishiZeroSet (T := fun J ↦ T (J.map f)) (E := fun α ↦ E (f α))
      (relabelKuranishi f 𝒜.kuranishi) I J → T (I.map f) :=
  𝒜.footprintMap (map_subset_map.2 h) ∘
    Homeomorph.setCongr (kuranishiZeroSet_relabelKuranishi f 𝒜.kuranishi I J)

omit [DecidableEq A'] in
private theorem range_relabelFootprintMap {I J : Finset A'} (h : I ⊆ J) :
    range (relabelFootprintMap f 𝒜 h) = range (𝒜.footprintMap (map_subset_map.2 h)) :=
  (Homeomorph.setCongr _).surjective.range_comp _

/-- The **relabelling** of an implicit atlas along an embedding `f : A' ↪ A` of index types, when
the regular footprints `V_(f I)` cover `X`. At `α ∈ A'` and finite `I ⊆ J ⊆ A'` its group,
obstruction space and Kuranishi map are `Γ_(f α)`, `E_(f α)` and `s_(f α)`, and its thickening,
regular locus and footprint map are `X_(f I)`, `X_(f I)^reg` and `ψ_(f I)(f J)`. -/
noncomputable def relabel (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) :
    ImplicitAtlas (fun α ↦ Γ (f α)) (fun α ↦ E (f α)) (fun α ↦ ρ (f α)) (fun I ↦ T (I.map f))
      (relabelAct f act) X d where
  -- `T (∅.map f)` is `T ∅` by definition, since `Finset.map_empty` holds by `rfl`.
  baseHomeomorph := 𝒜.baseHomeomorph
  kuranishi := relabelKuranishi f 𝒜.kuranishi
  continuous_kuranishi I α := 𝒜.continuous_kuranishi _ _
  kuranishi_act I α g x := by
    rw [relabelKuranishi, relabelAct_apply, 𝒜.kuranishi_act, MulEquiv.piFinsetMap_apply_mk]
  regLocus I := 𝒜.regLocus (I.map f)
  isOpen_regLocus I := 𝒜.isOpen_regLocus _
  act_mem_regLocus I g x hx := 𝒜.act_mem_regLocus _ _ x hx
  footprintMap _ _ := relabelFootprintMap f 𝒜
  continuous_footprintMap _ _ h :=
    (𝒜.continuous_footprintMap _).comp (Homeomorph.setCongr _).continuous
  footprintMap_act I J h g x hx := by
    simp only [relabelFootprintMap, Function.comp_apply, relabelAct_apply]
    exact (𝒜.footprintMap_act (map_subset_map.2 h) _ ⟨x.val, _⟩ _).trans
      (congrArg (fun γ ↦ act (I.map f) γ _) (MulEquiv.restrict₂_piFinsetMap Γ f h g))
  footprintMap_self I x := 𝒜.footprintMap_self _ x
  footprintMap_footprintMap I J K hIJ hJK x hx hx' :=
    𝒜.footprintMap_footprintMap (map_subset_map.2 hIJ) (map_subset_map.2 hJK) ⟨x.val, _⟩ _ _
  kuranishi_footprintMap I J h x α :=
    𝒜.kuranishi_footprintMap (map_subset_map.2 h) ⟨x.val, _⟩ ⟨f α, mem_map_of_mem f α.property⟩
  isOpen_range_footprintMap I J h := by
    rw [range_relabelFootprintMap]
    exact 𝒜.isOpen_range_footprintMap _
  range_footprintMap_inter I J₁ J₂ h₁ h₂ := by
    simp only [range_relabelFootprintMap]
    rw [𝒜.range_footprintMap_inter]
    exact 𝒜.range_footprintMap_eq_of_eq _ _ (map_union J₁ J₂).symm
  footprintMap_mem_range_iff I J K hIJ hJK x := by
    simp only [range_relabelFootprintMap]
    exact 𝒜.footprintMap_mem_range_iff (map_subset_map.2 hIJ) (map_subset_map.2 hJK) ⟨x.val, _⟩
  isQuotientMap_footprintMap I J h := by
    -- `ψ_IJ` corestricted to its image is that of `ψ_(f I)(f J)`, up to the identifications of
    -- the equal zero sets and of the equal images.
    have key : rangeFactorization (relabelFootprintMap f 𝒜 h) =
        Homeomorph.setCongr (range_relabelFootprintMap f 𝒜 h).symm ∘
          rangeFactorization (𝒜.footprintMap (map_subset_map.2 h)) ∘
            Homeomorph.setCongr (kuranishiZeroSet_relabelKuranishi f 𝒜.kuranishi I J) :=
      (rfl)
    rw [key]
    exact (Homeomorph.setCongr _).isQuotientMap.comp
      ((𝒜.isQuotientMap_footprintMap _).comp (Homeomorph.setCongr _).isQuotientMap)
  footprintMap_eq_footprintMap_iff I J h x y := by
    let Φ := MulEquiv.piFinsetMap Γ f J
    refine (𝒜.footprintMap_eq_footprintMap_iff (map_subset_map.2 h) ⟨x.val, _⟩ ⟨y.val, _⟩).trans
      ⟨fun ⟨g, hg, hgx⟩ ↦ ⟨Φ.symm g, ?_, ?_⟩, fun ⟨g, hg, hgx⟩ ↦ ⟨Φ g, ?_, hgx⟩⟩
    · rw [← (MulEquiv.piFinsetMap Γ f I).map_eq_one_iff, ← MulEquiv.restrict₂_piFinsetMap,
        MulEquiv.apply_symm_apply, hg]
    · simpa [Φ] using hgx
    · rw [MulEquiv.restrict₂_piFinsetMap Γ f h g, hg, map_one]
  mem_regLocus_of_footprintMap_mem I J h x hx :=
    𝒜.mem_regLocus_of_footprintMap_mem (map_subset_map.2 h) ⟨x.val, _⟩ hx
  eq_one_of_act_eq I J h x hx g hg hgx := by
    refine (MulEquiv.piFinsetMap Γ f J).map_eq_one_iff.1 <|
      𝒜.eq_one_of_act_eq (map_subset_map.2 h) ⟨x.val, _⟩ hx _ ?_ hgx
    rw [MulEquiv.restrict₂_piFinsetMap Γ f h g, hg, map_one]
  exists_openPartialHomeomorph I J h x hx := by
    obtain ⟨n, hn, e, hxe, he⟩ :=
      𝒜.exists_openPartialHomeomorph (map_subset_map.2 h) ⟨x.val, _⟩ hx
    -- The indices `J \ I` correspond to the indices `f J \ f I` of the original atlas.
    let σ : ↥(J \ I) ≃ ↥(J.map f \ I.map f) :=
      ((J \ I).equivMap f).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [map_sdiff])
    refine ⟨n, by rw [hn, sum_map], e.transHomeomorph ((Homeomorph.refl _).prodCongr
      (Homeomorph.piCongrLeft (Y := fun α : ↥(J.map f \ I.map f) ↦ E α) σ).symm), hxe,
      fun y hy ↦ ?_⟩
    -- Both sides are `s_(f α)(y)` for `α ∈ J \ I`, since `σ α` is `f α` by definition.
    refine funext fun α ↦ ?_
    rw [kuranishiSdiff_apply, relabelKuranishi_apply]
    exact (congrFun (he y hy) (σ α)).trans (kuranishiSdiff_apply _ _ _ _ _)
  exists_footprintMap_eq y := by
    obtain ⟨I, hI⟩ := mem_iUnion.1 (hf.ge (mem_univ y))
    obtain ⟨x, hx, hxy⟩ := 𝒜.mem_footprint.1 hI
    exact ⟨I, ⟨x.val, (kuranishiZeroSet_relabelKuranishi f 𝒜.kuranishi ∅ I).symm ▸ x.property⟩, hx,
        hxy⟩

variable (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

/-- The base identification of the relabelled atlas is that of `𝒜`; its source `X_(f ∅)` is
`X_∅` by definition, since `Finset.map_empty` holds by `rfl`. -/
@[simp]
theorem baseHomeomorph_relabel : (𝒜.relabel f hf).baseHomeomorph = 𝒜.baseHomeomorph :=
  (rfl)

/-- The Kuranishi maps of the relabelled atlas are `s_(f α) : X_(f J) → E_(f α)`. -/
@[simp]
theorem kuranishi_relabel : (𝒜.relabel f hf).kuranishi = relabelKuranishi f 𝒜.kuranishi :=
  (rfl)

/-- The regular loci of the relabelled atlas are `X_(f I)^reg`. -/
@[simp]
theorem regLocus_relabel (I : Finset A') : (𝒜.relabel f hf).regLocus I = 𝒜.regLocus (I.map f) :=
  (rfl)

/-- The zero sets of the relabelled atlas are those of `𝒜`: `Z_IJ = Z_(f I)(f J)`. -/
theorem kuranishiZeroSet_relabel (I J : Finset A') :
    kuranishiZeroSet (T := fun J ↦ T (J.map f)) (E := fun α ↦ E (f α))
        (𝒜.relabel f hf).kuranishi I J =
      kuranishiZeroSet 𝒜.kuranishi (I.map f) (J.map f) := by
  rw [kuranishi_relabel]
  exact kuranishiZeroSet_relabelKuranishi f 𝒜.kuranishi I J

/-- The footprint maps of the relabelled atlas are those of `𝒜`: `ψ_IJ = ψ_(f I)(f J)`. -/
theorem footprintMap_relabel {I J : Finset A'} (h : I ⊆ J)
    (x : kuranishiZeroSet (T := fun J ↦ T (J.map f)) (E := fun α ↦ E (f α))
      (𝒜.relabel f hf).kuranishi I J) :
    (𝒜.relabel f hf).footprintMap h x =
      𝒜.footprintMap (map_subset_map.2 h) ⟨x.val, 𝒜.kuranishiZeroSet_relabel f hf I J ▸ x.property⟩
          :=
  (rfl)

/-- The footprints of the relabelled atlas are those of `𝒜`: `V_I = V_(f I)`. -/
@[simp]
theorem footprint_relabel (I : Finset A') :
    (𝒜.relabel f hf).footprint I = 𝒜.footprint (I.map f) := by
  ext y
  simp only [Core.mem_footprint]
  -- The footprint maps `ψ_∅I` and `ψ_∅(f I)` agree on the equal zero sets `Z_∅I = Z_∅(f I)`.
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x.val, 𝒜.kuranishiZeroSet_relabel f hf ∅ I ▸ x.property⟩, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x.val, (𝒜.kuranishiZeroSet_relabel f hf ∅ I).symm ▸ x.property⟩, hx, rfl⟩

end Relabel

section RelabelIso

/-! ### Relabelling and isomorphisms

Relabelling is functorial in isomorphisms of atlases, relabelling along the identity changes
nothing, and relabelling twice is relabelling along the composite, up to isomorphism. The
thickenings `X_((I.map g).map f)` and `X_(I.map (g.trans f))` are thickenings at equal, but not
definitionally equal, finite sets of indices, and they are identified by `Homeomorph.cast`. -/

variable [DecidableEq A] [DecidableEq A'] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {d : ℤ} (𝒜 : ImplicitAtlas Γ E ρ T act X d)

omit [DecidableEq A] [∀ α, Finite (Γ α)] [∀ I, T2Space (T I)] in
/-- `X_I ≃ₜ X_I'` is equivariant for families of group elements with the same coordinates. -/
private theorem cast_act {I I' : Finset A} (h : I = I') (g : (α : I) → Γ α)
    (g' : (α : I') → Γ α) (hg : ∀ a (ha : a ∈ I) (ha' : a ∈ I'), g ⟨a, ha⟩ = g' ⟨a, ha'⟩)
    (x : T I) : Homeomorph.cast T h (act I g x) = act I' g' (Homeomorph.cast T h x) := by
  subst h
  obtain rfl : g = g' := funext fun α ↦ hg α α.property α.property
  simp only [Homeomorph.cast_refl, Homeomorph.refl_apply, id_eq]

/-- `X_I ≃ₜ X_I'` carries the Kuranishi maps of `𝒜` at `I` to those at `I'`. -/
private theorem kuranishi_cast {I I' : Finset A} (h : I = I') (a : A) (ha : a ∈ I)
    (ha' : a ∈ I') (x : T I) :
    𝒜.kuranishi I' ⟨a, ha'⟩ (Homeomorph.cast T h x) = 𝒜.kuranishi I ⟨a, ha⟩ x := by
  subst h
  simp only [Homeomorph.cast_refl, Homeomorph.refl_apply, id_eq]

/-- `X_I ≃ₜ X_I'` carries the regular locus of `𝒜` at `I` onto that at `I'`. -/
private theorem cast_mem_regLocus_iff {I I' : Finset A} (h : I = I') (x : T I) :
    Homeomorph.cast T h x ∈ 𝒜.regLocus I' ↔ x ∈ 𝒜.regLocus I := by
  subst h
  simp only [Homeomorph.cast_refl, Homeomorph.refl_apply, id_eq]

/-- The identifications `X_I ≃ₜ X_I'` and `X_J ≃ₜ X_J'` intertwine the footprint maps of `𝒜`. -/
private theorem footprintMap_cast {I I' J J' : Finset A} (hI : I = I') (hJ : J = J')
    (h : I ⊆ J) (h' : I' ⊆ J') (x : kuranishiZeroSet 𝒜.kuranishi I J)
    (hx : Homeomorph.cast T hJ x ∈ kuranishiZeroSet 𝒜.kuranishi I' J') :
    𝒜.footprintMap h' ⟨Homeomorph.cast T hJ x, hx⟩ =
      Homeomorph.cast T hI (𝒜.footprintMap h x) := by
  subst hI hJ
  simp only [Homeomorph.cast_refl, Homeomorph.refl_apply, id_eq]

variable {Γ' : A → Type*} [∀ α, Group (Γ' α)] [∀ α, Finite (Γ' α)]
  {E' : A → Type*} [∀ α, NormedAddCommGroup (E' α)] [∀ α, NormedSpace ℝ (E' α)]
  [∀ α, FiniteDimensional ℝ (E' α)] {ρ' : ∀ α, Representation ℝ (Γ' α) (E' α)}
  {T' : Finset A → Type*} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ' α) →* (T' I ≃ₜ T' I)} {d' : ℤ}
  {𝒜' : ImplicitAtlas Γ' E' ρ' T' act' X d'}

variable {𝒜} in
/-- **Relabelling is functorial in isomorphisms**: an isomorphism `𝒜 ≅ 𝒜'` induces an
isomorphism of the relabellings along `f`, with the pieces `σ_(f α)`, `L_(f α)` and
`Φ_(f I)`. -/
noncomputable def Core.Iso.relabel (Φ : 𝒜.toCore.Iso 𝒜'.toCore)
    (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) :
    (𝒜.relabel f hf).toCore.Iso (𝒜'.relabel f (Φ.iUnion_footprint_eq_univ hf)).toCore
    where
  groupEquiv α := Φ.groupEquiv (f α)
  obstructionEquiv α := Φ.obstructionEquiv (f α)
  obstructionEquiv_rep α := Φ.obstructionEquiv_rep (f α)
  thickeningHomeomorph I := Φ.thickeningHomeomorph (I.map f)
  thickeningHomeomorph_act I g x := by
    simp only [relabelAct_apply]
    rw [Φ.thickeningHomeomorph_act]
    congr 2
    ext ⟨b, hb⟩
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hb
    -- `⟨f a, hb⟩` is `⟨f a, mem_map_of_mem f ha⟩`, by proof irrelevance.
    exact congrArg (Φ.groupEquiv (f a)) (MulEquiv.piFinsetMap_apply_mk Γ f I g ⟨a, ha⟩) |>.trans
      (MulEquiv.piFinsetMap_apply_mk Γ' f I (fun α ↦ Φ.groupEquiv (f α) (g α)) ⟨a, ha⟩).symm
  -- `∅.map f` is `∅` by definition (`Finset.map_empty` holds by `rfl`), so `Φ_(∅.map f)` is
  -- `Φ_∅`.
  baseHomeomorph_thickeningHomeomorph x := by
    rw [baseHomeomorph_relabel, baseHomeomorph_relabel]
    exact Φ.baseHomeomorph_thickeningHomeomorph x
  kuranishi_thickeningHomeomorph I α x := by
    rw [kuranishi_relabel, kuranishi_relabel, relabelKuranishi_apply, relabelKuranishi_apply]
    exact Φ.kuranishi_thickeningHomeomorph (I.map f) ⟨f α, mem_map_of_mem f α.property⟩ x
  thickeningHomeomorph_mem_regLocus_iff I x := by
    rw [regLocus_relabel, regLocus_relabel]
    exact Φ.thickeningHomeomorph_mem_regLocus_iff (I.map f) x
  footprintMap_thickeningHomeomorph I J h x hx := by
    rw [footprintMap_relabel, footprintMap_relabel]
    exact Φ.footprintMap_thickeningHomeomorph (map_subset_map.2 h)
      ⟨x.val, 𝒜.kuranishiZeroSet_relabel f hf I J ▸ x.property⟩
      (𝒜'.kuranishiZeroSet_relabel f _ I J ▸ hx)

variable {𝒜} in
@[simp]
theorem Core.Iso.relabel_groupEquiv (Φ : 𝒜.toCore.Iso 𝒜'.toCore)
    (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) (α : A') :
    (Φ.relabel f hf).groupEquiv α = Φ.groupEquiv (f α) :=
  (rfl)

variable {𝒜} in
@[simp]
theorem Core.Iso.relabel_obstructionEquiv (Φ : 𝒜.toCore.Iso 𝒜'.toCore)
    (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) (α : A') :
    (Φ.relabel f hf).obstructionEquiv α = Φ.obstructionEquiv (f α) :=
  (rfl)

variable {𝒜} in
@[simp]
theorem Core.Iso.relabel_thickeningHomeomorph (Φ : 𝒜.toCore.Iso 𝒜'.toCore)
    (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) (I : Finset A') :
    (Φ.relabel f hf).thickeningHomeomorph I = Φ.thickeningHomeomorph (I.map f) :=
  (rfl)

variable {𝒜} in
@[simp]
theorem Core.Iso.relabel_refl (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) :
    (Core.Iso.refl 𝒜.toCore).relabel f hf = Core.Iso.refl _ := by
  ext <;> simp

variable {𝒜} in
@[simp]
theorem Core.Iso.relabel_symm (Φ : 𝒜.toCore.Iso 𝒜'.toCore)
    (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) :
    (Φ.relabel f hf).symm = Φ.symm.relabel f (Φ.iUnion_footprint_eq_univ hf) := by
  ext <;> simp

variable {Γ'' : A → Type*} [∀ α, Group (Γ'' α)] [∀ α, Finite (Γ'' α)]
  {E'' : A → Type*} [∀ α, NormedAddCommGroup (E'' α)] [∀ α, NormedSpace ℝ (E'' α)]
  [∀ α, FiniteDimensional ℝ (E'' α)] {ρ'' : ∀ α, Representation ℝ (Γ'' α) (E'' α)}
  {T'' : Finset A → Type*} [∀ I, TopologicalSpace (T'' I)] [∀ I, T2Space (T'' I)]
  {act'' : ∀ I : Finset A, ((α : I) → Γ'' α) →* (T'' I ≃ₜ T'' I)} {d'' : ℤ}
  {𝒜'' : ImplicitAtlas Γ'' E'' ρ'' T'' act'' X d''} in
variable {𝒜} in
@[simp]
theorem Core.Iso.relabel_trans (Φ : 𝒜.toCore.Iso 𝒜'.toCore) (Ψ : 𝒜'.toCore.Iso 𝒜''.toCore)
    (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) :
    (Φ.trans Ψ).relabel f hf =
      (Φ.relabel f hf).trans (Ψ.relabel f (Φ.iUnion_footprint_eq_univ hf)) := by
  ext <;> simp

/-- **Relabelling along the identity** changes an atlas only up to isomorphism: the thickening
`X_(I.map id)` is identified with `X_I`. -/
noncomputable def relabelReflIso :
    (𝒜.relabel (.refl A) (by simpa only [map_refl] using 𝒜.iUnion_footprint)).toCore.Iso 𝒜.toCore
    where
  groupEquiv _ := MulEquiv.refl _
  obstructionEquiv _ := LinearEquiv.refl ℝ _
  obstructionEquiv_rep _ _ _ := rfl
  thickeningHomeomorph I := Homeomorph.cast T (map_refl (s := I))
  thickeningHomeomorph_act I g x := by
    refine cast_act _ _ _ (fun a _ ha' ↦ ?_) x
    exact MulEquiv.piFinsetMap_apply_mk Γ (.refl A) I g ⟨a, ha'⟩
  -- `∅.map (.refl A)` is `∅` by definition (`Finset.map_empty` holds by `rfl`), so `Φ_∅` is
  -- `Homeomorph.cast T rfl`, the identity; and the base homeomorphism of the relabelling is that
  -- of `𝒜`.
  baseHomeomorph_thickeningHomeomorph x := by
    rw [baseHomeomorph_relabel]
    exact congrArg (fun e : T ∅ ≃ₜ T ∅ ↦ 𝒜.baseHomeomorph (e x)) (Homeomorph.cast_refl T _)
  kuranishi_thickeningHomeomorph I α x := by
    rw [kuranishi_relabel, relabelKuranishi_apply]
    exact 𝒜.kuranishi_cast _ α _ _ x
  thickeningHomeomorph_mem_regLocus_iff I x := by
    rw [regLocus_relabel]
    exact 𝒜.cast_mem_regLocus_iff _ x
  footprintMap_thickeningHomeomorph I J h x hx := by
    rw [footprintMap_relabel]
    exact 𝒜.footprintMap_cast _ _ _ h ⟨x.val, _⟩ hx

omit [DecidableEq A'] in
@[simp]
theorem relabelReflIso_groupEquiv (α : A) : 𝒜.relabelReflIso.groupEquiv α = MulEquiv.refl _ :=
  (rfl)

omit [DecidableEq A'] in
@[simp]
theorem relabelReflIso_obstructionEquiv (α : A) :
    𝒜.relabelReflIso.obstructionEquiv α = LinearEquiv.refl ℝ _ :=
  (rfl)

omit [DecidableEq A'] in
@[simp]
theorem relabelReflIso_thickeningHomeomorph (I : Finset A) :
    𝒜.relabelReflIso.thickeningHomeomorph I = Homeomorph.cast T (map_refl (s := I)) :=
  (rfl)

variable {A'' : Type*} [DecidableEq A''] (g : A'' ↪ A')

/-- **Relabellings compose**: relabelling along `f` and then along `g` is relabelling along the
composite `g.trans f`, up to the identifications `X_((I.map g).map f) ≃ₜ X_(I.map (g.trans f))`
of the thickenings at equal finite sets of indices. -/
noncomputable def relabelRelabelIso (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)
    (hg : ⋃ I : Finset A'', (𝒜.relabel f hf).footprint (I.map g) = univ) :
    ((𝒜.relabel f hf).relabel g hg).toCore.Iso
      (𝒜.relabel (g.trans f) (by simpa only [footprint_relabel, map_map] using hg)).toCore where
  groupEquiv _ := MulEquiv.refl _
  obstructionEquiv _ := LinearEquiv.refl ℝ _
  obstructionEquiv_rep _ _ _ := rfl
  thickeningHomeomorph I := Homeomorph.cast T (map_map g f I)
  thickeningHomeomorph_act I k x := by
    refine cast_act _ _ _ (fun b hb hb' ↦ ?_) x
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hb'
    -- The coordinates at `f (g a) = (g.trans f) a` on both sides are `k ⟨a, ha⟩`.
    exact (MulEquiv.piFinsetMap_apply_mk Γ f (I.map g) _ ⟨g a, mem_map_of_mem g ha⟩).trans
      ((MulEquiv.piFinsetMap_apply_mk (fun α ↦ Γ (f α)) g I k ⟨a, ha⟩).trans
        (MulEquiv.piFinsetMap_apply_mk Γ (g.trans f) I k ⟨a, ha⟩).symm)
  -- `(∅.map g).map f` and `∅.map (g.trans f)` are both `∅` by definition (`Finset.map_empty`
  -- holds by `rfl`), so `Φ_∅` is `Homeomorph.cast T rfl`, the identity; and the base
  -- homeomorphisms of both relabellings are that of `𝒜`.
  baseHomeomorph_thickeningHomeomorph x := by
    rw [baseHomeomorph_relabel, baseHomeomorph_relabel, baseHomeomorph_relabel]
    exact congrArg (fun e : T ∅ ≃ₜ T ∅ ↦ 𝒜.baseHomeomorph (e x)) (Homeomorph.cast_refl T _)
  kuranishi_thickeningHomeomorph I α x := by
    rw [kuranishi_relabel, kuranishi_relabel, kuranishi_relabel, relabelKuranishi_apply,
      relabelKuranishi_apply, relabelKuranishi_apply]
    exact 𝒜.kuranishi_cast _ _ _ _ x
  thickeningHomeomorph_mem_regLocus_iff I x := by
    rw [regLocus_relabel, regLocus_relabel, regLocus_relabel]
    exact 𝒜.cast_mem_regLocus_iff _ x
  footprintMap_thickeningHomeomorph I J h x hx := by
    rw [footprintMap_relabel, footprintMap_relabel, footprintMap_relabel]
    exact 𝒜.footprintMap_cast _ _ _ _
      ⟨x.val, 𝒜.kuranishiZeroSet_relabel f hf (I.map g) (J.map g) ▸
        (𝒜.relabel f hf).kuranishiZeroSet_relabel g hg I J ▸ x.property⟩
      (𝒜.kuranishiZeroSet_relabel (g.trans f) _ I J ▸ hx)

@[simp]
theorem relabelRelabelIso_groupEquiv (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)
    (hg : ⋃ I : Finset A'', (𝒜.relabel f hf).footprint (I.map g) = univ) (α : A'') :
    (𝒜.relabelRelabelIso f g hf hg).groupEquiv α = MulEquiv.refl _ :=
  (rfl)

@[simp]
theorem relabelRelabelIso_obstructionEquiv (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)
    (hg : ⋃ I : Finset A'', (𝒜.relabel f hf).footprint (I.map g) = univ) (α : A'') :
    (𝒜.relabelRelabelIso f g hf hg).obstructionEquiv α = LinearEquiv.refl ℝ _ :=
  (rfl)

@[simp]
theorem relabelRelabelIso_thickeningHomeomorph
    (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)
    (hg : ⋃ I : Finset A'', (𝒜.relabel f hf).footprint (I.map g) = univ) (I : Finset A'') :
    (𝒜.relabelRelabelIso f g hf hg).thickeningHomeomorph I = Homeomorph.cast T (map_map g f I) :=
  (rfl)

end RelabelIso

section Restrict

variable [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {d : ℤ} (𝒜 : ImplicitAtlas Γ E ρ T act X d)

/-- The **subatlas** of an implicit atlas on a set `S` of indices, when the regular footprints
`V_I` with `I ⊆ S` cover `X`: the relabelling along the inclusion `S ↪ A`. -/
noncomputable def restrict (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) :
    ImplicitAtlas (fun α : S ↦ Γ α) (fun α : S ↦ E α) (fun α : S ↦ ρ α)
      (fun I ↦ T (I.map (.subtype (· ∈ S)))) (relabelAct (.subtype (· ∈ S)) act) X d :=
  𝒜.relabel (.subtype (· ∈ S)) <| eq_univ_of_forall fun y ↦ by
    classical
    obtain ⟨I, hIS, hy⟩ := mem_iUnion₂.1 (hS.ge (mem_univ y))
    exact mem_iUnion.2 ⟨I.subtype (· ∈ S), by rwa [subtype_map_of_mem fun α hα ↦ hIS hα]⟩

/-- The subatlas on `S` is the relabelling of `𝒜` along the inclusion `S ↪ A`. -/
theorem restrict_eq_relabel (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ)
    (hS' : ⋃ I : Finset S, 𝒜.footprint (I.map (.subtype (· ∈ S))) = univ) :
    𝒜.restrict S hS = 𝒜.relabel (.subtype (· ∈ S)) hS' :=
  (rfl)

/-- The footprints of the subatlas on `S` are those of `𝒜`. -/
@[simp]
theorem footprint_restrict (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) (I : Finset S) :
    (𝒜.restrict S hS).footprint I = 𝒜.footprint (I.map (.subtype (· ∈ S))) :=
  footprint_relabel ..

/-- The base identification of the subatlas on `S` is that of `𝒜`. -/
@[simp]
theorem baseHomeomorph_restrict (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) :
    (𝒜.restrict S hS).baseHomeomorph = 𝒜.baseHomeomorph :=
  (rfl)

/-- The Kuranishi maps of the subatlas on `S` are those of `𝒜` at the indices in `S`. -/
@[simp]
theorem kuranishi_restrict (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) :
    (𝒜.restrict S hS).kuranishi = relabelKuranishi (.subtype (· ∈ S)) 𝒜.kuranishi :=
  (rfl)

/-- The regular loci of the subatlas on `S` are those of `𝒜`. -/
@[simp]
theorem regLocus_restrict (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) (I : Finset S) :
    (𝒜.restrict S hS).regLocus I = 𝒜.regLocus (I.map (.subtype (· ∈ S))) :=
  (rfl)

/-- The zero sets of the subatlas on `S` are those of `𝒜`. -/
theorem kuranishiZeroSet_restrict (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) (I J : Finset S) :
    kuranishiZeroSet (T := fun J ↦ T (J.map (.subtype (· ∈ S)))) (E := fun α : S ↦ E α)
        (𝒜.restrict S hS).kuranishi I J =
      kuranishiZeroSet 𝒜.kuranishi (I.map (.subtype (· ∈ S))) (J.map (.subtype (· ∈ S))) :=
  kuranishiZeroSet_relabel ..

/-- The footprint maps of the subatlas on `S` are those of `𝒜`. -/
theorem footprintMap_restrict (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) {I J : Finset S}
    (h : I ⊆ J)
    (x : kuranishiZeroSet (T := fun J ↦ T (J.map (.subtype (· ∈ S)))) (E := fun α : S ↦ E α)
      (𝒜.restrict S hS).kuranishi I J) :
    (𝒜.restrict S hS).footprintMap h x =
      𝒜.footprintMap (map_subset_map.2 h) ⟨x.val, 𝒜.kuranishiZeroSet_restrict S hS I J ▸ x.property⟩
          :=
  (rfl)

/-- **Finite subatlases.** On a compact space, the regular footprints `V_I` with `I` contained
in some finite set `S` of indices cover, so that `𝒜.restrict S` is a finite subatlas. -/
theorem exists_finset_iUnion_footprint_eq_univ [CompactSpace X] :
    ∃ S : Finset A, ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover 𝒜.footprint 𝒜.isOpen_footprint
    𝒜.iUnion_footprint.ge
  refine ⟨t.sup id, eq_univ_of_forall fun y ↦ ?_⟩
  obtain ⟨I, hI, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  exact mem_iUnion₂.2 ⟨I, coe_subset.2 (le_sup (f := id) hI), hy⟩

end Restrict

end TauCeti.ImplicitAtlas
