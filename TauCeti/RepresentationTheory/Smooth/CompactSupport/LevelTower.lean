/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.OfMulAction.Coset.Translation
public import TauCeti.RepresentationTheory.Smooth.Category
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.ConvIndicator
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup

/-!
# Test functions as the colimit of the tower of levels

Let `G` be a topological group, in practice locally profinite, and `R` a commutative ring. The
compact open subgroups `K` of `G` are the levels of a tower of representations `R[G ⧸ K]`, with two
families of transition maps for `K' ≤ K`: the projections `R[G ⧸ K'] → R[G ⧸ K]`, `g K' ↦ g K`, and
the transfers `R[G ⧸ K] → R[G ⧸ K']`, `g K ↦ ∑_{k ∈ K ⧸ K'} g k K'`. This file computes the tower in
terms of the space `C_c^∞(G, R)` of test functions, the locally constant functions with compact
support, on which `G` acts by left translation (`TauCeti.compactlySupportedRep`) and by right
translation (`TauCeti.compactlySupportedRightRep`).

Sending the coset `g K` to its indicator function embeds `R[G ⧸ K]` into `C_c^∞(G, R)`
(`TauCeti.cosetIndicator`), and these embeddings are compatible with the transfers. We show:

* `C_c^∞(G, R)` is the colimit of the `R[G ⧸ K]` along the transfers, both in smooth
  representations and in all representations;
* each level is recovered from the colimit as `R[G ⧸ K] ≃ C_c^∞(G, R)^K`, the invariants of `K`
  under right translation; no index has to be invertible in `R`;
* right translation by `g` on `C_c^∞(G, R)` carries level `K` to level `g K g⁻¹` through
  `Representation.cosetTranslation`;
* the inverse limit of the `R[G ⧸ K]` along the projections is not a smooth representation, for
  `R` nonzero and `G` locally profinite, Hausdorff and not discrete.

Only the last statement uses that `G` is locally profinite. For the others, a nonzero test function
on a topological group has a compact open stabilizer under right translation
(`TauCeti.exists_cosetIndicator_eq_of_ne_zero`), and a group without compact open subgroups has no
nonzero test function.

## Main definitions

* `TauCeti.cosetIndicatorEquivInvariants R U hU`: the identification of `R[G ⧸ U]` with the test
  functions invariant under right translation by `U`.
* `TauCeti.cosetIndicatorDesc`: the intertwining map out of `C_c^∞(G, R)` given by a family of
  intertwining maps out of the `R[G ⧸ K]` compatible with the transfers.
* `TauCeti.cosetProjectionFunctor R G`, `TauCeti.cosetTransferFunctor R G`: the tower of levels as
  a functor to smooth representations, along the projections and along the transfers.
* `TauCeti.cosetIndicatorCocone R G`: the cocone on `TauCeti.cosetTransferFunctor R G` with point
  `C_c^∞(G, R)`.
* `TauCeti.isColimitCosetIndicatorCocone`, `TauCeti.isColimitMapCoconeCosetIndicatorCocone`: this
  cocone is a colimit in smooth representations, and in all representations.

## Main results

* `TauCeti.cosetIndicator_cosetTransfer`, `TauCeti.cosetIndicator_cosetProjection`: the transfers
  and the projections in terms of test functions.
* `TauCeti.compactlySupportedRightRep_cosetIndicator`: right translation moves the level.
* `TauCeti.isSmooth_iff_discreteTopology_of_isLimit_cosetProjectionFunctor`: the inverse limit
  along the projections is smooth only when `G` is discrete.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3,
  pp. 324–326, for the towers of moduli of local shtukas, whose cohomology for the trivial datum is
  the tower of this file.
* C. J. Bushnell, G. Henniart, *The local Langlands conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, Chapter 1, §4, for the test functions.
-/

public section
noncomputable section

open CategoryTheory Limits LocallyConstant MonoidAlgebra Opposite Representation
open scoped Pointwise

namespace TauCeti

section Levels

variable {R G : Type*} [CommSemiring R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U U' V : OpenSubgroup G} {hU : IsCompact (U : Set G)} {hU' : IsCompact (U' : Set G)}
  {hV : IsCompact (V : Set G)}

/-- **The coset indicators are compatible with the transfers**: for `U' ≤ U`, the indicator of
`g U` is the sum of the indicators of the cosets `g u U'`, `u ∈ U ⧸ U'`. -/
theorem cosetIndicator_cosetTransfer
    [Fintype ((U : Subgroup G) ⧸ (U' : Subgroup G).subgroupOf U)]
    (h : (U' : Subgroup G) ≤ U) (x : R[G ⧸ (U : Subgroup G)]) :
    cosetIndicator R U' hU' (cosetTransfer R (U' : Subgroup G) x) = cosetIndicator R U hU x :=
  compactlySupported.ext fun y ↦ by
    rw [cosetIndicator_apply, cosetIndicator_apply, coeff_cosetTransfer h]

/-- **The projections are sums of right translates**: for `U' ≤ U`, the projection
`R[G ⧸ U'] → R[G ⧸ U]` sends the element with test function `f` to the one with test function
`∑_{u ∈ U ⧸ U'} f(· u)`. No normality is assumed. -/
theorem cosetIndicator_cosetProjection
    [Fintype ((U : Subgroup G) ⧸ (U' : Subgroup G).subgroupOf U)]
    (h : (U' : Subgroup G) ≤ U) (x : R[G ⧸ (U' : Subgroup G)]) :
    cosetIndicator R U hU (cosetProjection R h x) =
      ∑ q : (U : Subgroup G) ⧸ (U' : Subgroup G).subgroupOf U,
        compactlySupportedRightRep R G R (q.out : G) (cosetIndicator R U' hU' x) :=
  compactlySupported.ext fun y ↦ by
    rw [cosetIndicator_apply, coeff_cosetProjection h]
    simp

/-- **Right translation of test functions moves the level**: for `V = g U g⁻¹`, right translation
by `g` carries the indicator of `x U` to the indicator of `x g⁻¹ V`. -/
theorem compactlySupportedRightRep_cosetIndicator {g : G}
    (h : ConjAct.toConjAct g • (U : Subgroup G) = V) (x : R[G ⧸ (U : Subgroup G)]) :
    compactlySupportedRightRep R G R g (cosetIndicator R U hU x) =
      cosetIndicator R V hV (cosetTranslation R g h.le x) :=
  compactlySupported.ext fun y ↦ by
    rw [compactlySupportedRightRep_apply_coe, cosetIndicator_apply, cosetIndicator_apply,
      coeff_cosetTranslation h]

end Levels

section Invariants

variable {R G : Type*} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U : OpenSubgroup G} {hU : IsCompact (U : Set G)}

variable (R U hU) in
/-- **A level is recovered from the test functions as invariants**: the coset indicators identify
`R[G ⧸ U]` with the test functions invariant under right translation by `U`. The representation
of `G` on `R[G ⧸ U]` corresponds to left translation, since `TauCeti.cosetIndicator` is an
intertwining map. -/
def cosetIndicatorEquivInvariants :
    R[G ⧸ (U : Subgroup G)] ≃ₗ[R]
      invariants ((compactlySupportedRightRep R G R).comp (U : Subgroup G).subtype) :=
  (LinearEquiv.ofInjective (cosetIndicator R U hU).toLinearMap cosetIndicator_injective).trans <|
    LinearEquiv.ofEq _ _ <| Submodule.ext fun f ↦ by
      rw [mem_range_cosetIndicator_iff, mem_invariants]
      simp

@[simp]
theorem coe_cosetIndicatorEquivInvariants (x : R[G ⧸ (U : Subgroup G)]) :
    (cosetIndicatorEquivInvariants R U hU x : compactlySupported R G R) =
      cosetIndicator R U hU x :=
  (rfl)

/-- The indicator map undoes the inverse of `TauCeti.cosetIndicatorEquivInvariants`. -/
@[simp]
theorem cosetIndicator_cosetIndicatorEquivInvariants_symm
    (f : invariants ((compactlySupportedRightRep R G R).comp (U : Subgroup G).subtype)) :
    cosetIndicator R U hU ((cosetIndicatorEquivInvariants R U hU).symm f) = f := by
  rw [← coe_cosetIndicatorEquivInvariants, LinearEquiv.apply_symm_apply]

end Invariants

section Desc

variable {R G V : Type*} [CommSemiring R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid V] [Module R V] {σ : Representation R G V}

/-- **A nonzero test function has a level**: it is a combination of indicators of cosets of a
compact open subgroup, namely of its stabilizer under right translation. No assumption on the
topological group `G` is needed. -/
theorem exists_cosetIndicator_eq_of_ne_zero {f : compactlySupported R G R} (hf : f ≠ 0) :
    ∃ (K : CompactOpenSubgroup G) (x : R[G ⧸ (K.toOpenSubgroup : Subgroup G)]),
      cosetIndicator R K.toOpenSubgroup K.isCompact x = f := by
  obtain ⟨y, hy⟩ : ∃ y, (f : LocallyConstant G R) y ≠ 0 := by
    by_contra! h
    exact hf (compactlySupported.ext h)
  let U : OpenSubgroup G := ⟨(compactlySupportedRightRep R G R).stabilizer f,
    (isSmooth_compactlySupportedRightRep (R := R) (G := G) (M := R)).isOpen_stabilizer f⟩
  -- The stabilizer `U` is closed, and `y U` lies in the compact support of `f`.
  have hU : IsCompact (U : Set G) := by
    refine ((Homeomorph.mulLeft y).isCompact_preimage.2
      (mem_compactlySupported.1 f.property)).of_isClosed_subset U.isClosed fun u hu ↦ ?_
    refine subset_tsupport _ ?_
    rwa [Function.mem_support, Homeomorph.coe_mulLeft, ← compactlySupportedRightRep_apply_coe,
      mem_stabilizer.1 hu]
  exact ⟨⟨U, hU⟩, mem_range_cosetIndicator_iff.2 fun u hu ↦ mem_stabilizer.1 hu⟩

/-- Every test function is a combination of indicators of cosets of a compact open subgroup, as soon
as `G` has a compact open subgroup, for instance if `G` is locally profinite. -/
theorem exists_cosetIndicator_eq [Nonempty (CompactOpenSubgroup G)]
    (f : compactlySupported R G R) :
    ∃ (K : CompactOpenSubgroup G) (x : R[G ⧸ (K.toOpenSubgroup : Subgroup G)]),
      cosetIndicator R K.toOpenSubgroup K.isCompact x = f := by
  by_cases hf : f = 0
  · exact ⟨Classical.arbitrary _, 0, by rw [map_zero, hf]⟩
  · exact exists_cosetIndicator_eq_of_ne_zero hf

/-- Two intertwining maps out of the test functions that agree on the indicators of the cosets of
every compact open subgroup are equal. -/
theorem compactlySupportedRep_intertwiningMap_ext
    {φ ψ : IntertwiningMap (compactlySupportedRep R G G R) σ}
    (h : ∀ K : CompactOpenSubgroup G,
      φ.comp (cosetIndicator R K.toOpenSubgroup K.isCompact) =
        ψ.comp (cosetIndicator R K.toOpenSubgroup K.isCompact)) : φ = ψ := by
  refine IntertwiningMap.ext <| LinearMap.ext fun f ↦ ?_
  by_cases hf : f = 0
  · rw [hf, map_zero, map_zero]
  · obtain ⟨K, x, rfl⟩ := exists_cosetIndicator_eq_of_ne_zero hf
    exact congr($(h K) x)

variable (ℓ : ∀ K : CompactOpenSubgroup G,
    IntertwiningMap (ofMulAction R G (G ⧸ (K.toOpenSubgroup : Subgroup G))) σ)
  (hℓ : ∀ {K K' : CompactOpenSubgroup G}
    [Fintype (K.toSubgroup ⧸ K'.toSubgroup.subgroupOf K.toSubgroup)], K' ≤ K →
      (ℓ K').comp (cosetTransfer R K'.toSubgroup) = ℓ K)

include hℓ in
/-- The value at a test function of a family of maps compatible with the transfers does not depend
on the level at which the test function is written. -/
private theorem apply_eq_apply_of_cosetIndicator_eq {K L : CompactOpenSubgroup G}
    {x : R[G ⧸ (K.toOpenSubgroup : Subgroup G)]} {y : R[G ⧸ (L.toOpenSubgroup : Subgroup G)]}
    (h : cosetIndicator R K.toOpenSubgroup K.isCompact x =
      cosetIndicator R L.toOpenSubgroup L.isCompact y) : ℓ K x = ℓ L y := by
  let _ := Fintype.ofFinite (K.toSubgroup ⧸ (K ⊓ L).toSubgroup.subgroupOf K.toSubgroup)
  let _ := Fintype.ofFinite (L.toSubgroup ⧸ (K ⊓ L).toSubgroup.subgroupOf L.toSubgroup)
  rw [← hℓ (inf_le_left : K ⊓ L ≤ K), ← hℓ (inf_le_right : K ⊓ L ≤ L),
    IntertwiningMap.comp_apply, IntertwiningMap.comp_apply]
  congr 1
  apply cosetIndicator_injective (hU := (K ⊓ L).isCompact)
  rwa [cosetIndicator_cosetTransfer (hU := K.isCompact) (inf_le_left : K ⊓ L ≤ K),
    cosetIndicator_cosetTransfer (hU := L.isCompact) (inf_le_right : K ⊓ L ≤ L)]

/-- The intertwining map of `TauCeti.cosetIndicatorDesc` when `G` has a compact open subgroup: its
value at `f` is computed at a chosen level at which `f` is written. -/
private def cosetIndicatorDescAux [Nonempty (CompactOpenSubgroup G)] :
    IntertwiningMap (compactlySupportedRep R G G R) σ :=
  letI K (f : compactlySupported R G R) := (exists_cosetIndicator_eq f).choose
  letI x (f : compactlySupported R G R) := (exists_cosetIndicator_eq f).choose_spec.choose
  have hx (f) : cosetIndicator R (K f).toOpenSubgroup (K f).isCompact (x f) = f :=
    (exists_cosetIndicator_eq f).choose_spec.choose_spec
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    { toFun f := ℓ (K f) (x f)
      map_add' f f' := by
        let _ := Fintype.ofFinite
          ((K f).toSubgroup ⧸ (K f ⊓ K f').toSubgroup.subgroupOf (K f).toSubgroup)
        let _ := Fintype.ofFinite
          ((K f').toSubgroup ⧸ (K f ⊓ K f').toSubgroup.subgroupOf (K f').toSubgroup)
        rw [← hℓ (inf_le_left : K f ⊓ K f' ≤ K f), ← hℓ (inf_le_right : K f ⊓ K f' ≤ K f'),
          IntertwiningMap.comp_apply, IntertwiningMap.comp_apply, ← map_add]
        refine apply_eq_apply_of_cosetIndicator_eq ℓ hℓ ?_
        rw [hx, map_add,
          cosetIndicator_cosetTransfer (hU := (K f).isCompact) (inf_le_left : K f ⊓ K f' ≤ K f),
          cosetIndicator_cosetTransfer (hU := (K f').isCompact) (inf_le_right : K f ⊓ K f' ≤ K f'),
          hx, hx]
      map_smul' r f := by
        rw [RingHom.id_apply, ← map_smul]
        exact apply_eq_apply_of_cosetIndicator_eq ℓ hℓ (by rw [hx, map_smul, hx]) }
    fun g f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, ← (ℓ (K f)).isIntertwining]
      exact apply_eq_apply_of_cosetIndicator_eq ℓ hℓ (by
        rw [hx, (cosetIndicator ..).isIntertwining, hx])

open Classical in
/-- **The universal property of the test functions**: a family of intertwining maps
`ℓ K : R[G ⧸ K] → V`, for `K` compact open, compatible with the transfers, extends to an
intertwining map `C_c^∞(G, R) → V` sending the indicator of `g K` to `ℓ K (g K)`. If `G` has no
compact open subgroup then its only test function is zero, and so is this map. -/
def cosetIndicatorDesc : IntertwiningMap (compactlySupportedRep R G G R) σ :=
  if _ : Nonempty (CompactOpenSubgroup G) then cosetIndicatorDescAux ℓ hℓ else 0

@[simp]
theorem cosetIndicatorDesc_cosetIndicator (K : CompactOpenSubgroup G)
    (x : R[G ⧸ (K.toOpenSubgroup : Subgroup G)]) :
    cosetIndicatorDesc ℓ hℓ (cosetIndicator R K.toOpenSubgroup K.isCompact x) = ℓ K x := by
  have : Nonempty (CompactOpenSubgroup G) := ⟨K⟩
  rw [cosetIndicatorDesc, dite_eq_left this]
  exact apply_eq_apply_of_cosetIndicator_eq ℓ hℓ
    (exists_cosetIndicator_eq (cosetIndicator R _ K.isCompact x)).choose_spec.choose_spec

theorem cosetIndicatorDesc_comp_cosetIndicator (K : CompactOpenSubgroup G) :
    (cosetIndicatorDesc ℓ hℓ).comp (cosetIndicator R K.toOpenSubgroup K.isCompact) = ℓ K :=
  IntertwiningMap.ext <| LinearMap.ext <| cosetIndicatorDesc_cosetIndicator ℓ hℓ K

end Desc

section Tower

universe u v

variable (R : Type u) (G : Type v) [CommRing R] [Group G] [TopologicalSpace G]

section Functors

variable [SeparatelyContinuousMul G]

/-- **The tower of levels under projection**: the functor `K ↦ R[G ⧸ K]` on the compact open
subgroups of `G`, ordered by inclusion, whose transition maps are the projections
`g K' ↦ g K`. -/
@[expose, simps obj]
def cosetProjectionFunctor : CompactOpenSubgroup G ⥤ SmoothRep.{max u v} R G where
  obj K := .of (ofMulAction R G (G ⧸ (K.toOpenSubgroup : Subgroup G)))
  map f := ObjectProperty.homMk (Rep.ofHom (cosetProjection R (leOfHom f)))
  map_id K := by
    ext : 2
    exact cosetProjection_refl
  map_comp f g := by
    ext : 2
    exact (cosetProjection_comp_cosetProjection (leOfHom f) (leOfHom g)).symm

@[simp]
theorem cosetProjectionFunctor_map_hom_hom {K' K : CompactOpenSubgroup G} (f : K' ⟶ K) :
    ((cosetProjectionFunctor R G).map f).hom.hom = cosetProjection R (leOfHom f) :=
  (rfl)

/-- **The tower of levels under transfer**: the functor `K ↦ R[G ⧸ K]` on the opposite of the
compact open subgroups of `G`, whose transition maps are the transfers
`g K ↦ ∑_{k ∈ K ⧸ K'} g k K'` for `K' ≤ K`. -/
@[expose, simps obj]
def cosetTransferFunctor : (CompactOpenSubgroup G)ᵒᵖ ⥤ SmoothRep.{max u v} R G where
  obj K := .of (ofMulAction R G (G ⧸ (K.unop.toOpenSubgroup : Subgroup G)))
  map {K K'} _ :=
    letI := Fintype.ofFinite (K.unop.toSubgroup ⧸ K'.unop.toSubgroup.subgroupOf K.unop.toSubgroup)
    ObjectProperty.homMk (Rep.ofHom (cosetTransfer R K'.unop.toSubgroup))
  map_id K := by
    let _ := Fintype.ofFinite (K.unop.toSubgroup ⧸ K.unop.toSubgroup.subgroupOf K.unop.toSubgroup)
    ext : 2
    exact cosetTransfer_refl
  map_comp {K K' K''} f g := by
    let _ := Fintype.ofFinite (K.unop.toSubgroup ⧸ K'.unop.toSubgroup.subgroupOf K.unop.toSubgroup)
    let _ := Fintype.ofFinite (K.unop.toSubgroup ⧸ K''.unop.toSubgroup.subgroupOf K.unop.toSubgroup)
    let _ :=
      Fintype.ofFinite (K'.unop.toSubgroup ⧸ K''.unop.toSubgroup.subgroupOf K'.unop.toSubgroup)
    ext : 2
    exact (cosetTransfer_comp_cosetTransfer (leOfHom g.unop) (leOfHom f.unop)).symm

/-- The transition maps of `TauCeti.cosetTransferFunctor` are the transfers, for any enumeration of
the finite set of cosets. -/
@[simp]
theorem cosetTransferFunctor_map_hom_hom {K K' : (CompactOpenSubgroup G)ᵒᵖ} (f : K ⟶ K')
    [inst : Fintype (K.unop.toSubgroup ⧸ K'.unop.toSubgroup.subgroupOf K.unop.toSubgroup)] :
    ((cosetTransferFunctor R G).map f).hom.hom = cosetTransfer R K'.unop.toSubgroup := by
  obtain rfl : inst = Fintype.ofFinite _ := Subsingleton.elim _ _
  rfl

variable {R G}

/-- The leg at `K` of a cocone on the tower of levels, as an intertwining map out of
`R[G ⧸ K]`. -/
private def levelLeg (s : Cocone (cosetTransferFunctor R G ⋙ SmoothRep.ι R G))
    (K : CompactOpenSubgroup G) :
    IntertwiningMap (ofMulAction R G (G ⧸ (K.toOpenSubgroup : Subgroup G))) s.pt.ρ :=
  (s.ι.app (op K)).hom

/-- The legs of a cocone on the tower of levels are compatible with the transfers. -/
private theorem levelLeg_comp_cosetTransfer
    (s : Cocone (cosetTransferFunctor R G ⋙ SmoothRep.ι R G)) {K K' : CompactOpenSubgroup G}
    [Fintype (K.toSubgroup ⧸ K'.toSubgroup.subgroupOf K.toSubgroup)] (h : K' ≤ K) :
    (levelLeg s K').comp (cosetTransfer R K'.toSubgroup) = levelLeg s K := by
  rw [← cosetTransferFunctor_map_hom_hom R G (homOfLE h).op]
  exact congr($(s.w (homOfLE h).op).hom)

end Functors

section Colimit

variable [IsTopologicalGroup G]

/-- **The test functions under the tower of levels**: the cocone on
`TauCeti.cosetTransferFunctor` with point `C_c^∞(G, R)`, on which `G` acts by left translation,
whose leg at `K` sends `g K` to its indicator. -/
@[expose, simps pt]
def cosetIndicatorCocone : Cocone (cosetTransferFunctor R G) where
  pt := .of (compactlySupportedRep R G G R)
  ι.app K := ObjectProperty.homMk (Rep.ofHom (cosetIndicator R K.unop.toOpenSubgroup
    K.unop.isCompact))
  ι.naturality {K K'} f := by
    let _ := Fintype.ofFinite (K.unop.toSubgroup ⧸ K'.unop.toSubgroup.subgroupOf K.unop.toSubgroup)
    ext : 2
    exact IntertwiningMap.ext <| LinearMap.ext fun x ↦
      cosetIndicator_cosetTransfer (leOfHom f.unop) x

@[simp]
theorem cosetIndicatorCocone_ι_app_hom_hom (K : (CompactOpenSubgroup G)ᵒᵖ) :
    ((cosetIndicatorCocone R G).ι.app K).hom.hom =
      cosetIndicator R K.unop.toOpenSubgroup K.unop.isCompact :=
  (rfl)

/-- **The test functions are the colimit of the tower of levels in all representations**:
`C_c^∞(G, R)` is the colimit in `Rep R G` of the representations `R[G ⧸ K]` along the transfers. -/
def isColimitMapCoconeCosetIndicatorCocone :
    IsColimit ((SmoothRep.ι R G).mapCocone (cosetIndicatorCocone R G)) where
  desc s := Rep.ofHom <| cosetIndicatorDesc (levelLeg s) (levelLeg_comp_cosetTransfer s)
  fac s K := by
    ext : 1
    exact cosetIndicatorDesc_comp_cosetIndicator _ (levelLeg_comp_cosetTransfer s) K.unop
  uniq s m hm := by
    ext : 1
    refine compactlySupportedRep_intertwiningMap_ext fun K ↦ congr($(hm (op K)).hom).trans ?_
    exact (cosetIndicatorDesc_comp_cosetIndicator _ (levelLeg_comp_cosetTransfer s) K).symm

/-- **The test functions are the colimit of the tower of levels**: `C_c^∞(G, R)` is the colimit in
the category of smooth representations of the `R[G ⧸ K]` along the transfers. -/
def isColimitCosetIndicatorCocone : IsColimit (cosetIndicatorCocone R G) :=
  isColimitOfReflects (SmoothRep.ι R G) (isColimitMapCoconeCosetIndicatorCocone R G)

end Colimit

section Limit

variable {R G}

/-- **The inverse limit of the tower of levels along the projections is not smooth**, unless `G` is
discrete: for a locally profinite group `G` whose points are closed and a nontrivial ring `R`, the
limit in all representations is smooth exactly when `G` is discrete. The reason is that the vector
of the limit with component the coset `K` at every level `K`, the Dirac measure at `1`, has trivial
stabilizer. -/
theorem isSmooth_iff_discreteTopology_of_isLimit_cosetProjectionFunctor [Nontrivial R]
    [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] [T1Space G]
    {c : Cone (cosetProjectionFunctor R G ⋙ SmoothRep.ι R G)} (hc : IsLimit c) :
    IsSmooth c.pt.ρ ↔ DiscreteTopology G := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  -- The projections `R[G ⧸ ⊥] → R[G ⧸ K]` form a cone; `v` is the image of the basis vector at `1`.
  let d : Cone (cosetProjectionFunctor R G ⋙ SmoothRep.ι R G) :=
    { pt := .of (ofMulAction R G (G ⧸ (⊥ : Subgroup G)))
      π.app K := Rep.ofHom (cosetProjection R bot_le)
      π.naturality K K' f := by
        ext : 1
        exact (cosetProjection_comp_cosetProjection bot_le (leOfHom f)).symm }
  let v : c.pt.V := (hc.lift d).hom (single ((1 : G) : G ⧸ (⊥ : Subgroup G)) 1)
  have hv (K : CompactOpenSubgroup G) :
      (c.π.app K).hom v = single ((1 : G) : G ⧸ (K.toOpenSubgroup : Subgroup G)) (1 : R) :=
    congr($(hc.fac d K).hom (single ((1 : G) : G ⧸ (⊥ : Subgroup G)) 1)).trans
      (cosetProjection_single bot_le 1 1)
  have hstab {g : G} (hg : g ∈ c.pt.ρ.stabilizer v) (K : CompactOpenSubgroup G) : g ∈ K := by
    have hK : g ∈ (ofMulAction R G (G ⧸ (K.toOpenSubgroup : Subgroup G))).stabilizer
        (single ((1 : G) : G ⧸ (K.toOpenSubgroup : Subgroup G)) (1 : R)) :=
      hv K ▸ (c.π.app K).hom.stabilizer_le v hg
    simpa using hK
  have hbot : (c.pt.ρ.stabilizer v : Set G) = {1} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨one_mem _, fun g hg ↦ by_contra fun hne ↦ ?_⟩
    obtain ⟨K, -, hK⟩ := CompactOpenSubgroup.nhds_one_hasBasis.mem_iff.1
      (isOpen_compl_singleton.mem_nhds (Ne.symm hne : (1 : G) ∈ ({g} : Set G)ᶜ))
    exact hK (hstab hg K) rfl
  exact discreteTopology_of_isOpen_singleton_one (hbot ▸ h.isOpen_stabilizer v)

end Limit

end Tower

end TauCeti
