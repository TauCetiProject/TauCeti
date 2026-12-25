/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Structure groups of fibre bundles

Let `G` be a subgroup of the group `F ≃ₜ F` of self-homeomorphisms of the model fibre `F`. Two
trivializations `e` and `e'` of a map `proj : Z → B` are `G`-compatible
(`Bundle.Trivialization.IsCompatible e G e'`) when, over every point `b` of the overlap of their
base sets, the coordinate change `e.coordChangeHomeomorph e'` from `e` to `e'` lies in `G`. A
`G`-atlas of `proj` (`TauCeti.IsStructureGroupAtlas G A`) is a set `A` of pairwise `G`-compatible
trivializations whose base sets cover `B`; it makes `proj` a fibre bundle with structure group
`G`. No topology on `G` is involved: the coordinate changes of any two trivializations are already
jointly continuous in the base point and the fibre coordinate
(`Bundle.Trivialization.continuousOn_coordChange`). Taking for `G` the orientation-preserving
homeomorphisms of a surface, or those preserving a boundary parametrization, gives oriented and
boundary-parametrized surface bundles; for `G = ⊤` every locally trivial map is a `G`-bundle
(`TauCeti.IsStructureGroupAtlas.top`).

A trivialization that is `G`-compatible with every member of a `G`-atlas is a `G`-trivialization:
over its base set it identifies the fibres with `F` up to elements of `G`. Changing the fibre
coordinate of such a trivialization by an element of `G`
(`Bundle.Trivialization.IsCompatible.transFiberHomeomorph`), and gluing two of them at a point of
a linearly ordered base (`Bundle.Trivialization.IsCompatible.piecewiseLe`), give
`G`-trivializations again. These are the steps by which `G`-bundles over the unit interval are
trivialized
(`TauCeti.IsStructureGroupAtlas.exists_trivialization_baseSet_eq_univ_unitInterval`).

## Main definitions

* `Bundle.Trivialization.IsCompatible e G e'`: the coordinate changes from `e` to `e'` lie in `G`.
* `TauCeti.IsStructureGroupAtlas G A`: `A` is a set of pairwise `G`-compatible trivializations
  covering the base.

## References

* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, §§2–3
  (coordinate bundles with group `G`).
-/

public section

open Set

namespace Bundle.Trivialization

variable {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
  {proj : Z → B} {G H : Subgroup (F ≃ₜ F)} {e e' e'' : Trivialization F proj}

/-- Two trivializations `e` and `e'` are `G`-compatible, for a subgroup `G` of the
self-homeomorphisms of the model fibre, if the coordinate change from `e` to `e'` over every point
of the overlap of their base sets lies in `G`. -/
def IsCompatible (e : Trivialization F proj) (G : Subgroup (F ≃ₜ F))
    (e' : Trivialization F proj) : Prop :=
  ∀ ⦃b : B⦄ (h : b ∈ e.baseSet) (h' : b ∈ e'.baseSet), e.coordChangeHomeomorph e' h h' ∈ G

/-- Unfolding `G`-compatibility: the coordinate change over every point of the overlap lies in
`G`. -/
theorem isCompatible_iff : e.IsCompatible G e' ↔
    ∀ ⦃b : B⦄ (h : b ∈ e.baseSet) (h' : b ∈ e'.baseSet), e.coordChangeHomeomorph e' h h' ∈ G :=
  Iff.rfl

/-- The coordinate change between two `G`-compatible trivializations lies in `G`. -/
theorem IsCompatible.coordChangeHomeomorph_mem (he : e.IsCompatible G e') {b : B}
    (h : b ∈ e.baseSet) (h' : b ∈ e'.baseSet) : e.coordChangeHomeomorph e' h h' ∈ G :=
  he h h'

/-- Every trivialization is `G`-compatible with itself: its coordinate changes with itself are
identities. -/
@[simp]
theorem isCompatible_refl (e : Trivialization F proj) (G : Subgroup (F ≃ₜ F)) :
    e.IsCompatible G e := fun _ h _ ↦ by
  convert G.one_mem
  ext v
  simpa using e.coordChange_same_apply h v

/-- `G`-compatibility is symmetric, since the coordinate changes from `e'` to `e` are the inverses
of those from `e` to `e'`. -/
theorem IsCompatible.symm (he : e.IsCompatible G e') : e'.IsCompatible G e := fun _ h' h ↦ by
  convert G.inv_mem (he h h') using 1
  ext v
  simp

/-- `G`-compatibility does not depend on the order of the two trivializations. -/
theorem isCompatible_comm : e.IsCompatible G e' ↔ e'.IsCompatible G e :=
  ⟨.symm, .symm⟩

/-- `G`-compatibility for a subgroup `G` implies `H`-compatibility for every larger `H`. -/
theorem IsCompatible.mono (he : e.IsCompatible G e') (hGH : G ≤ H) : e.IsCompatible H e' :=
  fun _ h h' ↦ hGH (he h h')

/-- Any two trivializations are compatible for the group of all homeomorphisms of the fibre. -/
@[simp]
theorem isCompatible_top (e e' : Trivialization F proj) : e.IsCompatible ⊤ e' :=
  fun _ _ _ ↦ Subgroup.mem_top _

/-- Changing the fibre coordinate of a trivialization `G`-compatible with `e'` by an element of
`G` gives a trivialization `G`-compatible with `e'`. -/
theorem IsCompatible.transFiberHomeomorph (he : e.IsCompatible G e') {g : F ≃ₜ F} (hg : g ∈ G) :
    (e.transFiberHomeomorph g).IsCompatible G e' := fun _ h h' ↦ by
  convert G.mul_mem (he h h') (G.inv_mem hg) using 1
  ext v
  simp [coordChangeHomeomorph_coe e e' h h']

/-- Gluing two trivializations at a point `a` of a linearly ordered base preserves
`G`-compatibility: if `e` and `e'` are `G`-compatible with `e''` and the coordinate change from
`e'` to `e` over `a` lies in `G`, then `e.piecewiseLe e' a He He'` is `G`-compatible with `e''`. -/
theorem IsCompatible.piecewiseLe [LinearOrder B] [OrderTopology B] {a : B} (He : a ∈ e.baseSet)
    (He' : a ∈ e'.baseSet) (h : e.IsCompatible G e'') (h' : e'.IsCompatible G e'')
    (hg : e'.coordChangeHomeomorph e He' He ∈ G) :
    (e.piecewiseLe e' a He He').IsCompatible G e'' := by
  intro b hb hb''
  have hb₀ : b ∈ (Iic a).ite e.baseSet e'.baseSet := by rwa [← piecewiseLe_baseSet e e' He He']
  rcases le_or_gt b a with hba | hab
  · have hbe : b ∈ e.baseSet := by
      rcases hb₀ with ⟨hb₀, -⟩ | ⟨-, hb₀⟩
      exacts [hb₀, (hb₀ hba).elim]
    convert h hbe hb'' using 1
    ext v
    simpa using congrFun (coordChange_eq_of_eqOn (e.piecewiseLe e' a He He') e e'' hb hbe
      fun z hz ↦ piecewiseLe_apply_of_le e e' He He' (le_of_eq_of_le hz hba)) v
  · have hbe' : b ∈ e'.baseSet := by
      rcases hb₀ with ⟨-, hb₀⟩ | ⟨hb₀, -⟩
      exacts [(not_le.2 hab hb₀).elim, hb₀]
    have hbt : b ∈ (e'.transFiberHomeomorph (e'.coordChangeHomeomorph e He' He)).baseSet := by
      rwa [transFiberHomeomorph_baseSet]
    convert (h'.transFiberHomeomorph hg) hbt hb'' using 1
    ext v
    rw [coordChangeHomeomorph_coe, coordChangeHomeomorph_coe]
    exact congrFun (coordChange_eq_of_eqOn (e.piecewiseLe e' a He He')
      (e'.transFiberHomeomorph (e'.coordChangeHomeomorph e He' He)) e'' hb hbt
      fun z hz ↦ by simp [piecewiseLe_apply_of_lt e e' He He' (hab.trans_eq hz.symm)]) v

end Bundle.Trivialization

namespace TauCeti

open Bundle

variable {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
  {proj : Z → B} {G H : Subgroup (F ≃ₜ F)} {A : Set (Trivialization F proj)}

/-- A `G`-atlas of a map `proj : Z → B`, for a subgroup `G` of the self-homeomorphisms of the
model fibre `F`: a set `A` of trivializations of `proj` whose base sets cover `B` and any two of
which are `G`-compatible. -/
structure IsStructureGroupAtlas (G : Subgroup (F ≃ₜ F)) (A : Set (Trivialization F proj)) :
    Prop where
  /-- Every point of the base lies in the base set of a member of the atlas. -/
  exists_mem_baseSet : ∀ b, ∃ e ∈ A, b ∈ e.baseSet
  /-- Any two members of the atlas are `G`-compatible. -/
  isCompatible : ∀ e ∈ A, ∀ e' ∈ A, e.IsCompatible G e'

/-- Every set of trivializations covering the base is an atlas for the group of all
homeomorphisms of the fibre. -/
theorem IsStructureGroupAtlas.top (hA : ∀ b, ∃ e ∈ A, b ∈ e.baseSet) :
    IsStructureGroupAtlas ⊤ A :=
  ⟨hA, fun e _ e' _ ↦ e.isCompatible_top e'⟩

/-- A trivialization `G`-compatible with every member of a `G`-atlas can be added to the atlas. -/
theorem IsStructureGroupAtlas.insert (hA : IsStructureGroupAtlas G A) {T : Trivialization F proj}
    (hT : ∀ e ∈ A, T.IsCompatible G e) : IsStructureGroupAtlas G (insert T A) := by
  refine ⟨fun b ↦ ?_, ?_⟩
  · obtain ⟨e, he, hb⟩ := hA.exists_mem_baseSet b
    exact ⟨e, mem_insert_of_mem T he, hb⟩
  · rintro e (rfl | he) e' (rfl | he')
    exacts [Trivialization.isCompatible_refl _ G, hT e' he', (hT e he).symm,
      hA.isCompatible e he e' he']

/-- A `G`-atlas is an `H`-atlas for every larger subgroup `H`. -/
theorem IsStructureGroupAtlas.mono (hA : IsStructureGroupAtlas G A) (hGH : G ≤ H) :
    IsStructureGroupAtlas H A :=
  ⟨hA.exists_mem_baseSet, fun e he e' he' ↦ (hA.isCompatible e he e' he').mono hGH⟩

end TauCeti
