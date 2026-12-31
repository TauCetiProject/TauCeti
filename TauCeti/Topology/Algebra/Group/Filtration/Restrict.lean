/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.Algebra.Group.Filtration.Herbrand
public import TauCeti.Topology.Algebra.Group.Filtration.Quotient
public import TauCeti.Topology.Algebra.Group.Quotient.Compact
public import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Restriction of a filtration to a subgroup

Let `F` be a filtration of a group `G` and `H` a subgroup such that every `G(t)·H` has finite
index, for instance an open subgroup of a compact group. The Herbrand function `ψ_H` is then an
order automorphism of `ℝ` with inverse `φ_H`, and the **restricted filtration** of `H` has step

`H(w) = G(φ_H(w)) ∩ H`,

so that `H(ψ_H(u)) = G(u) ∩ H` for every `u`. This is the shape of the upper numbering on a
subgroup: for the absolute Galois group `G_K` of a local field with its upper filtration and
`H = G_L` for a finite separable extension `L/K`, one has `G_K(u) ∩ G_L = G_L(ψ_{L/K}(u))`, by
the compatibility of the lower numbering with subgroups and the transitivity of the Herbrand
functions [Serre, *Local Fields*, IV §§1, 3].

Restriction is compatible with the rest of the structure:

* On `(-∞, 0]` the reindexing is trivial, `H(w) = G(w) ∩ H`, and the same holds for every `w`
  when the index `[G : G(t)·H]` does not depend on `t ≥ 0` (the unramified pattern), in
  particular for `H = G`.
* An isomorphism `e : G ≃ₜ* G'` carrying `G(u)` onto `G'(u)` for `u` in a set `S ⊇ [0, ∞)` and
  `H` onto `H'` has `ψ_{H'} = ψ_H`, and its restriction `H ≃ₜ* H'` carries `H(w)` onto `H'(w)` for
  every `w ∈ ψ_H(S)`; since `ψ_H` fixes `0`, `ψ_H(S)` contains `[0, ∞)`. This is how a filtered
  isomorphism of absolute Galois groups restricts to the absolute Galois groups of corresponding
  finite extensions.
* For `G` compact, a closed normal subgroup `N ≤ H` and `H` compact, the index
  `[G ⧸ N : (G ⧸ N)(t)·(H ⧸ N)]` is `[G : G(t)·H]`, so the Herbrand functions of `H` and of its
  image `H ⧸ N` agree, and restricting the quotient filtration of `G ⧸ N` to `H ⧸ N` is the same as
  taking the quotient by `N` of the restricted filtration of `H`. With the previous item, these
  are the ingredients for passing filtered isomorphisms of the solvable quotients `G^{m+n}` to the
  solvable quotients of open subgroups containing `G^[m]`.

## Main definitions

* `TauCeti.GroupFiltration.restrict`: the restricted filtration `H(w) = G(φ_H(w)) ∩ H`.

## Main results

* `TauCeti.GroupFiltration.restrict_herbrandPsi`: `H(ψ_H(u)) = G(u) ∩ H`.
* `TauCeti.GroupFiltration.restrict_of_nonpos`, `TauCeti.GroupFiltration.restrict_eq_subgroupOf`,
  `TauCeti.GroupFiltration.restrict_top`: `H(w) = G(w) ∩ H` for `w ≤ 0`, for every `w` when the
  index `[G : G(t)·H]` is constant, and for `H = G`.
* `TauCeti.GroupFiltration.isFiltered_restrict_top`: `F.restrict ⊤` is `F`, read through the
  identification `⊤ ≃ₜ* G`.
* `TauCeti.IsFiltered.restrict`: an isomorphism filtered on `S ⊇ [0, ∞)` and carrying `H` onto
  `H'` restricts to an isomorphism `H ≃ₜ* H'` filtered on `ψ_H(S)`, and in particular on
  `[0, ∞)` (`TauCeti.IsFiltered.restrict_Ici_zero`).
* `TauCeti.GroupFiltration.index_quotient_sup_map`,
  `TauCeti.GroupFiltration.herbrandPsi_quotient_map`: for `N ≤ H`, the indices and the Herbrand
  function of `H` are those of its image in `G ⧸ N`.
* `TauCeti.GroupFiltration.isFiltered_quotient_restrict`,
  `TauCeti.GroupFiltration.isFiltered_quotientSubgroupOfEquivMapOfCompactSpace`: restriction
  commutes with quotients, through `H ⧸ (N ∩ H) ≃ₜ* H.map (mk' N)`.

## References

* J.-P. Serre, *Local Fields*, GTM 67, Chapter IV, §§1, 3.
* S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local fields*,
  J. London Math. Soc. (2) **112** (2025), e70402, §2.
-/

public section

open Set QuotientGroup

namespace TauCeti

variable {G G' : Type*} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

namespace GroupFiltration

variable (F : GroupFiltration G) (H : Subgroup G) [∀ t, (F t ⊔ H).FiniteIndex]

/-- The **restriction** of a filtration `F` of `G` to a subgroup `H` such that every `G(t)·H` has
finite index: the filtration of `H` with step `H(w) = G(φ_H(w)) ∩ H`, where `φ_H` is the inverse of
the Herbrand function `ψ_H`. Thus `H(ψ_H(u)) = G(u) ∩ H` (`restrict_herbrandPsi`). -/
noncomputable def restrict : GroupFiltration H where
  toFun w := (F ((F.herbrandPsiOrderIso H).symm w)).subgroupOf H
  antitone' _ _ h _ hx := F.antitone ((F.herbrandPsiOrderIso H).symm.monotone h) hx
  isClosed' w := haveI := F.isClosed ((F.herbrandPsiOrderIso H).symm w); inferInstance
  normal' _ := inferInstance

variable {F H}

/-- The step of the restricted filtration at `w` is `G(φ_H(w)) ∩ H`, read in `H`. -/
theorem restrict_apply (w : ℝ) :
    F.restrict H w = (F ((F.herbrandPsiOrderIso H).symm w)).subgroupOf H :=
  (rfl)

/-- An element of `H` lies in the step of the restricted filtration at `w` exactly when it lies in
`G(φ_H(w))`. -/
@[simp]
theorem mem_restrict {w : ℝ} {x : H} :
    x ∈ F.restrict H w ↔ (x : G) ∈ F ((F.herbrandPsiOrderIso H).symm w) :=
  Iff.rfl

/-- The step of the restricted filtration at `w`, read in `G`, is `G(φ_H(w)) ∩ H`. -/
theorem map_subtype_restrict (w : ℝ) :
    (F.restrict H w).map H.subtype = F ((F.herbrandPsiOrderIso H).symm w) ⊓ H :=
  Subgroup.subgroupOf_map_subtype _ _

/-- **The restricted filtration at `ψ_H(u)` is `G(u) ∩ H`.** -/
@[simp]
theorem restrict_herbrandPsi (u : ℝ) : F.restrict H (F.herbrandPsi H u) = (F u).subgroupOf H := by
  rw [restrict_apply, herbrandPsiOrderIso_symm_herbrandPsi]

/-- On `(-∞, 0]` restriction does not reindex: `H(w) = G(w) ∩ H` for `w ≤ 0`. -/
theorem restrict_of_nonpos {w : ℝ} (hw : w ≤ 0) : F.restrict H w = (F w).subgroupOf H := by
  rw [restrict_apply, herbrandPsiOrderIso_symm_apply_of_nonpos hw]

/-- **Restriction in the unramified pattern**: if the index `[G : G(t)·H]` is the same for every
`t ≥ 0`, then `φ_H` is the identity and `H(w) = G(w) ∩ H` for every `w`. -/
theorem restrict_eq_subgroupOf (h : ∀ t, 0 ≤ t → (F t ⊔ H).index = (F 0 ⊔ H).index) (w : ℝ) :
    F.restrict H w = (F w).subgroupOf H := by
  rw [restrict_apply, herbrandPsiOrderIso_eq_refl h, OrderIso.symm_refl, OrderIso.refl_apply]

variable (F) in
/-- The restriction of a filtration to the whole group is the filtration itself, read on `⊤`. -/
@[simp]
theorem restrict_top (w : ℝ) : F.restrict ⊤ w = (F w).subgroupOf ⊤ := by
  rw [restrict_apply, herbrandPsiOrderIso_top, OrderIso.symm_refl, OrderIso.refl_apply]

/-- The restriction of a filtration to the whole group is the filtration itself: the
identification `⊤ ≃ₜ* G` is filtered on every set of indices. -/
@[simp]
theorem isFiltered_restrict_top {S : Set ℝ} :
    IsFiltered (F.restrict ⊤) F S Subgroup.topContinuousMulEquiv :=
  isFiltered_iff.mpr fun u _ x ↦ by
    rw [restrict_top, Subgroup.mem_subgroupOf, Subgroup.topContinuousMulEquiv_apply]

end GroupFiltration

open GroupFiltration

variable {F : GroupFiltration G} {F' : GroupFiltration G'} {S : Set ℝ} {e : G ≃ₜ* G'}
  {H : Subgroup G} {H' : Subgroup G'} [∀ t, (F t ⊔ H).FiniteIndex] [∀ t, (F' t ⊔ H').FiniteIndex]

/-- **A filtered isomorphism restricts to a filtered isomorphism of subgroups.** If `e : G ≃ₜ* G'`
carries `G(u)` onto `G'(u)` for every `u` in a set `S` containing `[0, ∞)`, and `H` onto `H'`, then
its restriction `H ≃ₜ* H'` carries `H(w)` onto `H'(w)` for every `w ∈ ψ_H(S)`. -/
theorem IsFiltered.restrict (he : IsFiltered F F' S e) (hS : Ici 0 ⊆ S)
    (hH : H.map e.toMulEquiv.toMonoidHom = H') :
    IsFiltered (F.restrict H) (F'.restrict H') (F.herbrandPsi H '' S) (e.ofSubgroups H H' hH) := by
  rw [isFiltered_iff]
  rintro _ ⟨u, hu, rfl⟩ x
  rw [mem_restrict, mem_restrict, ContinuousMulEquiv.coe_ofSubgroups_apply,
    (he.mono hS).herbrandPsiOrderIso_eq hH, herbrandPsiOrderIso_symm_herbrandPsi]
  exact isFiltered_iff.mp he u hu x

/-- **A filtered isomorphism restricts to an isomorphism of subgroups filtered on `[0, ∞)`**: if
`e : G ≃ₜ* G'` carries `G(u)` onto `G'(u)` for every `u` in a set `S` containing `[0, ∞)`, and `H`
onto `H'`, then its restriction `H ≃ₜ* H'` carries `H(w)` onto `H'(w)` for every `w ≥ 0`. -/
theorem IsFiltered.restrict_Ici_zero (he : IsFiltered F F' S e) (hS : Ici 0 ⊆ S)
    (hH : H.map e.toMulEquiv.toMonoidHom = H') :
    IsFiltered (F.restrict H) (F'.restrict H') (Ici 0) (e.ofSubgroups H H' hH) :=
  (he.restrict hS hH).mono (image_herbrandPsi_Ici_zero F H ▸ image_mono hS)

namespace GroupFiltration

section Quotient

variable [IsTopologicalGroup G] [CompactSpace G] (F : GroupFiltration G) {N : Subgroup G} [N.Normal]
  [IsClosed (N : Set G)] {H : Subgroup G}

/-- For `N ≤ H`, the index of `(G ⧸ N)(t)·(H ⧸ N)` in `G ⧸ N` is the index of `G(t)·H` in `G`. -/
theorem index_quotient_sup_map (hNH : N ≤ H) (t : ℝ) :
    (F.quotient N t ⊔ H.map (mk' N)).index = (F t ⊔ H).index := by
  rw [quotient_apply, ← Subgroup.map_sup,
    Subgroup.index_map_eq _ (mk'_surjective N) (by rw [ker_mk']; exact hNH.trans le_sup_right)]

/-- For `N ≤ H`, the Herbrand function of the image of `H` in `G ⧸ N`, for the quotient
filtration, is the Herbrand function of `H`. -/
theorem herbrandPsi_quotient_map (hNH : N ≤ H) :
    (F.quotient N).herbrandPsi (H.map (mk' N)) = F.herbrandPsi H :=
  herbrandPsi_congr fun t _ ↦ index_quotient_sup_map F hNH t

variable [∀ t, (F t ⊔ H).FiniteIndex]

/-- If every `G(t)·H` has finite index, so does every `(G ⧸ N)(t)·(H ⧸ N)`, its image in
`G ⧸ N`. -/
instance finiteIndex_quotient_sup_map (t : ℝ) : (F.quotient N t ⊔ H.map (mk' N)).FiniteIndex := by
  rw [quotient_apply, ← Subgroup.map_sup]
  exact Subgroup.FiniteIndex.map_of_surjective _ (mk'_surjective N)

/-- For `N ≤ H`, the Herbrand order isomorphism of the image of `H` in `G ⧸ N`, for the quotient
filtration, is that of `H`; in particular `φ_{H ⧸ N} = φ_H`. -/
theorem herbrandPsiOrderIso_quotient_map (hNH : N ≤ H) :
    (F.quotient N).herbrandPsiOrderIso (H.map (mk' N)) = F.herbrandPsiOrderIso H :=
  OrderIso.ext <| by
    rw [coe_herbrandPsiOrderIso, coe_herbrandPsiOrderIso, herbrandPsi_quotient_map F hNH]

variable [CompactSpace H]

/-- **Restriction commutes with quotients.** For a closed normal subgroup `N ≤ H` of the compact
group `G`, with `H` compact, any isomorphism `H ⧸ (N ∩ H) ≃ₜ* H.map (mk' N)` sending the class of
every `x : H` to the class of `x` in `G ⧸ N` carries the quotient of the restricted filtration of
`H` onto the restriction to `H.map (mk' N)` of the quotient filtration of `G ⧸ N`, at every
index. -/
theorem isFiltered_quotient_restrict (hNH : N ≤ H) {S : Set ℝ}
    (e : H ⧸ N.subgroupOf H ≃ₜ* H.map (mk' N)) (he : ∀ x : H, (e x : G ⧸ N) = x) :
    IsFiltered ((F.restrict H).quotient (N.subgroupOf H)) ((F.quotient N).restrict (H.map (mk' N)))
      S e := by
  refine isFiltered_iff_map_eq.mpr fun w _ ↦ ?_
  rw [map_quotient_eq_map _ _ ((mk' N).subgroupMap H) fun x ↦ Subtype.ext (he x), restrict_apply,
    restrict_apply, herbrandPsiOrderIso_quotient_map F hNH, quotient_apply]
  exact Subgroup.subgroupOf_map_subgroupMap_of_ker_le _ _ (by rw [ker_mk']; exact hNH)

/-- **Restriction commutes with quotients**, through the canonical isomorphism
`H ⧸ (N ∩ H) ≃ₜ* H.map (mk' N)` of `Subgroup.quotientSubgroupOfEquivMapOfCompactSpace`. -/
theorem isFiltered_quotientSubgroupOfEquivMapOfCompactSpace (hNH : N ≤ H) {S : Set ℝ} :
    IsFiltered ((F.restrict H).quotient (N.subgroupOf H)) ((F.quotient N).restrict (H.map (mk' N)))
      S (Subgroup.quotientSubgroupOfEquivMapOfCompactSpace N H) :=
  F.isFiltered_quotient_restrict hNH _
    (Subgroup.coe_quotientSubgroupOfEquivMapOfCompactSpace_mk N H)

end Quotient

end GroupFiltration

end TauCeti
