/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.Algebra.Group.Filtration.Herbrand
public import TauCeti.Topology.Algebra.Group.Filtration.Quotient
public import TauCeti.Topology.Algebra.Group.Quotient.SubgroupOf

/-!
# Restriction of a filtration to a subgroup

Let `F` be a filtration of a topological group `G` and `H` a subgroup such that every `G(t)·H`
has finite index, for instance an open subgroup of a compact group. The Herbrand function `ψ_H` is
then an order automorphism of `ℝ` with inverse `φ_H`, and the **restricted filtration** of `H` is

`H(w) = G(φ_H(w)) ∩ H`,

equivalently `H(ψ_H(u)) = G(u) ∩ H` for every `u`. Its steps are closed and normal in `H`. This is
the renumbering of Serre's upper numbering for subgroups: on the absolute Galois group `G_K` of a
local field `K` with its upper filtration and `H = G_L` for a finite separable extension `L/K`,
where `ψ_H` is `ψ_{L/K}`, the identity `G_L(ψ_{L/K}(u)) = G_K(u) ∩ G_L` says that the restricted
filtration is the upper filtration of `G_L`.

Below `0` the Herbrand function is the identity, so `H(w) = G(w) ∩ H` for `w ≤ 0`. When the index
`[G : G(t)·H]` is constant for `t ≥ 0`, the unramified pattern, `ψ_H` is the identity and
`H(w) = G(w) ∩ H` for every `w`; in particular the restriction of `F` to `G` itself is `F`, read
on `⊤ ≅ G`.

Since `ψ_H` depends only on the indices `[G : G(t)·H]`, `t ≥ 0`, an isomorphism `α : G ≃ₜ* G'`
that is filtered on a set `S ⊇ [0, ∞)` and carries `H` onto `H'` has `ψ_{H'} = ψ_H`, and its
restriction `H ≃ₜ* H'` is filtered on `ψ_H(S)` for the restricted filtrations; in particular it is
filtered on `[0, ∞)`. This is how filtered isomorphisms of absolute Galois groups pass to the
absolute Galois groups of corresponding finite extensions.

Restriction commutes with quotients. For `G` compact, `N` a closed normal subgroup of `G` contained
in `H`, and `H` compact, the indices `[G ⧸ N : (G ⧸ N)(t)·(H ⧸ N)]` and `[G : G(t)·H]` agree, so the
Herbrand functions of `H ⧸ N` and of `H` coincide. By the modular law
`(G(v)·N) ∩ H = (G(v) ∩ H)·N`, the identification `H ⧸ (N ∩ H) ≃ₜ* H ⧸ N` then carries the quotient
of the restricted filtration onto the restriction of the quotient filtration, at every index.

## Main definitions

* `TauCeti.GroupFiltration.restrict`: the restriction `H(w) = G(φ_H(w)) ∩ H` of a filtration to a
  subgroup `H`.

## Main results

* `TauCeti.GroupFiltration.restrict_herbrandPsi`: `H(ψ_H(u)) = G(u) ∩ H`.
* `TauCeti.GroupFiltration.restrict_of_nonpos`, `TauCeti.GroupFiltration.restrict_eq_subgroupOf`,
  `TauCeti.GroupFiltration.restrict_top`, `TauCeti.GroupFiltration.isFiltered_restrict_top`:
  `H(w) = G(w) ∩ H` for `w ≤ 0`, and for every `w` when the index `[G : G(t)·H]` is constant,
  in particular for `H = G`.
* `TauCeti.IsFiltered.restrict`, `TauCeti.IsFiltered.restrict_Ici_zero`: an isomorphism filtered
  on `S ⊇ [0, ∞)` and carrying `H` onto `H'` restricts to an isomorphism `H ≃ₜ* H'` filtered on
  `ψ_H(S)`, in particular on `[0, ∞)`.
* `TauCeti.GroupFiltration.herbrandPsi_quotient`,
  `TauCeti.GroupFiltration.herbrandPsiOrderIso_quotient`: for `N ≤ H`, the Herbrand function of
  the image of `H` in `G ⧸ N` for the quotient filtration is `ψ_H`.
* `TauCeti.GroupFiltration.isFiltered_quotient_restrict`: restriction commutes with quotients.

## References

* J.-P. Serre, *Local Fields*, GTM 67, Chapter IV, §3.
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
finite index: the filtration of `H` whose step at `w` is `G(φ_H(w)) ∩ H`, where `φ_H` is the
inverse of the Herbrand function `ψ_H`. Equivalently, its step at `ψ_H(u)` is `G(u) ∩ H`
(`restrict_herbrandPsi`). -/
noncomputable def restrict : GroupFiltration H where
  toFun w := (F ((F.herbrandPsiOrderIso H).symm w)).subgroupOf H
  antitone' _ _ h :=
    Subgroup.subgroupOf_mono H (F.antitone ((F.herbrandPsiOrderIso H).symm.monotone h))
  isClosed' _ := (F.isClosed _).preimage continuous_subtypeVal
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
  Subgroup.mem_subgroupOf

/-- The step of the restricted filtration at `w`, read in `G`, is `G(φ_H(w)) ∩ H`. -/
theorem map_subtype_restrict (w : ℝ) :
    (F.restrict H w).map H.subtype = F ((F.herbrandPsiOrderIso H).symm w) ⊓ H :=
  Subgroup.subgroupOf_map_subtype _ _

/-- **The restricted filtration in the upper numbering of `H`**: its step at `ψ_H(u)` is
`G(u) ∩ H`. -/
@[simp]
theorem restrict_herbrandPsi (u : ℝ) :
    F.restrict H (F.herbrandPsi H u) = (F u).subgroupOf H := by
  rw [restrict_apply, herbrandPsiOrderIso_symm_herbrandPsi]

/-- Below `0` the restricted filtration is the trace of `F`: `H(w) = G(w) ∩ H` for `w ≤ 0`. -/
theorem restrict_of_nonpos {w : ℝ} (hw : w ≤ 0) : F.restrict H w = (F w).subgroupOf H := by
  rw [restrict_apply, herbrandPsiOrderIso_symm_apply_of_nonpos hw]

/-- **The restricted filtration when the index is constant**: if `[G : G(t)·H] = f_H` for every
`t ≥ 0`, as for an unramified extension of local fields, then `H(w) = G(w) ∩ H` for every `w`. -/
theorem restrict_eq_subgroupOf (h : ∀ t, 0 ≤ t → (F t ⊔ H).index = (F 0 ⊔ H).index) (w : ℝ) :
    F.restrict H w = (F w).subgroupOf H := by
  rw [restrict_apply, herbrandPsiOrderIso_eq_refl h, OrderIso.symm_refl, OrderIso.refl_apply]

/-- The restriction of a filtration to the whole group has steps `G(w)`, read in `⊤`. -/
@[simp]
theorem restrict_top (w : ℝ) : F.restrict ⊤ w = (F w).subgroupOf ⊤ :=
  restrict_eq_subgroupOf (fun t _ ↦ by simp) w

/-- The restriction of a filtration to the whole group is the filtration itself: the
identification `⊤ ≃ₜ* G` is filtered on every set of indices. -/
theorem isFiltered_restrict_top {S : Set ℝ} :
    IsFiltered (F.restrict ⊤) F S Subgroup.topContinuousMulEquiv :=
  isFiltered_iff.mpr fun u _ x ↦ by
    rw [restrict_top, Subgroup.mem_subgroupOf, Subgroup.topContinuousMulEquiv_apply]

end GroupFiltration

open GroupFiltration in
/-- **A filtered isomorphism restricts to subgroups**: if `α : G ≃ₜ* G'` is filtered on a set `S`
containing `[0, ∞)` and carries `H` onto `H'`, then `ψ_{H'} = ψ_H` and the restriction
`H ≃ₜ* H'` of `α` is filtered on `ψ_H(S)` for the restricted filtrations. -/
theorem IsFiltered.restrict {F : GroupFiltration G} {F' : GroupFiltration G'} {S : Set ℝ}
    {α : G ≃ₜ* G'} (hα : IsFiltered F F' S α) (hS : Ici 0 ⊆ S) {H : Subgroup G}
    {H' : Subgroup G'} [∀ t, (F t ⊔ H).FiniteIndex] [∀ t, (F' t ⊔ H').FiniteIndex]
    (hH : H.map α.toMulEquiv.toMonoidHom = H') :
    IsFiltered (F.restrict H) (F'.restrict H') (F.herbrandPsi H '' S)
      (α.ofSubgroups H H' hH) := by
  have hψ : F'.herbrandPsi H' = F.herbrandPsi H := (hα.mono hS).herbrandPsi_eq hH
  refine isFiltered_iff.mpr ?_
  rintro _ ⟨u, hu, rfl⟩ x
  have h' : F'.restrict H' (F.herbrandPsi H u) = (F' u).subgroupOf H' := by
    rw [← hψ, restrict_herbrandPsi]
  rw [restrict_herbrandPsi, h', Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
    ContinuousMulEquiv.coe_ofSubgroups_apply]
  exact isFiltered_iff.mp hα u hu x

open GroupFiltration in
/-- **A filtered isomorphism restricts to subgroups**, on `[0, ∞)`: if `α : G ≃ₜ* G'` is filtered
on `[0, ∞)` and carries `H` onto `H'`, its restriction `H ≃ₜ* H'` is filtered on `[0, ∞)` for the
restricted filtrations. -/
theorem IsFiltered.restrict_Ici_zero {F : GroupFiltration G} {F' : GroupFiltration G'}
    {α : G ≃ₜ* G'} (hα : IsFiltered F F' (Ici 0) α) {H : Subgroup G} {H' : Subgroup G'}
    [∀ t, (F t ⊔ H).FiniteIndex] [∀ t, (F' t ⊔ H').FiniteIndex]
    (hH : H.map α.toMulEquiv.toMonoidHom = H') :
    IsFiltered (F.restrict H) (F'.restrict H') (Ici 0) (α.ofSubgroups H H' hH) := by
  simpa only [image_herbrandPsi_Ici_zero] using hα.restrict subset_rfl hH

namespace GroupFiltration

section Quotient

variable [IsTopologicalGroup G] [CompactSpace G] (F : GroupFiltration G) (N H : Subgroup G)
  [N.Normal] [IsClosed (N : Set G)]

/-- The image of `G(t)·H` in `G ⧸ N` has finite index when `G(t)·H` has. -/
instance finiteIndex_quotient_sup_map (t : ℝ) [(F t ⊔ H).FiniteIndex] :
    (F.quotient N t ⊔ H.map (mk' N)).FiniteIndex := by
  rw [quotient_apply, ← Subgroup.map_sup]
  exact Subgroup.FiniteIndex.map_of_surjective _ (mk'_surjective N)

variable {N H}

/-- For `N ≤ H`, the index of `(G ⧸ N)(t)·(H ⧸ N)` in `G ⧸ N` is the index of `G(t)·H` in `G`. -/
theorem index_quotient_sup_map (hNH : N ≤ H) (t : ℝ) :
    (F.quotient N t ⊔ H.map (mk' N)).index = (F t ⊔ H).index := by
  rw [quotient_apply, ← Subgroup.map_sup,
    Subgroup.index_map_eq _ (mk'_surjective N) (by rw [ker_mk']; exact hNH.trans le_sup_right)]

/-- **Herbrand functions of a quotient**: for `N ≤ H`, the Herbrand function of the image of `H`
in `G ⧸ N`, for the quotient filtration, is `ψ_H`. -/
theorem herbrandPsi_quotient (hNH : N ≤ H) :
    (F.quotient N).herbrandPsi (H.map (mk' N)) = F.herbrandPsi H :=
  herbrandPsi_congr fun t _ ↦ index_quotient_sup_map F hNH t

/-- For `N ≤ H`, the Herbrand order automorphism of the image of `H` in `G ⧸ N`, for the quotient
filtration, is that of `H`; in particular `φ_{H ⧸ N} = φ_H`. -/
theorem herbrandPsiOrderIso_quotient [∀ t, (F t ⊔ H).FiniteIndex] (hNH : N ≤ H) :
    (F.quotient N).herbrandPsiOrderIso (H.map (mk' N)) = F.herbrandPsiOrderIso H :=
  OrderIso.ext <| by
    rw [coe_herbrandPsiOrderIso, coe_herbrandPsiOrderIso, herbrandPsi_quotient F hNH]

variable [∀ t, (F t ⊔ H).FiniteIndex] [CompactSpace H]

/-- **Restriction commutes with quotients**: for `N ≤ H`, the identification
`H ⧸ (N ∩ H) ≃ₜ* H ⧸ N` carries the quotient of the restricted filtration of `H` onto the
restriction to `H ⧸ N` of the quotient filtration of `G ⧸ N`, on every set of indices. -/
theorem isFiltered_quotient_restrict (hNH : N ≤ H) {S : Set ℝ} :
    IsFiltered ((F.restrict H).quotient (N.subgroupOf H))
      ((F.quotient N).restrict (H.map (mk' N))) S
      (Subgroup.quotientSubgroupOfEquivMapOfCompactSpace N H) := by
  refine isFiltered_iff.mpr fun u _ x ↦ ?_
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
  -- The modular law `(G(v) ∩ H)·N = (G(v)·N) ∩ H`, for `N ≤ H`, read in `H`.
  have hmod (v : ℝ) : h ∈ (F v).subgroupOf H ⊔ N.subgroupOf H ↔ (h : G) ∈ F v ⊔ N := by
    rw [← Subgroup.inf_subgroupOf_right, ← Subgroup.subgroupOf_sup inf_le_right hNH,
      Subgroup.mem_subgroupOf, ← SetLike.mem_coe, Subgroup.mul_normal, inf_comm,
      Subgroup.inf_mul_assoc _ _ _ hNH, ← Subgroup.mul_normal]
    exact and_iff_right h.property
  rw [mk_mem_quotient_iff, mem_restrict, herbrandPsiOrderIso_quotient F hNH,
    Subgroup.coe_quotientSubgroupOfEquivMapOfCompactSpace_mk, mk_mem_quotient_iff, restrict_apply,
    hmod]

end Quotient

end GroupFiltration

end TauCeti
