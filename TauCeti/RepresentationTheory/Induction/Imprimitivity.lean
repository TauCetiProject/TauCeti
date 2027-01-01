/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Induction.Basic
-- Proof-only: the two cosets of a subgroup of index two.
import TauCeti.GroupTheory.Index.Two
-- Proof-only: inversion matches the right cosets of a subgroup with its left cosets.
import TauCeti.GroupTheory.Coset.Basic
-- Proof-only: the inclusion of a subrepresentation is an intertwining map, and the translates of a
-- stable submodule depend only on the coset.
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# The representation induced from a stable submodule

Let `H` be a subgroup of a group `G`, let `ρ` be a representation of `G` on a module `V` over a
commutative ring, and let `W` be an `H`-stable submodule of `V`. The inclusion `W ⊆ V` is adjoint to
an intertwining map `Ind_H^G W → V`, `Subrepresentation.indLift`, whose image is the span of the
translates `ρ g W`. When `V` is the direct sum of the translates over `G ⧸ H`, this map is an
isomorphism, so `ρ` is induced from `W`. For `H` of index two it suffices that `W` is complementary
to one of its translates.

For finite-dimensional representations over a field,
`TauCeti.RepresentationTheory.Induction.FiniteDimensional.Imprimitivity` has a criterion for a
subgroup of finite index by dimension count.

## Main definitions

* `Subrepresentation.indLift`: the map `Ind_H^G W → V` adjoint to the inclusion.

## Main statements

* `Subrepresentation.range_indLift`: the image of the map is the span of the translates of `W`.
* `Subrepresentation.indLift_surjective`: the map is onto when the translates of `W` span `V`.
* `Subrepresentation.lift_rank_le_mk_quotient_mul_rank_of_iSup_map_eq_top`: if `W` is free and its
  translates span `V`, then `rank V ≤ #(G ⧸ H) · rank W`, for `H` of any index.
* `Subrepresentation.indLift_injective`: the map is injective when the translates of `W` over
  `G ⧸ H` are independent.
* `Subrepresentation.nonempty_equiv_ind_of_iSupIndep_map`: `ρ` is induced from `W` as soon as `V` is
  the direct sum of the translates of `W` over `G ⧸ H`.
* `Subrepresentation.nonempty_equiv_ind_of_isCompl_map`: for `H` of index two, `ρ` is induced
  from `W` as soon as `W` is complementary to one of its translates.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §3.3 (definition of induced
  representations through the decomposition `V = ⊕_{gH} ρ(g) W`).
-/

public section

open Representation

universe v w

namespace Subrepresentation

variable {k : Type*} {G : Type v} {V : Type w} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {H : Subgroup G}

/-- **The map `Ind_H^G W → V` adjoint to the inclusion** of an `H`-stable submodule `W` of a
representation `V` of `G`, as an intertwining map; it sends `⟦g ⊗ w⟧` to `ρ g⁻¹ w`. -/
noncomputable def indLift (W : Subrepresentation (ρ.comp H.subtype)) :
    IntertwiningMap (ind H.subtype W.toRepresentation) ρ where
  toLinearMap := IndV.lift H.subtype W.subtype.toLinearMap W.subtype.isIntertwining'
  isIntertwining' := IndV.lift_comp_ind H.subtype W.subtype.toLinearMap W.subtype.isIntertwining'

/-- The map `Ind_H^G W → V` sends the generator `⟦g ⊗ w⟧` to `ρ g⁻¹ w`. Not a `simp` lemma:
`Representation.IndV.mk` is a reducible abbreviation which `simp` unfolds, so this is applied by
`rw`, like `Representation.IndV.lift_mk`. -/
theorem indLift_mk (W : Subrepresentation (ρ.comp H.subtype)) (g : G) (w : W.toSubmodule) :
    indLift W (IndV.mk H.subtype W.toRepresentation g w) = ρ g⁻¹ w := by
  simpa only [indLift, IntertwiningMap.coe_mk, toLinearMap_subtype, Submodule.subtype_apply] using
    IndV.lift_mk (τ := ρ) H.subtype W.subtype.toLinearMap W.subtype.isIntertwining' g w

/-- **The image of the map `Ind_H^G W → V`** is the span of the translates of `W`. -/
theorem range_indLift (W : Subrepresentation (ρ.comp H.subtype)) :
    LinearMap.range (indLift W).toLinearMap = ⨆ g, W.toSubmodule.map (ρ g) := by
  refine le_antisymm ?_ (iSup_le fun g ↦ ?_)
  · rintro _ ⟨x, rfl⟩
    induction x using IndV.induction_on with
    | mk g w =>
      rw [IntertwiningMap.toLinearMap_apply, indLift_mk]
      exact Submodule.mem_iSup_of_mem g⁻¹ (Submodule.mem_map_of_mem w.property)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, (indLift_mk W g⁻¹ ⟨w, hw⟩).trans (by rw [inv_inv])⟩

/-- The map `Ind_H^G W → V` is onto as soon as the translates of `W` span `V`. -/
theorem indLift_surjective (W : Subrepresentation (ρ.comp H.subtype))
    (hW : ⨆ g, W.toSubmodule.map (ρ g) = ⊤) : Function.Surjective (indLift W) :=
  LinearMap.range_eq_top.1 ((range_indLift W).trans hW)

/-- **Spanning translates bound the rank.** If the translates `ρ g W` of a free `H`-stable submodule
`W` span `V`, then `rank V ≤ #(G ⧸ H) · rank W`. The index of `H` may be infinite. -/
theorem lift_rank_le_mk_quotient_mul_rank_of_iSup_map_eq_top
    (W : Subrepresentation (ρ.comp H.subtype)) [Module.Free k W.toSubmodule]
    (hW : ⨆ g, W.toSubmodule.map (ρ g) = ⊤) :
    Cardinal.lift.{v} (Module.rank k V) ≤
      Cardinal.lift.{w} (Cardinal.mk (G ⧸ H)) *
        Cardinal.lift.{v} (Module.rank k W.toSubmodule) := by
  rcases subsingleton_or_nontrivial k with _ | _
  · simp [rank_subsingleton, Cardinal.one_le_iff_ne_zero]
  have hcard := Cardinal.mk_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)
  have h := LinearMap.lift_rank_le_of_surjective
    ((indLift W).toLinearMap ∘ₗ IndV.ofCosetFinsupp H.subtype W.toRepresentation)
    ((indLift_surjective W hW).comp (IndV.ofCosetFinsupp_surjective _ _))
  rw [← Cardinal.lift_umax.{w, v}]
  simpa [hcard] using h

/-- The map `Ind_H^G W → V` is injective as soon as the translates of `W` over `G ⧸ H` are
independent. -/
theorem indLift_injective (W : Subrepresentation (ρ.comp H.subtype))
    (hW : iSupIndep fun q : G ⧸ H ↦ W.toSubmodule.map (ρ q.out)) :
    Function.Injective (indLift W) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  -- `x` is a sum of generators `⟦t ⊗ w⟧`, one for each right coset `H t`, and `⟦t ⊗ w⟧` maps into
  -- the translate of `W` by the representative `t⁻¹` of a left coset
  obtain ⟨v, rfl⟩ := IndV.ofCosetFinsupp_surjective H.subtype W.toRepresentation x
  have hlift : (indLift W).toLinearMap ∘ₗ IndV.ofCosetFinsupp H.subtype W.toRepresentation =
      Finsupp.lsum k fun q ↦ ρ q.out⁻¹ ∘ₗ W.toSubmodule.subtype :=
    Finsupp.lhom_ext fun q w ↦ by
      rw [LinearMap.comp_apply, IndV.ofCosetFinsupp_single, Finsupp.lsum_single]
      exact indLift_mk W q.out w
  have hsum : ∑ q ∈ v.support, ρ q.out⁻¹ (v q : V) = 0 := by
    have h := LinearMap.congr_fun hlift v
    rw [LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply, hx, Finsupp.lsum_apply,
      Finsupp.sum] at h
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply] using h.symm
  have hinj : Function.Injective fun q : Quotient (QuotientGroup.rightRel H.subtype.range) ↦
      ((q.out⁻¹ : G) : G ⧸ H) := by
    rw [H.range_subtype]
    simpa only [← QuotientGroup.quotientRightRelEquivQuotientLeftRel_apply] using
      (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).injective
  have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp (hW.comp hinj) v.support
    (fun q ↦ ρ q.out⁻¹ (v q)) (fun q _ ↦ ?_) hsum
  · have hv : v = 0 := Finsupp.support_eq_empty.mp <| Finset.eq_empty_of_forall_notMem fun q hq ↦
      Finsupp.mem_support_iff.mp hq <| Subtype.ext <|
        (map_eq_zero_iff _ (ρ.apply_bijective _).injective).mp (hzero q hq)
    rw [hv, map_zero]
  · rw [Function.comp_apply, W.map_eq_map_of_mk_eq (QuotientGroup.out_eq' _)]
    exact Submodule.mem_map_of_mem (v q).property

/-- **A representation which is the direct sum of the translates of an `H`-stable submodule `W`**
over `G ⧸ H` is induced from the representation of `H` on `W`. -/
theorem nonempty_equiv_ind_of_iSupIndep_map (W : Subrepresentation (ρ.comp H.subtype))
    (hind : iSupIndep fun q : G ⧸ H ↦ W.toSubmodule.map (ρ q.out))
    (htop : ⨆ g, W.toSubmodule.map (ρ g) = ⊤) :
    Nonempty (ρ.Equiv (ind H.subtype W.toRepresentation)) :=
  ⟨((indLift W).ofBijective ⟨indLift_injective W hind, indLift_surjective W htop⟩).symm⟩

/-- **Induction from a subgroup of index two.** If `H` has index two and an `H`-stable submodule
`W` is complementary to one of its translates `ρ g W`, then `ρ` is induced from the representation
of `H` on `W`. -/
theorem nonempty_equiv_ind_of_isCompl_map (hH : H.index = 2)
    (W : Subrepresentation (ρ.comp H.subtype)) {g : G}
    (hW : IsCompl W.toSubmodule (W.toSubmodule.map (ρ g))) :
    Nonempty (ρ.Equiv (ind H.subtype W.toRepresentation)) := by
  have hone : W.toSubmodule.map (ρ 1) = W.toSubmodule := by
    rw [map_one, Module.End.one_eq_id, Submodule.map_id]
  refine nonempty_equiv_ind_of_iSupIndep_map W ?_ (eq_top_iff.mpr (hW.sup_eq_top ▸ sup_le ?_ ?_))
  · by_cases hg : g ∈ H
    · -- then `ρ g W = W`, so `W` vanishes
      have hbot : W.toSubmodule = ⊥ := by
        have h := hW.disjoint
        rwa [W.map_eq_map_of_mk_eq (g' := 1) (QuotientGroup.eq.mpr (by simpa using hg)), hone,
          disjoint_self] at h
      simp [hbot, iSupIndep_def]
    · -- the two cosets are those of `1` and `g`
      refine (iSupIndep_pair (TauCeti.mk_ne_mk_one_of_notMem hg).symm
        (TauCeti.eq_mk_one_or_eq_mk_of_index_two hH hg)).mpr ?_
      rw [W.map_eq_map_of_mk_eq (g' := 1) (QuotientGroup.out_eq' _),
        W.map_eq_map_of_mk_eq (g' := g) (QuotientGroup.out_eq' _), hone]
      exact hW.disjoint
  · exact hone.ge.trans (le_iSup (fun g ↦ W.toSubmodule.map (ρ g)) 1)
  · exact le_iSup (fun g ↦ W.toSubmodule.map (ρ g)) g

end Subrepresentation
