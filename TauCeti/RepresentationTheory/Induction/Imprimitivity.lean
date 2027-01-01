/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Finrank
-- Proof-only: injectivity of a map from a direct sum in finitely supported coordinates.
import Mathlib.Algebra.DirectSum.Finsupp
import TauCeti.Algebra.DirectSum.Module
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

If `k` is nontrivial and `ρ` is induced along an injective homomorphism from a representation
on a free module, the copy of that module at the identity has spanning translates and satisfies
the `finrank` formula. This needs no finiteness assumptions.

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
* `Subrepresentation.indLift_injective_iff`: the map is injective exactly when the translates of
  `W` indexed by `G ⧸ H` are independent.
* `Subrepresentation.nonempty_equiv_ind_of_iSupIndep_map`: `ρ` is induced from `W` as soon as `V` is
  the direct sum of the translates of `W` over `G ⧸ H`.
* `Subrepresentation.nonempty_equiv_ind_of_isCompl_map`: for `H` of index two, `ρ` is induced
  from `W` as soon as `W` is complementary to one of its translates.
* `Representation.Equiv.exists_iSup_map_eq_top_of_injective` and its subgroup case
  `Representation.Equiv.exists_iSup_map_eq_top`: existence of a stable submodule with spanning
  translates and the index-times-rank equality.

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

/-- The map `Ind_H^G W → V` adjoint to the inclusion is injective if and only if the translates
of `W` indexed by `G ⧸ H` are independent. They need not span `V`. -/
theorem indLift_injective_iff (W : Subrepresentation (ρ.comp H.subtype)) :
    Function.Injective (indLift W) ↔ iSupIndep fun q : G ⧸ H ↦ W.toSubmodule.map (ρ q.out) := by
  classical
  let Q := Quotient (QuotientGroup.rightRel H.subtype.range)
  let f (q : Q) : W.toSubmodule →ₗ[k] V := (ρ q.out⁻¹).domRestrict W.toSubmodule
  have hf (q : Q) : Function.Injective (f q) :=
    (ρ.apply_bijective q.out⁻¹).injective.comp W.toSubmodule.subtype_injective
  let e := finsuppLEquivDirectSum k W.toSubmodule Q
  have hcoset : Function.Bijective (IndV.ofCosetFinsupp H.subtype W.toRepresentation) :=
    ⟨IndV.ofCosetFinsupp_injective H.subtype_injective W.toRepresentation,
      IndV.ofCosetFinsupp_surjective H.subtype W.toRepresentation⟩
  -- On the summand for `q`, the lift acts by the inverse of its chosen representative.
  have hlift : (indLift W).toLinearMap ∘ₗ IndV.ofCosetFinsupp H.subtype W.toRepresentation =
      DirectSum.toModule k Q V f ∘ₗ e.toLinearMap :=
    Finsupp.lhom_ext fun q w ↦ by
      simp only [e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        finsuppLEquivDirectSum_single, DirectSum.toModule_lof]
      rw [IndV.ofCosetFinsupp_single]
      exact indLift_mk W q.out w
  calc
    Function.Injective (indLift W) ↔
        Function.Injective (DirectSum.toModule k Q V f ∘ₗ e.toLinearMap) := by
      rw [← hlift]
      exact (Function.Injective.of_comp_iff' (indLift W) hcoset).symm
    _ ↔ Function.Injective (DirectSum.toModule k Q V f) := by
      rw [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
      exact Function.Injective.of_comp_iff' (DirectSum.toModule k Q V f) e.bijective
    _ ↔ iSupIndep (fun q ↦ LinearMap.range (f q)) :=
      ⟨DirectSum.iSupIndep_range_of_toModule_injective, fun h ↦ h.directSum_toModule_injective hf⟩
    _ ↔ iSupIndep (fun q : Quotient (QuotientGroup.rightRel H.subtype.range) ↦
          W.toSubmodule.map (ρ q.out⁻¹)) :=
      Iff.of_eq <| congrArg iSupIndep <| funext fun q : Q ↦
        LinearMap.range_domRestrict W.toSubmodule (ρ q.out⁻¹)
    _ ↔ _ := by
      -- Inversion identifies the right coset `H g` with the left coset `g⁻¹ H`.
      rw [H.range_subtype]
      let inv := QuotientGroup.quotientRightRelEquivQuotientLeftRel H
      have he : (fun q : G ⧸ H ↦ W.toSubmodule.map (ρ q.out)) ∘ inv =
          fun q ↦ W.toSubmodule.map (ρ q.out⁻¹) :=
        funext fun q ↦ W.map_eq_map_of_mk_eq ((QuotientGroup.out_eq' (inv q)).trans
          (QuotientGroup.quotientRightRelEquivQuotientLeftRel_apply q))
      rw [← he]
      exact ⟨fun h ↦ h.comp' inv.surjective, fun h ↦ h.comp inv.injective⟩

/-- **A representation which is the direct sum of the translates of an `H`-stable submodule `W`**
over `G ⧸ H` is induced from the representation of `H` on `W`. -/
theorem nonempty_equiv_ind_of_iSupIndep_map (W : Subrepresentation (ρ.comp H.subtype))
    (hind : iSupIndep fun q : G ⧸ H ↦ W.toSubmodule.map (ρ q.out))
    (htop : ⨆ g, W.toSubmodule.map (ρ g) = ⊤) :
    Nonempty (ρ.Equiv (ind H.subtype W.toRepresentation)) :=
  ⟨((indLift W).ofBijective
    ⟨(indLift_injective_iff W).2 hind, indLift_surjective W htop⟩).symm⟩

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

namespace Representation

open Module

variable {k G V U : Type*} [CommRing k] [Nontrivial k] [Group G] [AddCommMonoid V] [Module k V]
  {ρ : Representation k G V} [AddCommGroup U] [Module k U] [Module.Free k U]

/-- If `ρ` is induced along an injective `φ : H →* G` from a free module, its restriction to
`H` has a submodule `W` whose translates span `V` and whose `finrank` multiplied by the index
of the image of `φ` equals that of `V`. -/
theorem Equiv.exists_iSup_map_eq_top_of_injective {H : Type*} [Group H] {φ : H →* G}
    {σ : Representation k H U} (e : ρ.Equiv (Representation.ind φ σ)) (hφ : Function.Injective φ) :
    ∃ W : Subrepresentation (ρ.comp φ), ⨆ g, W.toSubmodule.map (ρ g) = ⊤ ∧
      finrank k V = φ.range.index * finrank k W.toSubmodule := by
  -- Take the copy of `U` at the identity, transported back to `V`.
  let f : U →ₗ[k] V := e.symm.toLinearMap ∘ₗ IndV.mk φ σ 1
  have hf : Function.Injective f := e.symm.injective.comp (IndV.mk_injective hφ σ 1)
  let W : Subrepresentation (ρ.comp φ) :=
    ⟨LinearMap.range f, by
      rintro h _ ⟨u, rfl⟩
      refine ⟨σ h u, ?_⟩
      have he := e.symm.toIntertwiningMap.isIntertwining (g := φ h) (v := IndV.mk φ σ 1 u)
      rw [ind_apply_map_mk_one] at he
      exact he⟩
  refine ⟨W, Submodule.eq_top_iff'.2 fun v ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := e.symm.toLinearEquiv.surjective v
    induction x using IndV.induction_on with
    | mk g u =>
      -- The generator at `g` is the translate by `g⁻¹` of the one at `1`.
      refine Submodule.mem_iSup_of_mem g⁻¹ ⟨f u, ⟨u, rfl⟩, ?_⟩
      have he := e.symm.toIntertwiningMap.isIntertwining (g := g⁻¹) (v := IndV.mk φ σ 1 u)
      rw [Representation.ind_mk, one_mul, inv_inv] at he
      exact he.symm
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · rw [e.toLinearEquiv.finrank_eq, finrank_indV_of_injective hφ, LinearMap.finrank_range_of_inj hf]

/-- If `ρ` is induced from a representation of `H` on a free module, there is an `H`-stable
submodule `W` whose translates span `V` and with `finrank k V = H.index * finrank k W`.
At infinite index the equality of `finrank`s does not imply independence of the translates. -/
theorem Equiv.exists_iSup_map_eq_top {H : Subgroup G} {σ : Representation k H U}
    (e : ρ.Equiv (Representation.ind H.subtype σ)) :
    ∃ W : Subrepresentation (ρ.comp H.subtype), ⨆ g, W.toSubmodule.map (ρ g) = ⊤ ∧
      finrank k V = H.index * finrank k W.toSubmodule := by
  simpa only [H.range_subtype] using e.exists_iSup_map_eq_top_of_injective H.subtype_injective

end Representation
