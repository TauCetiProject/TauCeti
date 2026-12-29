/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Order.WellFounded
import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup
import TauCeti.Topology.Algebra.Group.Profinite.Basic

/-!
# Transfinite filtrations of profinite groups

`ProfiniteGrp.exists_transfiniteFiltration` gives a well-ordered filtration by closed normal
subgroups of a profinite group, with finite relative index at each stage.

## References

* Peter Scholze, *Erratum to 'p-adic Hodge theory for rigid-analytic varieties'*, item (1),
  for the covering condition motivating the filtration.
* Mathlib, `exists_wellFoundedLT`, and Tau Ceti, `Subgroup.iInf_openNormalSubgroup_eq_bot`.
-/

public section

namespace ProfiniteGrp

universe u

/-- An enumeration of the open normal subgroups of a profinite group by a partially ordered
type with bottom, starting at the whole group, yields a decreasing family of closed normal
subgroups with trivial intersection and finite relative indices. -/
private theorem exists_filtration_of_equiv (G : ProfiniteGrp.{u}) {J : Type u}
    [PartialOrder J] [OrderBot J] (U : J ≃ OpenNormalSubgroup G) (hU : U ⊥ = ⊤) :
    ∃ N : J → Subgroup G, Antitone N ∧ N ⊥ = ⊤ ∧ (⨅ j, N j) = ⊥ ∧
      ∀ j, IsClosed (N j : Set G) ∧ (N j).Normal ∧ (N j).relIndex (⨅ i < j, N i) ≠ 0 := by
  -- The stages and the relative index both use the same enumeration U.
  let N : J → Subgroup G := fun j ↦ ⨅ i ≤ j, (U i).toSubgroup
  have hle {i j : J} (h : i ≤ j) : N j ≤ (U i).toSubgroup := iInf₂_le i h
  have hanti : Antitone N := fun _ _ h ↦ le_iInf₂ fun _ hi ↦ hle (hi.trans h)
  refine ⟨N, hanti, ?_, ?_, ?_⟩
  · apply top_unique
    refine le_iInf₂ fun i hi ↦ ?_
    rw [le_bot_iff.mp hi, hU]
    exact OpenNormalSubgroup.toSubgroup_top.ge
  · refine le_bot_iff.mp ?_
    rw [← Subgroup.iInf_openNormalSubgroup_eq_bot]
    refine le_iInf fun V ↦ ?_
    obtain ⟨j, rfl⟩ := U.surjective V
    exact iInf_le_of_le j (hle le_rfl)
  · intro j
    refine ⟨?_, Subgroup.normal_iInf_normal fun i ↦
      Subgroup.normal_iInf_normal fun _ ↦ inferInstance, ?_⟩
    · simp only [N, Subgroup.coe_iInf]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ (U i).toOpenSubgroup.isClosed
    · let P := ⨅ i < j, N i
      have h : N j = (U j).toSubgroup ⊓ P := by
        refine le_antisymm (le_inf (hle le_rfl) (le_iInf₂ fun i hi ↦ hanti hi.le)) ?_
        refine le_iInf₂ fun i hi ↦ ?_
        rcases hi.eq_or_lt with rfl | hi
        · exact inf_le_left
        · exact inf_le_right.trans (iInf₂_le_of_le i hi (hle le_rfl))
      have : (U j).toSubgroup.FiniteIndex :=
        (U j).toOpenSubgroup.toSubgroup.finiteIndex_of_finite_quotient
      have : (U j).toSubgroup.IsFiniteRelIndex P := Subgroup.isFiniteRelIndex_of_finiteIndex
      rw [h, ← Subgroup.relIndex_inf_mul_relIndex, inf_idem]
      exact mul_ne_zero Subgroup.relIndex_ne_zero Subgroup.relIndex_ne_zero

/-- A profinite group admits a decreasing well-ordered family of closed normal subgroups
starting at the whole group and with trivial intersection. Each subgroup has finite index
in the intersection of the strictly earlier subgroups. -/
theorem exists_transfiniteFiltration (G : ProfiniteGrp.{u}) :
    ∃ (J : Type u) (_ : LinearOrder J) (_ : WellFoundedLT J) (_ : OrderBot J)
      (N : J → Subgroup G), Antitone N ∧ N ⊥ = ⊤ ∧ (⨅ j, N j) = ⊥ ∧
        ∀ j, IsClosed (N j : Set G) ∧ (N j).Normal ∧ (N j).relIndex (⨅ i < j, N i) ≠ 0 := by
  classical
  obtain ⟨ord, hw⟩ := exists_wellFoundedLT (OpenNormalSubgroup G)
  let bot := @WellFoundedLT.toOrderBot (OpenNormalSubgroup G) ord inferInstance hw
  refine ⟨OpenNormalSubgroup G, ord, hw, bot, ?_⟩
  exact @exists_filtration_of_equiv G (OpenNormalSubgroup G) ord.toPartialOrder bot
    (Equiv.swap bot.bot ⊤) (Equiv.swap_apply_left _ _)

end ProfiniteGrp
