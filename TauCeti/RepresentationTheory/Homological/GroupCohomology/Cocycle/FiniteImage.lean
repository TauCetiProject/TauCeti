/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.ULift
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Finset.Card
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.AffineAction

/-!
# Restriction to a finite-index subgroup in degree one

Restriction detects coboundaries by the restriction–corestriction identity in degree one.
For a cocycle with finite range, a separate argument averages the affine orbit of zero.

## Main results

* `groupCohomology.IsCocycle₁.isCoboundary₁_of_restrict_of_finiteIndex` gives the kernel
  criterion for injectivity of restriction on first cohomology.
* `groupCohomology.IsCocycle₁.isCoboundary₁_of_finite_range` treats finite affine orbits.

## References

* K. S. Brown, *Cohomology of groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, Section 10, for the averaging argument over a finite set.
-/

public section

namespace groupCohomology

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M] {c : G → M}

/-- A finite family permuted by the affine action gives a fixed point by averaging. -/
theorem isCoboundary₁_of_permuted {X : Type*} [Finite X] (f : X → M)
    (hperm : ∀ g : G, ∃ e : X ≃ X, ∀ i, f (e i) = g • f i + c g)
    (hn : Function.Bijective (fun m : M => Nat.card X • m)) : IsCoboundary₁ c := by
  let := Fintype.ofFinite X
  obtain ⟨a, ha⟩ := hn.surjective (∑ i, f i)
  refine ⟨-a, fun g => hn.injective ?_⟩
  obtain ⟨e, he⟩ := hperm g
  have hs := e.sum_comp f
  simp only [he, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card] at hs
  -- Unfold the lambda used in the bijectivity hypothesis.
  change Nat.card X • a = _ at ha
  change Nat.card X • (g • -a - -a) = _
  rw [smul_neg, neg_sub_neg, smul_sub, smul_comm, ha, sub_eq_iff_eq_add, add_comm]
  exact hs.symm

/-- Average the distinct values of the cocycle when their number acts bijectively. -/
theorem IsCocycle₁.isCoboundary₁_of_finite_range_of_bijective (hc : IsCocycle₁ c)
    (hfin : (Set.range c).Finite)
    (hn : Function.Bijective (fun m : M => Nat.card (Set.range c) • m)) : IsCoboundary₁ c := by
  let := hfin.to_subtype
  refine isCoboundary₁_of_permuted (fun i : Set.range c => i.val) ?_ hn
  intro g
  have hsc : Function.Semiconj c (g * ·) (hc.affineAction g) := fun i => by
    rw [hc g i, hc.affineAction_apply]
  have hi : ∀ m, m ∈ Set.range c ↔ hc.affineAction g m ∈ Set.range c := by
    intro m
    refine ⟨fun h => hsc.mapsTo_range h, fun h => ?_⟩
    obtain ⟨y, hy, he⟩ := hsc.surjOn_range (mul_left_surjective g) h
    exact (hc.affineAction g).injective he ▸ hy
  exact ⟨(hc.affineAction g).subtypeEquiv hi, fun i => hc.affineAction_apply g i⟩

variable [Module ℚ M]

/-- Nonzero natural numbers act invertibly on rational vector spaces. -/
private theorem nsmul_bijective_rat (n : ℕ) (hn : n ≠ 0) :
    Function.Bijective (fun m : M => n • m) := by
  simp_rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)).smul_bijective

/-- A rational cocycle of finite range is a coboundary. -/
theorem IsCocycle₁.isCoboundary₁_of_finite_range (hc : IsCocycle₁ c)
    (hfin : (Set.range c).Finite) : IsCoboundary₁ c := by
  let := hfin.to_subtype
  exact hc.isCoboundary₁_of_finite_range_of_bijective hfin
    (nsmul_bijective_rat _ Nat.card_pos.ne')

universe u

variable {G M : Type u} [Group G] [AddCommGroup M] [DistribMulAction G M] {c : G → M}

/-- Restriction detects coboundaries when multiplication by the index is bijective. -/
theorem IsCocycle₁.isCoboundary₁_of_restrict_of_bijective (hc : IsCocycle₁ c)
    (H : Subgroup G) (h : IsCoboundary₁ (fun g : H => c g))
    (hn : Function.Bijective (fun m : M => H.index • m)) : IsCoboundary₁ c := by
  let A := Rep.ofDistribMulAction (ULift.{u} ℤ) G M
  have hc' : c ∈ cocycles₁ A := by
    apply (mem_cocycles₁_iff (A := A) c).2
    intro g i
    exact hc g i
  let f : cocycles₁ A := ⟨c, hc'⟩
  have hz : (resNatTrans (ULift.{u} ℤ) H.subtype 1).app A (H1π A f) = 0 := by
    obtain ⟨m, hm⟩ := h
    exact (resNatTrans_app_H1π_eq_zero_iff A f).mpr
      ⟨m, fun g hg ↦ hm ⟨g, hg⟩⟩
  rw [resNatTrans_app] at hz
  have hinj := TauCeti.groupCohomology.map_subtype_injective_of_bijective_nsmul H (A := A) hn 1
  obtain ⟨m, hm⟩ := (H1π_eq_zero_iff f).mp (hinj (hz.trans (map_zero _).symm))
  refine ⟨m, fun g ↦ ?_⟩
  have he := congrFun hm g
  rw [d₀₁_hom_apply] at he
  exact he

variable [Module ℚ M]

/-- Restriction to a finite-index subgroup detects rational coboundaries. -/
theorem IsCocycle₁.isCoboundary₁_of_restrict_of_finiteIndex (hc : IsCocycle₁ c)
    (H : Subgroup G) [H.FiniteIndex] (h : IsCoboundary₁ (fun g : H => c g)) :
    IsCoboundary₁ c :=
  hc.isCoboundary₁_of_restrict_of_bijective H h (nsmul_bijective_rat _ H.index_ne_zero)

end groupCohomology
