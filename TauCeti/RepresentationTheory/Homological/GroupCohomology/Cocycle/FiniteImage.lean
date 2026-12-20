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
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Finset.Card
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.AffineAction

/-!
# Restriction to a finite-index subgroup in degree one

Restriction detects coboundaries with rational vector space coefficients. Subtract the
coboundary supplied by the restriction. The difference is constant on left cosets, so its
range is finite. Averaging this orbit of zero gives a fixed point of the affine action.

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

/-- Restriction detects coboundaries when multiplication by the index is bijective. -/
theorem IsCocycle₁.isCoboundary₁_of_restrict_of_bijective (hc : IsCocycle₁ c)
    (H : Subgroup G) [H.FiniteIndex] (h : IsCoboundary₁ (fun g : H => c g))
    (hn : Function.Bijective (fun m : M => H.index • m)) : IsCoboundary₁ c := by
  obtain ⟨a, ha⟩ := h
  let b : G → M := fun g => g • a - a
  have hb : IsCoboundary₁ b := ⟨a, fun _ => rfl⟩
  have hd := hc.sub hb.isCocycle₁
  have hz (g : G) (hg : g ∈ H) : (c - b) g = 0 :=
    sub_eq_zero.mpr (ha ⟨g, hg⟩).symm
  have hq (g : G) : (c - b) (g : G ⧸ H).out = (c - b) g := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H g
    rw [hk, hd g k, hz _ k.property, smul_zero, zero_add]
  have hcb : IsCoboundary₁ (c - b) := by
    refine isCoboundary₁_of_permuted (fun q : G ⧸ H => (c - b) q.out) ?_ hn
    intro g
    refine ⟨MulAction.toPerm g, fun q => ?_⟩
    -- Unfold the permutation action and the function on cosets.
    change (c - b) (g • q).out = _
    have he : g • q = ((g * q.out : G) : G ⧸ H) := by
      exact congrArg (fun y : G ⧸ H => g • y) (Quotient.out_eq q).symm
    rw [he, hq, hd]
  obtain ⟨m, hm⟩ := hcb
  refine ⟨m + a, fun g => ?_⟩
  rw [smul_add, add_sub_add_comm, hm]
  exact sub_add_cancel (c g) (b g)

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

/-- Restriction to a finite-index subgroup detects rational coboundaries. -/
theorem IsCocycle₁.isCoboundary₁_of_restrict_of_finiteIndex (hc : IsCocycle₁ c)
    (H : Subgroup G) [H.FiniteIndex] (h : IsCoboundary₁ (fun g : H => c g)) :
    IsCoboundary₁ c :=
  hc.isCoboundary₁_of_restrict_of_bijective H h (nsmul_bijective_rat _ H.index_ne_zero)

end groupCohomology
