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

/-- **A `1`-cocycle with finite range and values in a `ℚ`-vector space is a coboundary.** -/
theorem IsCocycle₁.isCoboundary₁_of_finite_range {G M : Type*} [Group G] [AddCommGroup M]
    [DistribMulAction G M] [Module ℚ M] {c : G → M} (hc : IsCocycle₁ c)
    (hfin : (Set.range c).Finite) : IsCoboundary₁ c := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset M, ∀ x, x ∈ s ↔ ∃ g, c g = x :=
    ⟨hfin.toFinset, fun x => by simp⟩
  have himg (h : G) : s.image (hc.affineAction h) = s := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨g, rfl⟩ := (hs x).1 hx
      exact (hs _).2 ⟨h * g, by rw [hc h g, hc.affineAction_apply]⟩
    · exact (Finset.card_image_of_injective s (hc.affineAction h).injective).ge
  have hsum (h : G) : ∑ x ∈ s, x = h • ∑ x ∈ s, x + s.card • c h := by
    calc ∑ x ∈ s, x = ∑ x ∈ s.image (hc.affineAction h), x := by rw [himg h]
      _ = ∑ x ∈ s, hc.affineAction h x := Finset.sum_image (hc.affineAction h).injective.injOn
      _ = h • ∑ x ∈ s, x + s.card • c h := by
        simp only [hc.affineAction_apply]
        rw [Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_const]
  have hn : (s.card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨c 1, (hs _).2 ⟨1, rfl⟩⟩).ne'
  refine ⟨-((s.card : ℚ)⁻¹ • ∑ x ∈ s, x), fun h => ?_⟩
  have key : h • ((s.card : ℚ)⁻¹ • ∑ x ∈ s, x) = (s.card : ℚ)⁻¹ • h • ∑ x ∈ s, x :=
    map_rat_smul (DistribSMul.toAddMonoidHom M h) (s.card : ℚ)⁻¹ (∑ x ∈ s, x)
  have h2 : ∑ x ∈ s, x - h • ∑ x ∈ s, x = s.card • c h := by
    rw [sub_eq_iff_eq_add]
    exact (hsum h).trans (add_comm _ _)
  rw [smul_neg, key, neg_sub_neg, ← smul_sub, h2, ← Nat.cast_smul_eq_nsmul ℚ,
    inv_smul_smul₀ hn]

/-- Restriction to a finite-index subgroup detects coboundaries with rational vector space
coefficients. The subgroup need not be normal. -/
theorem IsCocycle₁.isCoboundary₁_of_restrict_of_finiteIndex {G M : Type*} [Group G]
    [AddCommGroup M] [DistribMulAction G M] [Module ℚ M] {c : G → M} (hc : IsCocycle₁ c)
    (H : Subgroup G) [H.FiniteIndex] (h : IsCoboundary₁ (fun g : H => c g)) :
    IsCoboundary₁ c := by
  obtain ⟨a, ha⟩ := h
  let b : G → M := fun g => g • a - a
  have hb : IsCoboundary₁ b := ⟨a, fun _ => rfl⟩
  have hd := hc.sub hb.isCocycle₁
  have hz (g : G) (hg : g ∈ H) : (c - b) g = 0 :=
    sub_eq_zero.mpr (ha ⟨g, hg⟩).symm
  have hfin : (Set.range (c - b)).Finite := by
    refine (Set.finite_range (fun q : G ⧸ H => (c - b) q.out)).subset ?_
    rintro _ ⟨g, rfl⟩
    refine ⟨(g : G ⧸ H), ?_⟩
    let r : G := (g : G ⧸ H).out
    have hr : r⁻¹ * g ∈ H := QuotientGroup.eq.mp (Quotient.out_eq (g : G ⧸ H))
    have he := hd r (r⁻¹ * g)
    rw [mul_inv_cancel_left, hz _ hr, smul_zero, zero_add] at he
    exact he.symm
  obtain ⟨m, hm⟩ := hd.isCoboundary₁_of_finite_range hfin
  refine ⟨m + a, fun g => ?_⟩
  rw [smul_add, add_sub_add_comm, hm]
  exact sub_add_cancel (c g) (b g)

end groupCohomology
