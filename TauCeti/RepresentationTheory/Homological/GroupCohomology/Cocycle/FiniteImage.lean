/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

import TauCeti.Algebra.Module.Rat
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.AffineAction

/-!
# Degree-one cocycles with finite image

Averaging a finite family permuted by the affine action gives a fixed point when
multiplication by its cardinality is bijective. Apply this to the orbit of zero.

## Main results

* `groupCohomology.isCoboundary₁_of_permuted` is the averaging criterion.
* `groupCohomology.IsCocycle₁.isCoboundary₁_of_finite_range` treats finite affine orbits.

## References

* K. S. Brown, *Cohomology of groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, Section 10, for the averaging argument over a finite set.
-/

public section

namespace groupCohomology

/-- A finite family permuted by the affine action gives a fixed point by averaging. -/
theorem isCoboundary₁_of_permuted {G M : Type*} [AddCommGroup M] [DistribSMul G M] {c : G → M}
    {X : Type*} [Finite X] (f : X → M)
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

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M] {c : G → M}

/-- Average the distinct values of the cocycle when their number acts bijectively. -/
theorem IsCocycle₁.isCoboundary₁_of_finite_range_of_bijective (hc : IsCocycle₁ c)
    (hfin : (Set.range c).Finite)
    (hn : Function.Bijective (fun m : M => Nat.card (Set.range c) • m)) : IsCoboundary₁ c := by
  let := hfin.to_subtype
  refine isCoboundary₁_of_permuted (fun i : Set.range c => i.val) ?_ hn
  intro g
  have hsc : Function.Semiconj c (g * ·) (hc.affineAction g) := fun i => by
    rw [hc g i, hc.affineAction_apply]
  exact ⟨(hc.affineAction g).subtypePermOfFintype (p := fun m => m ∈ Set.range c)
    (fun _ h => hsc.mapsTo_range h), fun i => hc.affineAction_apply g i⟩

variable [Module ℚ M]

/-- A rational cocycle of finite range is a coboundary. -/
theorem IsCocycle₁.isCoboundary₁_of_finite_range (hc : IsCocycle₁ c)
    (hfin : (Set.range c).Finite) : IsCoboundary₁ c := by
  let := hfin.to_subtype
  exact hc.isCoboundary₁_of_finite_range_of_bijective hfin
    (by simpa only [natCast_zsmul] using TauCeti.bijective_zsmul_of_ne_zero ℚ (M := M)
          (Int.natCast_ne_zero.mpr (Nat.card_pos (α := Set.range c)).ne'))

end groupCohomology
