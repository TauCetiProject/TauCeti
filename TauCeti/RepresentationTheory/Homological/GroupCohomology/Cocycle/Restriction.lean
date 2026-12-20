/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.Algebra.Module.Rat
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.AffineAction

/-!
# Restriction to a finite-index subgroup in degree one

A primitive for the restricted cocycle gives a fixed point of the subgroup for the affine
action. Its translates form a family indexed by the left cosets. Averaging this family gives
a global primitive when multiplication by the index is bijective.

## Main results

* `TauCeti.groupCohomology.isCoboundary₁_of_permuted` treats a finite permuted family.
* `groupCohomology.IsCocycle₁.isCoboundary₁_of_restrict_of_bijective` detects coboundaries
  by restriction when multiplication by the index is bijective.
* `groupCohomology.IsCocycle₁.isCoboundary₁_of_restrict_of_finiteIndex`
  treats coefficients over any division ring of characteristic zero.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter III, Section 10.
-/

public section

open groupCohomology

namespace TauCeti.groupCohomology

/-- If the affine maps `m ↦ g • m + c g` permute a finite family indexed by `X` and
multiplication by `Nat.card X` is bijective, then `c` is a coboundary. -/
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

end TauCeti.groupCohomology

namespace groupCohomology

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M] {c : G → M}

/-- Restriction detects coboundaries when multiplication by the index is bijective. -/
theorem IsCocycle₁.isCoboundary₁_of_restrict_of_bijective (hc : IsCocycle₁ c)
    (H : Subgroup G) (h : IsCoboundary₁ (fun g : H => c g))
    (hn : Function.Bijective (fun m : M => H.index • m)) : IsCoboundary₁ c := by
  by_cases h0 : H.index = 0
  · exact ⟨0, fun g ↦ hn.injective (by simp [h0])⟩
  have : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr h0
  obtain ⟨m, hm⟩ := h
  have fixed (g : G) (hg : g ∈ H) : hc.affineAction g (-m) = -m := by
    rw [hc.affineAction_apply, smul_neg, ← show g • m - m = c g from hm ⟨g, hg⟩,
      sub_eq_add_neg, neg_add_cancel_left]
  let f : G ⧸ H → M := fun q ↦ hc.affineAction q.out (-m)
  have hf (g : G) : f (g : G ⧸ H) = hc.affineAction g (-m) := by
    let r := (g : G ⧸ H).out
    have hr : r⁻¹ * g ∈ H := QuotientGroup.eq.mp (Quotient.out_eq (g : G ⧸ H))
    calc
      _ = hc.affineAction r (hc.affineAction (r⁻¹ * g) (-m)) := by rw [fixed _ hr]
      _ = _ := by rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left]
  refine TauCeti.groupCohomology.isCoboundary₁_of_permuted f (fun g ↦ ?_) ?_
  · refine ⟨MulAction.toPerm g, ?_⟩
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
      change f ((g * a : G) : G ⧸ H) = g • f (a : G ⧸ H) + c g
      rw [hf, hf, map_mul, Equiv.Perm.mul_apply, hc.affineAction_apply g]
  · rwa [← H.index_eq_card]

/-- Restriction to a finite-index subgroup detects coboundaries over
a division ring of characteristic zero. -/
theorem IsCocycle₁.isCoboundary₁_of_restrict_of_finiteIndex (K : Type*)
    [DivisionRing K] [CharZero K] [Module K M] (hc : IsCocycle₁ c)
    (H : Subgroup G) [H.FiniteIndex] (h : IsCoboundary₁ (fun g : H => c g)) :
    IsCoboundary₁ c :=
  hc.isCoboundary₁_of_restrict_of_bijective H h (by
    simpa only [natCast_zsmul] using TauCeti.bijective_zsmul_of_ne_zero K (M := M)
      (Int.natCast_ne_zero.mpr H.index_ne_zero))

end groupCohomology
