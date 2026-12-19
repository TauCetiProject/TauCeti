/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Finset.Card

/-!
# One-cocycles with finite image are coboundaries over `ℚ`

These results remove a finite defect from a cocycle by a coboundary.

Let a group `G` act on a `ℚ`-vector space `M` by additive maps. A `1`-cocycle `c` defines an
affine action of `G` on `M`, in which `g` sends `x` to `g • x + c g`. The orbit of `0` is the
range of `c`. If this range is finite, its average is a fixed point of the affine action, and a
fixed point is the same thing as a primitive of `c`. The group `G` itself may be infinite.

The second result transports this to a lift. If `π : A → M` is a surjective equivariant additive
map and `c` is a `1`-cocycle with values in `A` such that `π ∘ c` has finite image, then
subtracting the coboundary of a preimage of the primitive gives a cocycle with values in `ker π`.

## Main results

* `groupCohomology.IsCocycle₁.isCoboundary₁_of_finite_range`: a `1`-cocycle with finite range
  and values in a `ℚ`-vector space is a coboundary.
* `groupCohomology.IsCocycle₁.exists_sub_smul_sub_mem_ker`: a lift of such a cocycle along a
  surjective equivariant additive map becomes `ker π`-valued after subtracting a coboundary.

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
  -- `x ↦ h • x + c h` is injective, and it maps the range of `c` into itself.
  have hinj (h : G) : Function.Injective fun x : M => h • x + c h := by
    intro x y hxy
    have hxy' : h • x + c h = h • y + c h := hxy
    exact MulAction.injective h (add_right_cancel hxy')
  have himg (h : G) : s.image (fun x : M => h • x + c h) = s := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨g, rfl⟩ := (hs x).1 hx
      exact (hs _).2 ⟨h * g, hc h g⟩
    · exact (Finset.card_image_of_injective s (hinj h)).ge
  have hsum (h : G) : ∑ x ∈ s, x = h • ∑ x ∈ s, x + s.card • c h := by
    calc ∑ x ∈ s, x = ∑ x ∈ s.image (fun x : M => h • x + c h), x := by rw [himg h]
      _ = ∑ x ∈ s, (h • x + c h) := Finset.sum_image (hinj h).injOn
      _ = h • ∑ x ∈ s, x + s.card • c h := by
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

/-- **Lifting a primitive.** Let `π : A → M` be a surjective additive map that commutes with the
action of `G`, with `M` a `ℚ`-vector space. If `c` is a `1`-cocycle with values in `A` such that
`π ∘ c` has finite range, then some `a : A` makes `c g - (g • a - a)` lie in `ker π` for every
`g`. -/
theorem IsCocycle₁.exists_sub_smul_sub_mem_ker {G A M : Type*} [Group G] [AddCommGroup A]
    [DistribMulAction G A] [AddCommGroup M] [DistribMulAction G M] [Module ℚ M] (π : A →+ M)
    (hπ : ∀ (g : G) (a : A), π (g • a) = g • π a) (hsurj : Function.Surjective π)
    {c : G → A} (hc : IsCocycle₁ c) (hfin : (Set.range (π ∘ c)).Finite) :
    ∃ a : A, ∀ g, c g - (g • a - a) ∈ π.ker := by
  have hb : IsCocycle₁ (π ∘ c) := fun g h => by
    simp only [Function.comp_apply, hc g h, map_add, hπ]
  obtain ⟨x, hx⟩ := hb.isCoboundary₁_of_finite_range hfin
  obtain ⟨a, rfl⟩ := hsurj x
  refine ⟨a, fun g => ?_⟩
  have hg := hx g
  rw [Function.comp_apply, ← hπ] at hg
  rw [AddMonoidHom.mem_ker, map_sub, map_sub, hg, sub_self]

end groupCohomology
