/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.Basic

/-!
# Norm of a double coset operator

Let `ρ` be a representation of a group `G` on a seminormed group `W` and `K` a subgroup of `G`.
On a `K`-invariant vector `v`, the double coset operator `[K g K]` is the sum of the translates
`ρ(q g) v` over `K ⧸ (K ∩ g K g⁻¹)` (`Representation.doubleCosetOperator_apply_eq_finsum`). If no
translate of `v` is longer than `v`, its norm is therefore at most the number of these cosets
times `‖v‖`.

## Main results

* `Representation.norm_doubleCosetOperator_apply_le`: for `v ∈ W^K` with `‖ρ x v‖ ≤ ‖v‖` for all
  `x`, `‖[K g K] v‖ ≤ Nat.card (K ⧸ (K ∩ g K g⁻¹)) ‖v‖`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press, 1971, ch. 3.
-/

public section

open scoped Pointwise

namespace Representation

variable {A G W : Type*} [CommSemiring A] [Group G] [SeminormedAddCommGroup W] [Module A W]
  {ρ : Representation A G W} {K : Subgroup G} {v : W}

/-- **The norm of `[K g K] v` is at most the number of cosets times `‖v‖`.** If `v` is
`K`-invariant and `‖ρ x v‖ ≤ ‖v‖` for every `x`, then the double coset operator, a sum of
`Nat.card (K ⧸ (K ∩ g K g⁻¹))` translates of `v`, satisfies
`‖[K g K] v‖ ≤ Nat.card (K ⧸ (K ∩ g K g⁻¹)) * ‖v‖`. When that index is infinite both sides
are `0`. -/
theorem norm_doubleCosetOperator_apply_le (g : G) (hv : v ∈ weightSpace (ρ.comp K.subtype) 1)
    (hρv : ∀ x, ‖ρ x v‖ ≤ ‖v‖) :
    ‖ρ.doubleCosetOperator K g v‖ ≤
      Nat.card (K ⧸ (ConjAct.toConjAct g • K).subgroupOf K) * ‖v‖ := by
  rw [doubleCosetOperator_apply_eq_finsum g hv]
  cases finite_or_infinite (K ⧸ (ConjAct.toConjAct g • K).subgroupOf K) with
  | inl hfin =>
    have := Fintype.ofFinite (K ⧸ (ConjAct.toConjAct g • K).subgroupOf K)
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
    calc _ ≤ ∑ _ : K ⧸ (ConjAct.toConjAct g • K).subgroupOf K, ‖v‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ hρv _)
      _ = _ := by simp
  | inr hinf =>
    -- for `v ≠ 0` every term is nonzero, so the sum has infinite support and is `0`
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    have hne (x : G) : ρ x v ≠ 0 := fun h0 ↦ hv0 (by simpa [h0] using (ρ.inv_self_apply x v).symm)
    rw [finsum_of_infinite_support (Set.infinite_univ.mono fun q _ ↦ hne _), norm_zero]
    positivity

end Representation
