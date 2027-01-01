/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Height
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.Algebra.Order.Group.ConvexSubgroup.Rank
import TauCeti.GroupTheory.Subgroup.AdditiveRank

/-!
# Height and rational rank of a valuation

The *rational rank* of a valuation subring `A` of a field `K` is the rank over `ℤ` of its value
group `Γ_A` (the group of units of `A.ValueGroup`), written
`Module.rank ℤ (Additive A.ValueGroupˣ)`; it is `dim_ℚ (ℚ ⊗ Γ_A)`. This file compares it with the
height `ringKrullDim A` and shows that it is additive along coarsenings and composites.

* The height is at most the rational rank. The coarsenings of `A` correspond to the convex
  subgroups of `Γ_A`, and a strictly increasing chain of convex subgroups yields as many elements
  independent over `ℤ`. The inequality can be strict: the valuation of `ℚ(x, y)` with values
  `1` and `√2` at `x` and `y` has height one and rational rank two.
* For a coarsening `A ≤ S`, the rational rank of `A` is that of `S` plus that of the kernel of
  `Γ_A → Γ_S`, the convex subgroup of the values of the units of `S`.
* For a valuation subring `U` of the residue field `κ(A)` with composite `C = A.comapResidue U`,
  the rational rank of `C` is that of `A` plus that of `U`. For example, the composite of the
  `x`-adic valuation of `k(x, y)` with the `y`-adic valuation of its residue field `k(y)` has value
  group `ℤ²` ordered lexicographically, of rational rank `2 = 1 + 1`.

These are the bounds through which the height and the rational rank of a valuation dominating a
Noetherian local domain are controlled by induction on the height.

## Main results

* `ValuationSubring.ringKrullDim_le_rank_valueGroup`: the height of `A` is at most its rational
  rank.
* `ValuationSubring.rank_valueGroup_eq_add_rank_convexKerMapOfLE`: additivity of the rational rank
  along a coarsening.
* `ValuationSubring.rank_valueGroup_comapResidue`: additivity of the rational rank along a
  composite.
* `Valuation.lift_rank_valueGroup_eq_lift_rank_valueGroup_valuationSubring`: a valuation and its
  valuation subring have value groups of the same rational rank.

## References

* C. Huneke and I. Swanson, *Integral Closure of Ideals, Rings, and Modules*, London Mathematical
  Society Lecture Note Series 336, Cambridge University Press, 2006, Propositions 6.6.4 and 6.6.6.
-/

public section

open IsLocalRing TauCeti

namespace ValuationSubring

variable {K : Type*} [Field K]

/-- **The height of a valuation is at most its rational rank.** The Krull dimension of a valuation
subring `A` is at most the rank over `ℤ` of its value group. -/
theorem ringKrullDim_le_rank_valueGroup (A : ValuationSubring K) :
    ringKrullDim A ≤ (Module.rank ℤ (Additive A.ValueGroupˣ)).toENat := by
  rw [ringKrullDim_eq_krullDim_convexSubgroup]
  exact ConvexSubgroup.krullDim_le_rank

/-- **The rational rank is additive along a coarsening.** For valuation subrings `R ≤ S` of `K`,
the rank over `ℤ` of `Γ_R` is the rank of `Γ_S` plus the rank of the kernel of `Γ_R → Γ_S`. -/
theorem rank_valueGroup_eq_add_rank_convexKerMapOfLE {R S : ValuationSubring K} (h : R ≤ S) :
    Module.rank ℤ (Additive R.ValueGroupˣ) =
      Module.rank ℤ (Additive S.ValueGroupˣ) +
        Module.rank ℤ (Additive (convexKerMapOfLE R S h)) := by
  rw [MonoidHom.rank_additive_eq_of_surjective _ (unitsMapOfLE_surjective R S h)]
  congr 1
  -- The convex subgroup `convexKerMapOfLE R S h` and its underlying subgroup, the kernel of
  -- `unitsMapOfLE R S h`, have the same carrier and group structure.
  exact (MulEquiv.subgroupCongr (toSubgroup_convexKerMapOfLE R S h)).toAdditive.toIntLinearEquiv
    |>.rank_eq.symm

/-- **The rational rank is additive along a composite.** For a valuation subring `U` of the
residue field of `A`, the rank over `ℤ` of the value group of the composite `A.comapResidue U` is
the rank of the value group of `A` plus the rank of the value group of `U`. -/
theorem rank_valueGroup_comapResidue {A : ValuationSubring K}
    (U : ValuationSubring (ResidueField A)) :
    Module.rank ℤ (Additive (A.comapResidue U).ValueGroupˣ) =
      Module.rank ℤ (Additive A.ValueGroupˣ) + Module.rank ℤ (Additive U.ValueGroupˣ) := by
  rw [rank_valueGroup_eq_add_rank_convexKerMapOfLE comapResidue_le,
    (unitsValueGroupEquivConvexKer U).toMulEquiv.toAdditive.toIntLinearEquiv.rank_eq]

end ValuationSubring

namespace Valuation

universe u v

variable {K : Type u} {Γ₀ : Type v} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- The value group of a valuation `v` on a field, as a subgroup of the units of its codomain, has
the rank over `ℤ` of the value group of the valuation subring of `v`. -/
theorem lift_rank_valueGroup_eq_lift_rank_valueGroup_valuationSubring (v : Valuation K Γ₀) :
    Cardinal.lift.{u} (Module.rank ℤ (Additive v.valueGroup)) =
      Cardinal.lift.{v} (Module.rank ℤ (Additive v.valuationSubring.ValueGroupˣ)) :=
  (v.isEquiv_valuation_valuationSubring.orderMonoidIso.toMulEquiv.trans
    ((MulEquiv.subgroupCongr (MonoidWithZeroHom.valueGroup_eq_top_of_surjective _
      v.valuationSubring.valuation_surjective)).trans
        Subgroup.topEquiv)).toAdditive.toIntLinearEquiv.lift_rank_eq

end Valuation
