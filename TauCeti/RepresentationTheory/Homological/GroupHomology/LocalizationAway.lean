/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.InfiniteCyclic
import Mathlib.Tactic.LinearCombination
import TauCeti.RepresentationTheory.Homological.GroupHomology.LowDegree
import TauCeti.RingTheory.Localization.Int

/-!
# Group homology of `ℤ[1/m]`

For a nonzero integer `m`, the additive group of `ℤ[1/m]` is the increasing union of the
infinite cyclic subgroups `m⁻ʳ ℤ` (`TauCeti.iSup_zpowers_ofAdd_invSelf_pow`). Thus
`TauCeti.isZero_groupHomology_of_directed_zpowers` applies to every representation of this
group, not just the trivial representation. For `m = 0` the localization is the zero ring,
so the group is trivial and the same vanishing holds.

In degree one, `H₁(ℤ[1/m], A) ≅ ℤ[1/m] ⊗[ℤ] A` for a trivial representation `A`. Since
`ℤ[1/m]` is `m`-divisible, this vanishes when `m` kills `A`
(`TauCeti.groupHomology.isZero_H1_of_forall_exists_zpow_eq`). The scalar ring need not be
killed by `m`: for `m = 2`, take `A = ℤ/2` over `ℤ`.

## Main results

* `TauCeti.isZero_groupHomology_localizationAway`: `Hₙ(ℤ[1/m], A) = 0` for `n ≥ 2` and every
  representation `A` over a commutative ring.
* `TauCeti.isZero_groupHomology_one_localizationAway`: `H₁(ℤ[1/m], A) = 0` for every trivial
  representation `A` killed by `m`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter V, Proposition 5.3.
-/

public section

open CategoryTheory Limits IsLocalization.Away

universe u

namespace TauCeti

variable {k : Type u} [CommRing k] (m : ℤ) {L : Type u} [CommRing L] [Algebra ℤ L]
  [IsLocalization.Away m L]

include m in
/-- **The homology of `ℤ[1/m]` in degrees at least two.** The additive group of a localization
`L = ℤ[1/m]` has vanishing homology in degrees `n ≥ 2` with coefficients in any representation
`A`. -/
theorem isZero_groupHomology_localizationAway {A : Rep k (Multiplicative L)} {n : ℕ}
    (hn : 2 ≤ n) : IsZero (groupHomology A n) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have : Subsingleton L := IsLocalization.subsingleton (Submonoid.mem_powers (0 : ℤ))
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact isZero_groupHomology_succ_of_subsingleton A (r + 1)
  exact isZero_groupHomology_of_directed_zpowers (A := A) (not_isOfFinOrder_ofAdd_invSelf_pow hm)
    monotone_zpowers_ofAdd_invSelf_pow.directed_le iSup_zpowers_ofAdd_invSelf_pow hn

variable {m} in
/-- **The first homology of `ℤ[1/m]`.** The additive group of a localization `L = ℤ[1/m]` has
vanishing first homology with coefficients in any trivial representation `A` killed by `m`:
the tensor product `L ⊗[ℤ] A` vanishes since `L` is `m`-divisible. -/
theorem isZero_groupHomology_one_localizationAway {A : Rep k (Multiplicative L)} [A.IsTrivial]
    (hA : ∀ a : A.V, m • a = 0) : IsZero (groupHomology A 1) :=
  TauCeti.groupHomology.isZero_H1_of_forall_exists_zpow_eq A m
    (fun g ↦ ⟨Multiplicative.ofAdd (invSelf (S := L) m * g.toAdd),
      Multiplicative.toAdd.injective <| by
      rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, ← eq_intCast (algebraMap ℤ L)]
      linear_combination g.toAdd * mul_invSelf (S := L) m⟩)
    hA

end TauCeti
