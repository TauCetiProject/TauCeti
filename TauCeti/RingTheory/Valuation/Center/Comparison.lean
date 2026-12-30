/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Center.Basic

/-!
# Comparing an ideal with the centre of a valuation subring

Let `L` be a field and `B` a commutative ring with a map `B → L`. If a valuation subring `A` of `L`
contains the image of `B`, it has a centre on `B`, the prime ideal of the elements that are nonunits
of `A`. The centre contains the kernel of `B → L`, so it contains every ideal `I` such that the map
factors through `B ⧸ I`. A maximal ideal is the centre as soon as it is contained in it: a valuation
is centred at a maximal ideal `p` if and only if it is at most `1` on `B` and less than `1` on `p`.

## Main results

* `ValuationSubring.IsCenteredAt.ker_algebraMap_le`: the centre contains the kernel of `B → L`.
* `ValuationSubring.IsCenteredAt.le_of_isScalarTower_quotient`: if `L` is an algebra over `B ⧸ I`,
  the centre contains `I`.
* `Valuation.isCenteredAt_valuationSubring_iff_of_isMaximal`: the criterion at a maximal ideal.
-/

public section

variable {B L : Type*} [CommRing B] [Field L] [Algebra B L]

namespace ValuationSubring.IsCenteredAt

variable {A : ValuationSubring L} {P : Ideal B}

/-- The centre of a valuation subring of `L` on `B` contains the kernel of `B → L`. -/
theorem ker_algebraMap_le (h : A.IsCenteredAt P) : RingHom.ker (algebraMap B L) ≤ P :=
  h.le_of_le (isCenteredAt_top_iff.mpr rfl) (le_top _)

/-- If the map `B → L` factors through `B ⧸ I`, the centre on `B` of a valuation subring of `L`
contains `I`. -/
theorem le_of_isScalarTower_quotient {I : Ideal B} [Algebra (B ⧸ I) L]
    [IsScalarTower B (B ⧸ I) L] (h : A.IsCenteredAt P) : I ≤ P := fun r hr ↦
  h.ker_algebraMap_le <| by
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply B (B ⧸ I), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

end ValuationSubring.IsCenteredAt

/-- A valuation of `L` is centred at a maximal ideal `p` of `B` if and only if it is at most `1` on
`B` and less than `1` on `p`. -/
theorem Valuation.isCenteredAt_valuationSubring_iff_of_isMaximal {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀} {p : Ideal B} [p.IsMaximal] :
    v.valuationSubring.IsCenteredAt p ↔
      ∀ r : B, v (algebraMap B L r) ≤ 1 ∧ (r ∈ p → v (algebraMap B L r) < 1) := by
  refine ⟨fun h r ↦ ⟨h.apply_algebraMap_le_one r, h.apply_algebraMap_lt_one_iff.mpr⟩, fun h ↦ ?_⟩
  have heq : p = v.centerIdeal B fun r ↦ (h r).1 :=
    (inferInstance : p.IsMaximal).eq_of_le (Valuation.isPrime_centerIdeal _).ne_top
      fun r hr ↦ Valuation.mem_centerIdeal.mpr ((h r).2 hr)
  refine ⟨fun r ↦ (h r).1, fun r ↦ ?_⟩
  rw [ValuationSubring.mem_nonunits_iff,
    ← v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one, heq, Valuation.mem_centerIdeal]
