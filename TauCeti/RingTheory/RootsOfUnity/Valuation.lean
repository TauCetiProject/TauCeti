/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Weighted valuation obstructions to powers

Let `G` be a commutative group and let `v : G →* Multiplicative ℤ` be a valuation.
Let the factor `a j` have valuation one, and let every other factor with nonzero weight
have valuation zero. Then the product `ζ ^ t * ∏ i, a i ^ k i` of a torsion element `ζ`
is not a `p`-th power, whenever `p` does not divide the weight `k j`.

## Main definitions

None.

## Main results

* `TauCeti.not_exists_pow_eq_torsion_mul_prod_zpow`: the weighted product is not a
  `p`-th power when `p` does not divide the weight `k j`.

## References

* The result is an elementary computation with a valuation. No external source is cited.
-/

public section

namespace TauCeti

/-- **A weighted product in a commutative group is not a `p`-th power.**
Let `ζ` be a torsion element of a commutative group `G`, and let
`v : G →* Multiplicative ℤ` be a valuation. Let `a j` have valuation one.
Let every other factor with nonzero weight `k i` have valuation zero.
If `p` does not divide `k j`, then `ζ ^ t * ∏ i, a i ^ k i` is not a
`p`-th power. -/
theorem not_exists_pow_eq_torsion_mul_prod_zpow {G ι : Type*} [CommGroup G]
    [Fintype ι] (a : ι → G) (k : ι → ℤ) (j : ι) (v : G →* Multiplicative ℤ)
    {ζ : G} (hζ : IsOfFinOrder ζ) (t : ℤ)
    (hj : Multiplicative.toAdd (v (a j)) = 1)
    (hi : ∀ i, i ≠ j → k i ≠ 0 → v (a i) = 1) (p : ℕ) (hkj : ¬ (p : ℤ) ∣ k j) :
    ¬ ∃ b : G, b ^ p = ζ ^ t * ∏ i, a i ^ k i := by
  rintro ⟨b, hb⟩
  -- The valuation of a torsion element is trivial, since `ℤ` has no torsion.
  have hζv : Multiplicative.toAdd (v ζ) = 0 := by
    obtain ⟨m, hm, hmζ⟩ := isOfFinOrder_iff_pow_eq_one.1 hζ
    have h1 : Multiplicative.toAdd (v ζ ^ m) = 0 := by
      rw [← map_pow v ζ m, hmζ, map_one, toAdd_one]
    rw [toAdd_pow, nsmul_eq_mul] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (Nat.cast_ne_zero.2 hm.ne')
    · exact h2
  have hζ1 : v ζ = 1 := toAdd_eq_zero.1 hζv
  -- The factors with `i ≠ j` contribute the trivial valuation.
  have hfac : ∀ i, i ≠ j → v (a i ^ k i) = 1 := by
    intro i hij
    by_cases hk : k i = 0
    · rw [hk, zpow_zero, map_one]
    · rw [map_zpow, hi i hij hk, one_zpow]
  -- Compare the valuations of `b ^ p` and of the weighted product.
  have hbX : v (b ^ p) = v (a j ^ k j) := by
    rw [hb, map_mul, map_zpow v ζ t, hζ1, one_zpow, one_mul, map_prod,
      Fintype.prod_eq_single j hfac]
  have h2 := congrArg Multiplicative.toAdd hbX
  simp only [map_pow, map_zpow, toAdd_pow, toAdd_zpow, hj, nsmul_eq_mul, zsmul_eq_mul,
    mul_one] at h2
  exact hkj ⟨Multiplicative.toAdd (v b), h2.symm⟩

end TauCeti
